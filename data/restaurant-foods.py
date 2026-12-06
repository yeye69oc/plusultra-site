#!/usr/bin/env python3
# /// script
# requires-python = ">=3.9"
# dependencies = []
# ///
"""Builds FitTrack/Resources/RestaurantFoods.sqlite, the offline chain-restaurant foods.

Source: the OpenNutrition Foods dataset, release 2025.1 (files dated
2025-03-28), https://www.opennutrition.app/download. It is under the Open
Database License 1.0 (ODbL), its contents under OpenNutrition's modified
Database Contents License (DbCL). Both licences, and OpenNutrition's README,
ask for "OpenNutrition" with a link to https://www.opennutrition.app on every
screen that shows the data, in the store listing, on the site and in About.

This file is a Derivative Database of OpenNutrition, so it is itself under
the ODbL 1.0 (section 4.4), and the built file and this script are offered
on the site (section 4.6). The app that bundles it is a Produced Work and a
Collective Database: its code is not affected (section 4.5).

Run from the repository root (stdlib only, so `uv run` or plain python3):

    uv run Tools/restaurant-foods.py               # downloads into ~/Library/Caches/...
    python3 Tools/restaurant-foods.py --zip PATH   # a downloaded copy

It checks the zip against the SHA-256 pinned below, keeps only the
`type=restaurant` rows (4,182 items from 48 US chains; 3,439 from 42 are
kept), and per 100 g (per
100 ml for drinks served by volume, counted as 1 g a ml) keeps: kcal,
protein, carbs, fat, fiber, total sugars, sodium, saturated fat, and of the
rest of the label only what US menu labelling states (21 CFR 101.11): trans
fat and cholesterol. The vitamins, minerals and other fats OpenNutrition
fills in for restaurant items are estimated from ingredients by a language
model, as its About page says, and are left out (unknown, not zero).

It drops what the spot-check against the chains' own published nutrition
found wrong (`DROPPED_ITEMS`, `DROPPED_CHAINS`), any item whose calories
disagree with its macros by more than a third (4/4/9 kcal a gram, alcohol at
7), and any whose serving weight can't be right (over 100 g of macros or
900 kcal in 100 g): those numbers can't all be true. It also lists the USDA rows of
`USDAFoods.sqlite` that are the same chain's same item (SR Legacy's 2018
fast foods: "BIG MAC mcdonald's", "Whopper (Burger King)"), so search shows
the chain's own, newer figure once.

The same inputs always give the same file, byte for byte.
"""
import argparse
import csv
import hashlib
import io
import json
import os
import pathlib
import re
import sqlite3
import sys
import unicodedata
import urllib.request
import zipfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
OUT = ROOT / "FitTrack/Resources/RestaurantFoods.sqlite"
USDA = ROOT / "FitTrack/Resources/USDAFoods.sqlite"

RELEASE = "2025.1"
ZIP_NAME = f"opennutrition-dataset-{RELEASE}.zip"
ZIP_URL = f"https://downloads.opennutrition.app/{ZIP_NAME}"
ZIP_SHA256 = "30420802bbf0e29852c282e37a58c7e18ebc1b57e109706925ef969f0498ff47"
TSV_NAME = "opennutrition_foods.tsv"
# The month the chains' figures were compiled in: the files are dated
# 2025-03-28 and OpenNutrition lists no later release.
DATA_DATE = "2025-03"

SCHEMA = "1"

# Other names a chain is searched by, as people type them: without the
# apostrophe, run together, short. Folded (lowercase, no accents) and
# matched as whole words. The chain's own name is always one.
CHAIN_ALIASES = {
    "Applebee's": ["applebees", "applebee"],
    "Arby's": ["arbys", "arby"],
    "Blue Bottle Coffee": ["blue bottle"],
    "Burger King": ["bk", "burgerking"],
    "Cava": [],
    "Chick-fil-A": ["chick fil a", "chickfila", "chick-fil-a", "cfa"],
    "Chili's Grill & Bar": ["chilis", "chili's"],
    "Chipotle Mexican Grill": ["chipotle"],
    "Cracker Barrel": [],
    "Dairy Queen": ["dq"],
    "Del Taco": ["deltaco"],
    "Denny's": ["dennys"],
    "Domino's Pizza": ["dominos", "domino's", "domino"],
    "Dunkin'": ["dunkin", "dunkin donuts", "dunkin' donuts", "dd"],
    "El Pollo Loco": [],
    "Five Guys": ["5 guys"],
    "IHOP": [],
    "In-N-Out Burger": ["in n out", "in-n-out", "innout", "in and out"],
    "Jack in the Box": ["jack in the box", "jitb"],
    "Jamba": ["jamba juice"],
    "Jersey Mike's Subs": ["jersey mikes", "jersey mike's"],
    "Jimmy John's": ["jimmy johns"],
    "Just Salad": [],
    "KFC": ["kentucky fried chicken"],
    "Krispy Kreme": [],
    "McDonald's": ["mcdonalds", "mcdonald", "mcd", "mcds", "mickey d's"],
    "Olive Garden": [],
    "Outback Steakhouse": ["outback"],
    "Panda Express": ["panda"],
    "Panera Bread": ["panera"],
    "Pizza Hut": [],
    "Popeyes Louisiana Kitchen": ["popeyes", "popeye's"],
    "Qdoba": [],
    "Shake Shack": [],
    "Smoothie King": [],
    "Sonic Drive-In": ["sonic"],
    "Starbucks": ["sbux"],
    "Subway": [],
    "Sweetgreen": [],
    "Taco Bell": [],
    "TGI Fridays": ["tgif", "fridays", "tgi friday's"],
    "The Cheesecake Factory": ["cheesecake factory"],
    "Tim Hortons": ["tim hortons", "timmies", "tims"],
    "Tropical Smoothie Cafe": ["tropical smoothie"],
    "Waffle House": [],
    "Wendy's": ["wendys"],
    "Whataburger": [],
    "Wingstop": [],
}

# What the spot-check of 2026-11-27 against the chains' own published
# nutrition found wrong (116 items of 25 chains verified; 76% within 10% of
# the chain's calories): items more than 10% (and 20 kcal) off, or no
# longer on the menu. By OpenNutrition id.
DROPPED_ITEMS: dict[str, str] = {
    "fd_MLXukwAF8pHy": "Arby's Crispy Chicken Club Wrap: not on the menu in Nov 2026",
    "fd_YninX1ymNZf8": "Arby's Vanilla Shake, Large: 620 kcal, chain says 870",
    "fd_nSSujT1ifQJd": "Cava Cucumber Mint Lime Juice: 240 kcal, chain says 180",
    "fd_89x52n3ddAfX": "Chipotle Plant-Based Chorizo Burrito Bowl: not on the menu in Nov 2026",
    "fd_BgYVo3liHKkA": "Dairy Queen Waffle Cone: not on the menu in Nov 2026",
    "fd_eLQCQ7tXvck7": "Dairy Queen Pumpkin Pie Blizzard, Small: not on the menu in Nov 2026",
    "fd_R7nE1iPrwAKw": "Domino's 5-Cheese Mac & Cheese Pasta: 620 kcal, chain says 830",
    "fd_xNXGCyzkMJX0": "Domino's Spinach & Feta Pizza, Extra Large (1/8): 480 kcal, chain says 420",
    "fd_5b0PlDQAhaIG": "Five Guys Milkshake: 670 kcal, chain says 531",
    "fd_jfcwDEafawqb": "Jack in the Box French Fries, Medium: 330 kcal, chain says 430",
    "fd_odg3iP4lLbTU": "Jack in the Box Oreo Cookie Shake, Regular: 830 kcal, chain says 690",
    "fd_VwxuCPVh8Gk6": "McDonald's Pumpkin Spice Latte: 173 kcal, chain says 240",
    "fd_wyRlNjk6wpk3": "McDonald's McFlurry with M&M's Candies: 640 kcal, chain says 570",
    "fd_BnpsiuSgBKj8": "Olive Garden Four-Cheese Manicotti: not on the menu in Nov 2026",
    "fd_ajLN6at4gr1M": "Shake Shack Black Truffle Burger, Double: not on the menu in Nov 2026",
    "fd_9Fd7YtG3XwWz": "Starbucks Lemonade, Trenta: 150 kcal, chain says 200",
    "fd_5i1U6eshRcEm": "Sweetgreen Spicy Green Goddess Bowl: not on the menu in Nov 2026",
    "fd_867eRTTU6rR3": "Taco Bell Breakfast Crunchwrap, Steak: not on the menu in Nov 2026",
    "fd_DVXqXDdcpYp7": "Wendy's Chili, Small: 240 kcal, chain says 280",
    "fd_e9BYevO5tucc": "Wendy's Chicken Sandwich: 490 kcal, chain says 550",
    "fd_rZiIVGjOu7e5": "Wendy's Chocolate Frosty, Small: 350 kcal, chain says 310",
    "fd_slePE2eH5BXl": "Wendy's Pineapple Mango Frosty, Jr.: not on the menu in Nov 2026",
}
# Chains whose figures were off across the board (calories more than 10%
# off on average over their verified items) or mostly no longer sold.
DROPPED_CHAINS: dict[str, str] = {
    "Dunkin'": "3 of 4 verified off (kcal error 38%)",
    "Panera Bread": "3 of 6 off (14%), recipes changed since 2025",
    "Popeyes Louisiana Kitchen": "4 of 4 off (14%)",
    "Sonic Drive-In": "2 of 4 off (21%); Master Shakes renamed",
    "Subway": "3 of 5 off (15%)",
    "Whataburger": "4 of 5 checked not on the menu",
}

# The label's nutrients kept, OpenNutrition's key -> column. Per 100 g:
# grams, but sodium and cholesterol in mg.
NUTRIENTS = [
    ("calories", "kcal"), ("protein", "protein"), ("carbohydrates", "carbs"), ("total_fat", "fat"),
    ("dietary_fiber", "fiber"), ("total_sugars", "sugar"), ("sodium", "sodium"),
    ("saturated_fats", "sat_fat"), ("trans_fats", "trans_fat"), ("cholesterol", "cholesterol"),
]
REQUIRED = {"kcal", "protein", "carbs", "fat"}


def fold(text: str) -> str:
    """Lowercase, accents off, one space between words."""
    text = unicodedata.normalize("NFKD", text)
    text = "".join(c for c in text if not unicodedata.combining(c))
    return " ".join(text.lower().split())


def words(text: str) -> list[str]:
    return re.findall(r"[a-z0-9]+", fold(text))


def singular(word: str) -> str:
    """As the app's `FoodMatcher.singular`, near enough for matching names."""
    if len(word) <= 3 or not word.endswith("s"):
        return word
    if word.endswith("ies"):
        return word[:-3] + "y"
    if word.endswith("oes"):
        return word[:-2]
    for ending in ("ches", "shes", "sses", "xes", "zes"):
        if word.endswith(ending):
            return word[:-2]
    if word.endswith(("ss", "us", "is")):
        return word
    return word[:-1]


def fetch(cache: pathlib.Path) -> pathlib.Path:
    path = cache / ZIP_NAME
    if not path.exists():
        cache.mkdir(parents=True, exist_ok=True)
        print(f"downloading {ZIP_URL}", file=sys.stderr)
        request = urllib.request.Request(ZIP_URL, headers={"User-Agent": "GymLedger-build/1.0"})
        with urllib.request.urlopen(request) as response, open(path.with_suffix(".part"), "wb") as out:
            while chunk := response.read(1 << 20):
                out.write(chunk)
        path.with_suffix(".part").rename(path)
    return path


def sha256(path: pathlib.Path) -> str:
    digest = hashlib.sha256()
    with open(path, "rb") as f:
        while chunk := f.read(1 << 20):
            digest.update(chunk)
    return digest.hexdigest()


def serving_label(serving: dict) -> tuple[str, float, str]:
    """("1 sandwich", 215.0, "g") or ("16 fl oz", 473.0, "ml")."""
    common, metric = serving["common"], serving["metric"]
    quantity = common["quantity"]
    quantity = int(quantity) if float(quantity).is_integer() else quantity
    unit = metric["unit"]
    if unit not in ("g", "ml"):
        raise ValueError(f"unexpected metric unit {unit!r}")
    return f"{quantity} {common['unit']}", float(metric["quantity"]), unit


def atwater_ok(per100: dict, alcohol: float, grams: float) -> bool:
    """Calories within a third of 4/4/9 (and 7 for alcohol) from the
    macros, or under 50 kcal a serving either way: a salsa's rounding."""
    estimate = 4 * per100["protein"] + 4 * per100["carbs"] + 9 * per100["fat"] + 7 * alcohol
    kcal = per100["kcal"]
    if max(kcal, estimate) * grams / 100 < 50:
        return True
    return abs(kcal - estimate) <= max(kcal, estimate) / 3


def load(zip_path: pathlib.Path) -> tuple[list[dict], dict]:
    csv.field_size_limit(1 << 30)
    rows, dropped = [], {"spot-check": 0, "chain": 0, "macros": 0, "weight": 0, "incomplete": 0}
    with zipfile.ZipFile(zip_path) as archive, archive.open(TSV_NAME) as raw:
        reader = csv.DictReader(io.TextIOWrapper(raw, encoding="utf-8", newline=""), delimiter="\t")
        for row in reader:
            if row["type"] != "restaurant":
                continue
            item, _, chain = row["name"].rpartition(" by ")
            if not item or chain not in CHAIN_ALIASES:
                raise ValueError(f"unknown chain in {row['name']!r}: add it to CHAIN_ALIASES")
            if row["id"] in DROPPED_ITEMS:
                dropped["spot-check"] += 1
                continue
            if chain in DROPPED_CHAINS:
                dropped["chain"] += 1
                continue
            facts = json.loads(row["nutrition_100g"])
            per100 = {column: facts.get(key) for key, column in NUTRIENTS}
            if any(per100[c] is None for c in REQUIRED):
                dropped["incomplete"] += 1
                continue
            # More than 100 g of macros, or 900 kcal, in 100 g: the serving's
            # weight is wrong (a 28 g bag of chips at 260 kcal), so grams
            # and every other unit would be too.
            if per100["protein"] + per100["carbs"] + per100["fat"] > 100 or per100["kcal"] > 900:
                dropped["weight"] += 1
                continue
            label, amount, unit = serving_label(json.loads(row["serving"]))
            if not atwater_ok(per100, float(facts.get("ethyl_alcohol") or 0), amount):
                dropped["macros"] += 1
                continue
            rows.append({
                "on_id": row["id"], "chain": chain, "item": item.strip(),
                "serving": label, "serving_amount": amount, "serving_unit": unit,
                **{c: (None if v is None else round(max(0.0, float(v)), 2)) for c, v in per100.items()},
            })
    return rows, dropped


def usda_duplicates(rows: list[dict], usda_path: pathlib.Path) -> list[tuple[int, str, str]]:
    """The USDA rows naming one of the chains whose item words are all in
    one of that chain's items here, the rest of whose words are a size or a
    count: "Hamburger (McDonalds)" is McDonald's Hamburger, "Chicken
    McNUGGETS mcdonald's" its Chicken McNuggets, 10 Piece. (fdc_id, USDA
    name, item)."""
    if not usda_path.exists():
        return []
    chain_words = {}
    for chain, aliases in CHAIN_ALIASES.items():
        forms = {fold(chain)} | {fold(a) for a in aliases}
        chain_words[chain] = sorted({" ".join(words(f)) for f in forms} | {fold(f).replace("'", "") for f in forms},
                                    key=lambda f: (-len(f), f))
    noise = {"from", "fast", "food", "restaurant", "s"}
    # Words a chain's item may have that the USDA row didn't, and still be
    # the same food: its size or count. "Cheeseburger" is not "Bacon
    # Cheeseburger", nor "Quarter Pounder" "Quarter Pounder with Cheese".
    sizes = {"small", "medium", "large", "junior", "jr", "regular", "kid", "kids", "value", "piece", "pc",
             "classic", "original", "dinner", "lunch", "single"}
    items_by_chain: dict[str, list[tuple[set, str]]] = {}
    for row in rows:
        items_by_chain.setdefault(row["chain"], []).append(({singular(w) for w in words(row["item"])}, row["item"]))
    db = sqlite3.connect(f"file:{usda_path}?mode=ro", uri=True)
    found = []
    for fdc_id, name, full_name in db.execute("SELECT fdc_id, name, full_name FROM food ORDER BY fdc_id"):
        text = " " + " ".join(words(full_name.replace("'", ""))) + " "
        for chain, forms in chain_words.items():
            form = next((f for f in forms if len(f) > 2 and f" {f} " in text), None)
            if form is None:
                continue
            rest = text.replace(f" {form} ", " ")
            # A chain also named by its other words ("burger king" leaves "king").
            for other in forms:
                rest = rest.replace(f" {other} ", " ")
            key = {singular(w) for w in rest.split()} - noise
            if not key:
                break
            close = [(len(item_words - key), fold(item), item) for item_words, item in items_by_chain.get(chain, [])
                     if key <= item_words and all(w in sizes or w.isdigit() for w in item_words - key)]
            if close:
                found.append((fdc_id, name, f"{min(close)[2]} ({chain})"))
            break
    db.close()
    return found


def build(zip_path: pathlib.Path, out: pathlib.Path, usda_path: pathlib.Path) -> dict:
    digest = sha256(zip_path)
    if digest != ZIP_SHA256:
        raise SystemExit(f"{zip_path}: SHA-256 {digest}, expected {ZIP_SHA256} - a different release?")
    rows, dropped = load(zip_path)
    # Stable ids: by chain, then item, then OpenNutrition's id.
    rows.sort(key=lambda r: (fold(r["chain"]), fold(r["item"]), r["on_id"]))
    chains = sorted({r["chain"] for r in rows}, key=fold)
    duplicates = usda_duplicates(rows, usda_path)

    if out.exists():
        out.unlink()
    out.parent.mkdir(parents=True, exist_ok=True)
    db = sqlite3.connect(out)
    db.executescript("""
        PRAGMA page_size = 4096;
        CREATE TABLE meta(key TEXT PRIMARY KEY, value TEXT) WITHOUT ROWID;
        CREATE TABLE chain(
            id INTEGER PRIMARY KEY,
            name TEXT NOT NULL,         -- as the chain writes it: "McDonald's"
            aliases TEXT NOT NULL       -- other names searched, folded, '|'-separated
        );
        CREATE TABLE food(
            id INTEGER PRIMARY KEY,
            on_id TEXT NOT NULL,        -- OpenNutrition's id, "fd_..."
            chain_id INTEGER NOT NULL REFERENCES chain(id),
            item TEXT NOT NULL,         -- "Big Mac", "Caffè Latte, Grande"
            serving TEXT NOT NULL,      -- "1 burger", "16 fl oz"
            serving_amount REAL NOT NULL,
            serving_unit TEXT NOT NULL, -- g, or ml for a drink (1 g a ml)
            kcal REAL NOT NULL,         -- per 100 g (or ml), as are all below
            protein REAL NOT NULL,
            carbs REAL NOT NULL,
            fat REAL NOT NULL,
            fiber REAL, sugar REAL,     -- g; NULL = not stated
            sodium REAL,                -- mg
            sat_fat REAL, trans_fat REAL,  -- g
            cholesterol REAL            -- mg
        );
        CREATE TABLE usda_duplicate(fdc_id INTEGER PRIMARY KEY, usda_name TEXT NOT NULL, same_as TEXT NOT NULL);
        CREATE VIRTUAL TABLE food_fts USING fts5(item, chain, content='',
                             tokenize='unicode61 remove_diacritics 2', prefix='2 3');
    """)
    chain_ids = {}
    for chain_id, chain in enumerate(chains, start=1):
        aliases = sorted({fold(a) for a in CHAIN_ALIASES[chain]} - {fold(chain)})
        db.execute("INSERT INTO chain VALUES (?,?,?)", (chain_id, chain, "|".join(aliases)))
        chain_ids[chain] = (chain_id, " ".join([chain] + aliases))
    columns = [c for _, c in NUTRIENTS]
    for food_id, r in enumerate(rows, start=1):
        chain_id, chain_text = chain_ids[r["chain"]]
        db.execute(f"INSERT INTO food VALUES ({','.join('?' * (7 + len(columns)))})", (
            food_id, r["on_id"], chain_id, r["item"], r["serving"], r["serving_amount"], r["serving_unit"],
            *(r[c] for c in columns)))
        db.execute("INSERT INTO food_fts(rowid, item, chain) VALUES (?,?,?)", (food_id, r["item"], chain_text))
    db.executemany("INSERT INTO usda_duplicate VALUES (?,?,?)", sorted(duplicates))
    meta = {
        "source": "OpenNutrition Foods dataset (https://www.opennutrition.app)",
        "licence": "Open Database License 1.0 (https://opendatacommons.org/licenses/odbl/1-0/); "
                   "contents under OpenNutrition's modified DbCL 1.0",
        "release": RELEASE,
        "release_sha256": ZIP_SHA256,
        "data_date": DATA_DATE,
        "foods": str(len(rows)),
        "chains": str(len(chains)),
        "schema": SCHEMA,
    }
    db.executemany("INSERT INTO meta VALUES (?,?)", sorted(meta.items()))
    db.execute("INSERT INTO food_fts(food_fts) VALUES ('optimize')")
    db.commit()
    db.execute("VACUUM")
    db.close()
    return {
        "foods": len(rows), "chains": len(chains), "dropped": dropped,
        "usda_duplicates": len(duplicates), "bytes": out.stat().st_size, "sha256": sha256(out),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--zip", type=pathlib.Path, help="a downloaded opennutrition-dataset zip")
    parser.add_argument("--cache", type=pathlib.Path,
                        default=pathlib.Path(os.path.expanduser("~/Library/Caches/gymledger-opennutrition")))
    parser.add_argument("--out", type=pathlib.Path, default=OUT)
    parser.add_argument("--usda", type=pathlib.Path, default=USDA)
    parser.add_argument("--list-duplicates", action="store_true", help="print the USDA rows it hides")
    args = parser.parse_args()
    zip_path = args.zip or fetch(args.cache)
    stats = build(zip_path, args.out, args.usda)
    if args.list_duplicates:
        db = sqlite3.connect(f"file:{args.out}?mode=ro", uri=True)
        for row in db.execute("SELECT fdc_id, usda_name, same_as FROM usda_duplicate ORDER BY same_as, fdc_id"):
            print("\t".join(map(str, row)))
        db.close()
    print(json.dumps(stats, indent=1))


if __name__ == "__main__":
    main()
