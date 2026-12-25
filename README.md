# Formal `9 / 8` Lower Bound for the Schrijver–Seymour–Winkler Ring Loading Constant (`C_95a`)

[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Unconditional **Lean 4.37.1 + Mathlib v4.37.1** formalization certifying the **`9 / 8 = 1.125`** lower bound for the Schrijver–Seymour–Winkler ring loading sequence constant $\beta = C_{95}$ ([`teorth/optimizationproblems/constants/95a.md`](https://teorth.github.io/optimizationproblems/constants/95a.html); Problem 61 of the AlphaEvolve problem repository), stated using **zero custom definitions** in `Challenge.lean`.

- **Author:** Aleksei Voskresenskii ([ORCID `0009-0001-8385-9704`](https://orcid.org/0009-0001-8385-9704))
- **Toolchain:** `leanprover/lean4:v4.37.1` + `mathlib4` `v4.37.1`
- **Verification Kernels:** `Lean` (`v4.37.1`), `con-ron`, and `NanoDa` via `lake comparator`
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound` (`0` `sorry`, `0` `native_decide`)
- **Methodology Reference:** *Action Sufficiency, Resource Economy, and Distributed Intelligence* ([`doi:10.5281/zenodo.25601139`](https://doi.org/10.5281/zenodo.25601139))
- **License:** Apache-2.0

---

## Advertised Theorems (`Challenge.lean` / `Solution.lean`)

1. **`RingLoading.ring_loading_c95a_lower_bound`** — Boolean-choice rational lower bound `(9 : ℚ) / 8 ≤ c_rec` via the 15-term dyadic `1/16` certificate.
2. **`RingLoading.ring_loading_nine_eighths_sequence_lower_bound`** — direct real-sequence formulation (`∀ z : Fin m → ℝ, (∀ i, z i = v i ∨ z i = -u i) → ∃ k : Fin (m + 1), (9 : ℝ) / 8 ≤ |∑_{i < k} z_i - ∑_{i ≥ k} z_i|`) stated purely with `ℕ`, `Fin`, `ℝ`, and `Finset.sum`.

---

## Repository Structure

- `Challenge.lean` — standalone zero-custom-definition statement surface importing only `Mathlib`.
- `Solution.lean` — exports both proved theorems matching `Challenge.lean` and `comparator.json`.
- `RingLoadingNineEighths/Core.lean` — 569-leaf reflective integer branch-and-bound verifier `checkBB_sound` proved via kernel `rfl` (`0 sorry`, `0 native_decide`).
- `RingLoadingNineEighths.lean` — top-level library module.
- `comparator.json` — `lake comparator` verification contract.
- `formalization.yaml` — Palomar `v0.4` formalization metadata.

---

## Building and Verifying

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

Submissions to Palomar use [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).
