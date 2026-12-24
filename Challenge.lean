module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic

@[expose] public section

/-!
# Formal `9 / 8` Lower Bound for the Schrijver--Seymour--Winkler Ring Loading Constant (`C_95a`)

Standalone statement surface (using only standard `Mathlib` types `ℕ`, `ℚ`, `Fin`, `Bool`, `ℝ`,
and `Finset.sum`, with zero custom definitions) formalizing the `9 / 8 = 1.125` lower bound for the
Schrijver--Seymour--Winkler ring loading sequence constant `β = C_95`
(`teorth/optimizationproblems/constants/95a.md`; Problem 61 of the AlphaEvolve repository).
-/

namespace RingLoading

/-- Boolean-choice witness formulation of the `9 / 8` lower bound for the
Schrijver--Seymour--Winkler sequence constant `C_95a`. -/
theorem ring_loading_c95a_lower_bound :
    ∃ (c_rec : ℚ) (m : ℕ) (u v : Fin m → ℝ),
      (9 : ℚ) / 8 ≤ c_rec ∧
      1 ≤ m ∧
      (∀ i, 0 ≤ u i ∧ 0 ≤ v i ∧ u i + v i ≤ 1) ∧
      ∀ b : Fin m → Bool,
        ∃ k : Fin (m + 1),
          (c_rec : ℝ) ≤
            |(∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < k.val),
                if b i then v i else -u i) -
             (∑ i ∈ Finset.univ.filter (fun i : Fin m => k.val ≤ i.val),
                if b i then v i else -u i)| := by
  sorry

/-- Direct real-sequence formulation matching the literal definition of `C_95` in
`teorth/optimizationproblems/constants/95a.md`: there exist `m ≥ 1` and `u_i, v_i ≥ 0`
with `u_i + v_i ≤ 1` such that every choice sequence `z_i ∈ {v_i, -u_i}` has a cut `k`
with `|(∑_{i < k} z_i) - (∑_{i ≥ k} z_i)| ≥ 9 / 8`. -/
theorem ring_loading_nine_eighths_sequence_lower_bound :
    ∃ (m : ℕ) (u v : Fin m → ℝ),
      1 ≤ m ∧
      (∀ i, 0 ≤ u i ∧ 0 ≤ v i ∧ u i + v i ≤ 1) ∧
      ∀ z : Fin m → ℝ,
        (∀ i, z i = v i ∨ z i = -u i) →
        ∃ k : Fin (m + 1),
          (9 : ℝ) / 8 ≤
            |(∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < k.val), z i) -
             (∑ i ∈ Finset.univ.filter (fun i : Fin m => k.val ≤ i.val), z i)| := by
  sorry

end RingLoading
