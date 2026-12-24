module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace RingLoading

namespace RingLoadingNineEighths

/-- Numerators of `u_i` scaled by common denominator `D = 16` (`m = 15`, dyadic `9/8` certificate [Mak2026, N2026]). -/
def uInt : ℕ → ℕ
  | 0  => 12
  | 1  => 5
  | 2  => 4
  | 3  => 11
  | 4  => 2
  | 5  => 8
  | 6  => 12
  | 7  => 5
  | 8  => 4
  | 9  => 4
  | 10 => 12
  | 11 => 1
  | 12 => 12
  | 13 => 8
  | 14 => 0
  | _  => 0

/-- Numerators of `v_i` scaled by common denominator `D = 16` (`m = 15`). -/
def vInt : ℕ → ℕ
  | 0  => 2
  | 1  => 11
  | 2  => 4
  | 3  => 5
  | 4  => 12
  | 5  => 8
  | 6  => 2
  | 7  => 11
  | 8  => 4
  | 9  => 12
  | 10 => 0
  | 11 => 15
  | 12 => 2
  | 13 => 8
  | 14 => 14
  | _  => 0

noncomputable def uReal (i : Fin 15) : ℝ := (uInt i.val : ℝ) / (16 : ℝ)
noncomputable def vReal (i : Fin 15) : ℝ := (vInt i.val : ℝ) / (16 : ℝ)

def zInt (b : Fin 15 → Bool) (i : Fin 15) : ℤ :=
  if b i then (vInt i.val : ℤ) else -(uInt i.val : ℤ)

def prefInt (b : Fin 15 → Bool) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin 15 => i.val < k), zInt b i

def sufSum (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _     => 0
  | r + 1, i => f i + sufSum f r (i + 1)

def imax (a b : ℤ) : ℤ := if decide (a ≤ b) then b else a
def imin (a b : ℤ) : ℤ := if decide (a ≤ b) then a else b

/-- Exact kernel-reducible 3-sided branch-and-bound certificate verifier over `ℤ` (569 leaves). -/
def checkBB (g : ℤ) : ℕ → ℕ → ℤ → ℤ → ℤ → ℤ → ℤ → Bool
  | rem, i, s, mx, mn, p, n =>
      if decide (g ≤ mx - mn) || decide (g ≤ 2 * mx - (s + p)) || decide (g ≤ (s - n) - 2 * mn) then
        true
      else
        match rem with
        | 0 => false
        | r + 1 =>
            let vi : ℤ := (vInt i : ℤ)
            let ui : ℤ := (uInt i : ℤ)
            let s1 := s + vi
            let s0 := s - ui
            checkBB g r (i + 1) s1 (imax mx s1) mn (p - vi) (n - ui) &&
            checkBB g r (i + 1) s0 mx (imin mn s0) (p - vi) (n - ui)

lemma imax_eq_left_or_right (a b : ℤ) : imax a b = a ∨ imax a b = b := by
  unfold imax
  split <;> simp

lemma imin_eq_left_or_right (a b : ℤ) : imin a b = a ∨ imin a b = b := by
  unfold imin
  split <;> simp

lemma sum_div_const {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ) (d : ℝ) :
    (∑ i ∈ s, f i / d) = (∑ i ∈ s, f i) / d := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, add_div]

lemma int_cast_sum {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℤ) :
    ((∑ i ∈ s, f i : ℤ) : ℝ) = ∑ i ∈ s, (f i : ℝ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Int.cast_add, ih]

lemma prefInt_zero (b : Fin 15 → Bool) : prefInt b 0 = 0 := by
  unfold prefInt
  have h : Finset.univ.filter (fun i : Fin 15 => i.val < 0) = ∅ := by
    ext i
    simp
  rw [h, Finset.sum_empty]

lemma prefInt_full (b : Fin 15 → Bool) :
    prefInt b 15 = ∑ i : Fin 15, zInt b i := by
  unfold prefInt
  have h : Finset.univ.filter (fun i : Fin 15 => i.val < 15) = Finset.univ := by
    ext i
    simp
  rw [h]

lemma prefInt_succ (b : Fin 15 → Bool) (i : ℕ) (hi : i < 15) :
    prefInt b (i + 1) = prefInt b i + zInt b ⟨i, hi⟩ := by
  unfold prefInt
  have hmem : (⟨i, hi⟩ : Fin 15) ∉ Finset.univ.filter (fun j : Fin 15 => j.val < i) := by
    simp
  have hset : Finset.univ.filter (fun j : Fin 15 => j.val < i + 1) =
      insert ⟨i, hi⟩ (Finset.univ.filter (fun j : Fin 15 => j.val < i)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hset, Finset.sum_insert hmem, add_comm]

lemma sufSum_bounds (b : Fin 15 → Bool) :
    ∀ (rem i : ℕ), i + rem = 15 →
      -(sufSum uInt rem i : ℤ) ≤ prefInt b 15 - prefInt b i ∧
      prefInt b 15 - prefInt b i ≤ (sufSum vInt rem i : ℤ)
  | 0, i, h => by
    have hi : i = 15 := by omega
    subst hi
    simp [sufSum]
  | r + 1, i, h => by
    have hi : i < 15 := by omega
    have hnext : (i + 1) + r = 15 := by omega
    have ih := sufSum_bounds b r (i + 1) hnext
    have hstep := prefInt_succ b i hi
    have hv : (0 : ℤ) ≤ (vInt i : ℤ) := Nat.cast_nonneg _
    have hu : (0 : ℤ) ≤ (uInt i : ℤ) := Nat.cast_nonneg _
    have hz_lo : -(uInt i : ℤ) ≤ zInt b ⟨i, hi⟩ := by
      unfold zInt
      cases b ⟨i, hi⟩ <;> dsimp <;> linarith
    have hz_hi : zInt b ⟨i, hi⟩ ≤ (vInt i : ℤ) := by
      unfold zInt
      cases b ⟨i, hi⟩ <;> dsimp <;> linarith
    have hsu : (sufSum uInt (r + 1) i : ℤ) = (uInt i : ℤ) + (sufSum uInt r (i + 1) : ℤ) := by
      simp [sufSum, Nat.cast_add]
    have hsv : (sufSum vInt (r + 1) i : ℤ) = (vInt i : ℤ) + (sufSum vInt r (i + 1) : ℤ) := by
      simp [sufSum, Nat.cast_add]
    constructor <;> linarith

lemma checkBB_sound (g : ℤ) (b : Fin 15 → Bool) :
    ∀ (rem i : ℕ) (s mx mn p n : ℤ),
      i + rem = 15 →
      s = prefInt b i →
      (∃ kmx : Fin 16, prefInt b kmx.val = mx) →
      (∃ kmn : Fin 16, prefInt b kmn.val = mn) →
      p = (sufSum vInt rem i : ℤ) →
      n = (sufSum uInt rem i : ℤ) →
      checkBB g rem i s mx mn p n = true →
      ∃ k : Fin 16, g ≤ |2 * prefInt b k.val - prefInt b 15|
  | rem, i, s, mx, mn, p, n, hrem, hs, hmx, hmn, hp, hn, hcheck => by
    cases hcond :
        (decide (g ≤ mx - mn) || decide (g ≤ 2 * mx - (s + p)) || decide (g ≤ (s - n) - 2 * mn))
    · unfold checkBB at hcheck
      rw [hcond] at hcheck
      cases rem with
      | zero =>
        cases hcheck
      | succ r =>
        change ((checkBB g r (i + 1) (s + (vInt i : ℤ)) (imax mx (s + (vInt i : ℤ))) mn
            (p - (vInt i : ℤ)) (n - (uInt i : ℤ)) &&
          checkBB g r (i + 1) (s - (uInt i : ℤ)) mx (imin mn (s - (uInt i : ℤ)))
            (p - (vInt i : ℤ)) (n - (uInt i : ℤ))) = true) at hcheck
        rcases Bool.and_eq_true_iff.mp hcheck with ⟨hcheck1, hcheck0⟩
        have hi : i < 15 := by omega
        have hnext : (i + 1) + r = 15 := by omega
        have hp' : p - (vInt i : ℤ) = (sufSum vInt r (i + 1) : ℤ) := by
          have hsv : (sufSum vInt (r + 1) i : ℤ) = (vInt i : ℤ) + (sufSum vInt r (i + 1) : ℤ) := by
            simp [sufSum, Nat.cast_add]
          linarith
        have hn' : n - (uInt i : ℤ) = (sufSum uInt r (i + 1) : ℤ) := by
          have hsu : (sufSum uInt (r + 1) i : ℤ) = (uInt i : ℤ) + (sufSum uInt r (i + 1) : ℤ) := by
            simp [sufSum, Nat.cast_add]
          linarith
        cases hb : b ⟨i, hi⟩
        · have hs0 : s - (uInt i : ℤ) = prefInt b (i + 1) := by
            rw [prefInt_succ b i hi, zInt, hb]
            dsimp
            linarith
          have hmn0 : ∃ kmn : Fin 16, prefInt b kmn.val = imin mn (s - (uInt i : ℤ)) := by
            rcases imin_eq_left_or_right mn (s - (uInt i : ℤ)) with heq | heq
            · rcases hmn with ⟨kmn, hkmn⟩
              exact ⟨kmn, by rw [heq, hkmn]⟩
            · exact ⟨⟨i + 1, by omega⟩, by rw [heq, hs0]⟩
          exact checkBB_sound g b r (i + 1) (s - (uInt i : ℤ)) mx (imin mn (s - (uInt i : ℤ)))
            (p - (vInt i : ℤ)) (n - (uInt i : ℤ)) hnext hs0 hmx hmn0 hp' hn' hcheck0
        · have hs1 : s + (vInt i : ℤ) = prefInt b (i + 1) := by
            rw [prefInt_succ b i hi, zInt, hb]
            dsimp
            linarith
          have hmx1 : ∃ kmx : Fin 16, prefInt b kmx.val = imax mx (s + (vInt i : ℤ)) := by
            rcases imax_eq_left_or_right mx (s + (vInt i : ℤ)) with heq | heq
            · rcases hmx with ⟨kmx, hkmx⟩
              exact ⟨kmx, by rw [heq, hkmx]⟩
            · exact ⟨⟨i + 1, by omega⟩, by rw [heq, hs1]⟩
          exact checkBB_sound g b r (i + 1) (s + (vInt i : ℤ)) (imax mx (s + (vInt i : ℤ))) mn
            (p - (vInt i : ℤ)) (n - (uInt i : ℤ)) hnext hs1 hmx1 hmn hp' hn' hcheck1
    · simp only [Bool.or_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with (h1 | h2) | h3
      · rcases hmx with ⟨kmx, hkmx⟩
        rcases hmn with ⟨kmn, hkmn⟩
        rcases le_total (2 * mx - prefInt b 15) (prefInt b 15 - 2 * mn) with hle | hle
        · refine ⟨kmn, ?_⟩
          have hneg : g ≤ -(2 * prefInt b kmn.val - prefInt b 15) := by linarith
          exact hneg.trans (neg_le_abs _)
        · refine ⟨kmx, ?_⟩
          have hpos : g ≤ 2 * prefInt b kmx.val - prefInt b 15 := by linarith
          exact hpos.trans (le_abs_self _)
      · rcases hmx with ⟨kmx, hkmx⟩
        have hbnd := (sufSum_bounds b rem i hrem).2
        refine ⟨kmx, ?_⟩
        have hpos : g ≤ 2 * prefInt b kmx.val - prefInt b 15 := by linarith
        exact hpos.trans (le_abs_self _)
      · rcases hmn with ⟨kmn, hkmn⟩
        have hbnd := (sufSum_bounds b rem i hrem).1
        refine ⟨kmn, ?_⟩
        have hneg : g ≤ -(2 * prefInt b kmn.val - prefInt b 15) := by linarith
        exact hneg.trans (neg_le_abs _)

/-- Pure kernel verification of the 569-leaf dyadic B&B tree (`18 / 16 = 9 / 8`, zero `native_decide`). -/
theorem checkBB_cert :
    checkBB 18 15 0 0 0 0 (sufSum vInt 15 0 : ℤ) (sufSum uInt 15 0 : ℤ) = true := rfl

theorem cap_cert : ∀ i : Fin 15, uInt i.val + vInt i.val ≤ 16 := by decide

end RingLoadingNineEighths

/-- Formalized `9 / 8` lower bound for the Schrijver–Seymour–Winkler ring loading sequence
    constant `C_95a` (`teorth/optimizationproblems/constants/95a.md`, Problem 61 of AlphaEvolve). -/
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
  open RingLoadingNineEighths in
  refine ⟨(9 : ℚ) / 8, 15, uReal, vReal, le_rfl, by decide, ?_, ?_⟩
  · intro i
    refine ⟨div_nonneg (Nat.cast_nonneg _) (by norm_num),
            div_nonneg (Nat.cast_nonneg _) (by norm_num), ?_⟩
    unfold RingLoadingNineEighths.uReal RingLoadingNineEighths.vReal
    rw [← add_div, div_le_one (by norm_num : (0 : ℝ) < 16)]
    have hci : ((RingLoadingNineEighths.uInt i.val + RingLoadingNineEighths.vInt i.val : ℕ) : ℝ) ≤ (16 : ℝ) := by
      exact_mod_cast RingLoadingNineEighths.cap_cert i
    simpa [Nat.cast_add] using hci
  · intro b
    obtain ⟨k, hk⟩ := RingLoadingNineEighths.checkBB_sound 18 b 15 0 0 0 0
      (RingLoadingNineEighths.sufSum RingLoadingNineEighths.vInt 15 0 : ℤ)
      (RingLoadingNineEighths.sufSum RingLoadingNineEighths.uInt 15 0 : ℤ)
      rfl (RingLoadingNineEighths.prefInt_zero b).symm
      ⟨⟨0, by decide⟩, RingLoadingNineEighths.prefInt_zero b⟩
      ⟨⟨0, by decide⟩, RingLoadingNineEighths.prefInt_zero b⟩
      rfl rfl RingLoadingNineEighths.checkBB_cert
    refine ⟨k, ?_⟩
    have hstep : ∀ i : Fin 15,
        (if b i then RingLoadingNineEighths.vReal i else -RingLoadingNineEighths.uReal i) =
        (RingLoadingNineEighths.zInt b i : ℝ) / (16 : ℝ) := by
      intro i
      unfold RingLoadingNineEighths.uReal RingLoadingNineEighths.vReal RingLoadingNineEighths.zInt
      cases b i
      · simp [neg_div]
      · simp
    have hsum1 :
        (∑ i ∈ Finset.univ.filter (fun i : Fin 15 => i.val < k.val),
            if b i then RingLoadingNineEighths.vReal i else -RingLoadingNineEighths.uReal i) =
        (RingLoadingNineEighths.prefInt b k.val : ℝ) / (16 : ℝ) := by
      rw [Finset.sum_congr rfl (fun i _ => hstep i), RingLoadingNineEighths.sum_div_const,
          ← RingLoadingNineEighths.int_cast_sum]
      rfl
    have hfilt : Finset.univ.filter (fun i : Fin 15 => k.val ≤ i.val) =
        Finset.univ.filter (fun i : Fin 15 => ¬ (i.val < k.val)) := by
      ext i
      simp
    have hpart : RingLoadingNineEighths.prefInt b k.val +
        (∑ i ∈ Finset.univ.filter (fun i : Fin 15 => k.val ≤ i.val), RingLoadingNineEighths.zInt b i) =
        RingLoadingNineEighths.prefInt b 15 := by
      rw [hfilt, RingLoadingNineEighths.prefInt, RingLoadingNineEighths.prefInt_full]
      exact Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : Fin 15 => i.val < k.val) (RingLoadingNineEighths.zInt b)
    have hsum2 :
        (∑ i ∈ Finset.univ.filter (fun i : Fin 15 => k.val ≤ i.val),
            if b i then RingLoadingNineEighths.vReal i else -RingLoadingNineEighths.uReal i) =
        ((RingLoadingNineEighths.prefInt b 15 - RingLoadingNineEighths.prefInt b k.val : ℤ) : ℝ) / (16 : ℝ) := by
      rw [Finset.sum_congr rfl (fun i _ => hstep i), RingLoadingNineEighths.sum_div_const,
          ← RingLoadingNineEighths.int_cast_sum]
      have hsub : (∑ i ∈ Finset.univ.filter (fun i : Fin 15 => k.val ≤ i.val), RingLoadingNineEighths.zInt b i) =
          RingLoadingNineEighths.prefInt b 15 - RingLoadingNineEighths.prefInt b k.val := by
        linarith
      rw [hsub]
    have hdiff :
        (∑ i ∈ Finset.univ.filter (fun i : Fin 15 => i.val < k.val),
            if b i then RingLoadingNineEighths.vReal i else -RingLoadingNineEighths.uReal i) -
        (∑ i ∈ Finset.univ.filter (fun i : Fin 15 => k.val ≤ i.val),
            if b i then RingLoadingNineEighths.vReal i else -RingLoadingNineEighths.uReal i) =
        ((2 * RingLoadingNineEighths.prefInt b k.val - RingLoadingNineEighths.prefInt b 15 : ℤ) : ℝ) / (16 : ℝ) := by
      rw [hsum1, hsum2, ← sub_div]
      congr 1
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      linarith
    rw [hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    have hkR : (18 : ℝ) ≤ |((2 * RingLoadingNineEighths.prefInt b k.val - RingLoadingNineEighths.prefInt b 15 : ℤ) : ℝ)| := by
      have hk' : ((18 : ℤ) : ℝ) ≤ ((|2 * RingLoadingNineEighths.prefInt b k.val - RingLoadingNineEighths.prefInt b 15| : ℤ) : ℝ) :=
        Int.cast_le.mpr hk
      simpa [Int.cast_abs] using hk'
    have hq : (((9 : ℚ) / 8 : ℚ) : ℝ) = (18 : ℝ) / (16 : ℝ) := by
      norm_num
    rw [hq]
    linarith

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
  classical
  refine ⟨15, RingLoadingNineEighths.uReal, RingLoadingNineEighths.vReal, by decide, ?_, ?_⟩
  · intro i
    refine ⟨div_nonneg (Nat.cast_nonneg _) (by norm_num),
            div_nonneg (Nat.cast_nonneg _) (by norm_num), ?_⟩
    unfold RingLoadingNineEighths.uReal RingLoadingNineEighths.vReal
    rw [← add_div, div_le_one (by norm_num : (0 : ℝ) < 16)]
    have hci : ((RingLoadingNineEighths.uInt i.val + RingLoadingNineEighths.vInt i.val : ℕ) : ℝ) ≤ (16 : ℝ) := by
      exact_mod_cast RingLoadingNineEighths.cap_cert i
    simpa [Nat.cast_add] using hci
  · intro z hz
    let b : Fin 15 → Bool := fun i => decide (z i = RingLoadingNineEighths.vReal i)
    have hzb : ∀ i : Fin 15, (if b i then RingLoadingNineEighths.vReal i else -RingLoadingNineEighths.uReal i) = z i := by
      intro i
      by_cases h : z i = RingLoadingNineEighths.vReal i
      · simp [b, h]
      · rcases hz i with hv | hu
        · exact absurd hv h
        · simp only [b, decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
          exact hu.symm
    obtain ⟨k, hk⟩ := RingLoadingNineEighths.checkBB_sound 18 b 15 0 0 0 0
      (RingLoadingNineEighths.sufSum RingLoadingNineEighths.vInt 15 0 : ℤ)
      (RingLoadingNineEighths.sufSum RingLoadingNineEighths.uInt 15 0 : ℤ)
      rfl (RingLoadingNineEighths.prefInt_zero b).symm
      ⟨⟨0, by decide⟩, RingLoadingNineEighths.prefInt_zero b⟩
      ⟨⟨0, by decide⟩, RingLoadingNineEighths.prefInt_zero b⟩
      rfl rfl RingLoadingNineEighths.checkBB_cert
    refine ⟨k, ?_⟩
    have hstep : ∀ i : Fin 15, z i = (RingLoadingNineEighths.zInt b i : ℝ) / (16 : ℝ) := by
      intro i
      rw [← hzb i]
      unfold RingLoadingNineEighths.uReal RingLoadingNineEighths.vReal RingLoadingNineEighths.zInt
      cases b i
      · simp [neg_div]
      · simp
    have hsum1 :
        (∑ i ∈ Finset.univ.filter (fun i : Fin 15 => i.val < k.val), z i) =
        (RingLoadingNineEighths.prefInt b k.val : ℝ) / (16 : ℝ) := by
      rw [Finset.sum_congr rfl (fun i _ => hstep i), RingLoadingNineEighths.sum_div_const,
          ← RingLoadingNineEighths.int_cast_sum]
      rfl
    have hfilt : Finset.univ.filter (fun i : Fin 15 => k.val ≤ i.val) =
        Finset.univ.filter (fun i : Fin 15 => ¬ (i.val < k.val)) := by
      ext i
      simp
    have hpart : RingLoadingNineEighths.prefInt b k.val +
        (∑ i ∈ Finset.univ.filter (fun i : Fin 15 => k.val ≤ i.val), RingLoadingNineEighths.zInt b i) =
        RingLoadingNineEighths.prefInt b 15 := by
      rw [hfilt, RingLoadingNineEighths.prefInt, RingLoadingNineEighths.prefInt_full]
      exact Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : Fin 15 => i.val < k.val) (RingLoadingNineEighths.zInt b)
    have hsum2 :
        (∑ i ∈ Finset.univ.filter (fun i : Fin 15 => k.val ≤ i.val), z i) =
        ((RingLoadingNineEighths.prefInt b 15 - RingLoadingNineEighths.prefInt b k.val : ℤ) : ℝ) / (16 : ℝ) := by
      rw [Finset.sum_congr rfl (fun i _ => hstep i), RingLoadingNineEighths.sum_div_const,
          ← RingLoadingNineEighths.int_cast_sum]
      have hsub : (∑ i ∈ Finset.univ.filter (fun i : Fin 15 => k.val ≤ i.val), RingLoadingNineEighths.zInt b i) =
          RingLoadingNineEighths.prefInt b 15 - RingLoadingNineEighths.prefInt b k.val := by
        linarith
      rw [hsub]
    have hdiff :
        (∑ i ∈ Finset.univ.filter (fun i : Fin 15 => i.val < k.val), z i) -
        (∑ i ∈ Finset.univ.filter (fun i : Fin 15 => k.val ≤ i.val), z i) =
        ((2 * RingLoadingNineEighths.prefInt b k.val - RingLoadingNineEighths.prefInt b 15 : ℤ) : ℝ) / (16 : ℝ) := by
      rw [hsum1, hsum2, ← sub_div]
      congr 1
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      linarith
    rw [hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    have hkR : (18 : ℝ) ≤ |((2 * RingLoadingNineEighths.prefInt b k.val - RingLoadingNineEighths.prefInt b 15 : ℤ) : ℝ)| := by
      have hk' : ((18 : ℤ) : ℝ) ≤ ((|2 * RingLoadingNineEighths.prefInt b k.val - RingLoadingNineEighths.prefInt b 15| : ℤ) : ℝ) :=
        Int.cast_le.mpr hk
      simpa [Int.cast_abs] using hk'
    linarith

end RingLoading
