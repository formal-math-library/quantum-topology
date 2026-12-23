/-
The colouring of the turning trefoil on the two sides of a double curve.
-/
import Canon.Lemmas.SurfaceKnot.TwistSpun.Plane
import Canon.Lemmas.SurfaceKnot.TwistSpun.Height

/-!
# The two sides of a double curve

Near a point that lies on one curve of the lower decker set only, the colouring takes one value
before the curve and one after it, and with the colour at the point above these two add up to
zero: this is the rule of a colouring by the dihedral quandle of order three.

## Main results

* `SurfaceKnot.TwistSpun.eventually_sides_plus`, `SurfaceKnot.TwistSpun.eventually_sides_minus`:
  the two values;
* `SurfaceKnot.TwistSpun.rule_plus`, `SurfaceKnot.TwistSpun.rule_minus`: the rule.
-/

noncomputable section

open Real Set Filter Topology

namespace SurfaceKnot.TwistSpun

theorem floor_two_sided {X : Type*} [TopologicalSpace X] {x : X} {f : X → ℝ}
    (hf : ContinuousAt f x) {k : ℤ} (h : f x = 2 * π * k) :
    ∀ᶠ y in 𝓝 x, ⌊f y / (2 * π)⌋ = if f y < 2 * π * k then k - 1 else k := by
  have h2 : (0 : ℝ) < 2 * π := by positivity
  filter_upwards [hf.eventually (Ioo_mem_nhds (show 2 * π * ((k : ℝ) - 1) < f x by rw [h]; linarith)
    (show f x < 2 * π * ((k : ℝ) + 1) by rw [h]; linarith))] with y hy
  rw [Int.floor_eq_iff, le_div_iff₀ h2, div_lt_iff₀ h2]
  split_ifs with hlt <;> push_cast <;> constructor <;> linarith [hy.1, hy.2]

/-- Near a parameter the sign is that of the parameter, or the two counts of turns make it
unimportant. -/
theorem shiftOfTurns_sign {t₀ : ℝ} {n m : ℤ}
    (h0 : t₀ = 0 → n - m = -3 ∨ n - m = -2) :
    ∀ᶠ t in 𝓝 t₀, shiftOfTurns (decide (t < 0)) n m = shiftOfTurns (decide (t₀ < 0)) n m := by
  rcases lt_trichotomy t₀ 0 with h | h | h
  · filter_upwards [eventually_lt_nhds h] with t ht
    rw [decide_eq_true ht, decide_eq_true h]
  · refine Eventually.of_forall fun t => ?_
    have h' := h0 h
    cases decide (t < 0) <;> cases decide (t₀ < 0) <;>
      simp only [shiftOfTurns, Int.even_iff, Bool.false_eq_true, if_false, if_true] <;>
      split_ifs <;> first | rfl | (exfalso; omega)
  · filter_upwards [eventually_gt_nhds h] with t ht
    rw [decide_eq_false (not_lt.2 (le_of_lt ht)), decide_eq_false (not_lt.2 h.le)]

theorem exact_sub {a b : ℝ} {k j : ℤ} (ha : a = 2 * π * k)
    (hd : b - a ∈ Ioo (2 * π * (j : ℝ)) (2 * π * ((j : ℝ) + 1))) :
    ⌊b / (2 * π)⌋ = k + j := by
  have h2 : (0 : ℝ) < 2 * π := by positivity
  rw [Int.floor_eq_iff, le_div_iff₀ h2, div_lt_iff₀ h2]
  push_cast
  constructor <;> linarith [hd.1, hd.2]

theorem exact_sub' {a b : ℝ} {k j : ℤ} (hb : b = 2 * π * k)
    (hd : b - a ∈ Ioo (2 * π * (j : ℝ)) (2 * π * ((j : ℝ) + 1))) :
    ⌊a / (2 * π)⌋ = k - j - 1 := by
  have h2 : (0 : ℝ) < 2 * π := by positivity
  rw [Int.floor_eq_iff, le_div_iff₀ h2, div_lt_iff₀ h2]
  push_cast
  constructor <;> linarith [hd.1, hd.2]

theorem deckerGap_zero :
    deckerPlus 0 - deckerMinus 0 ∈ Ioo (2 * π * ((2 : ℤ) : ℝ)) (2 * π * (((2 : ℤ) : ℝ) + 1)) := by
  rw [deckerPlus_sub_deckerMinus, chordGap_zero, if_pos (by norm_num)]
  push_cast
  constructor <;> linarith [pi_pos]

/-- The colouring on the two sides of a curve of the first family. -/
theorem eventually_sides_plus {φ t : ℝ} {k : ℤ} (ht : t ∈ Ioo (-2 : ℝ) 2) (h1 : t ≠ 1)
    (he : φ - deckerPlus t = 2 * π * k)
    (hm : t ≠ -1 → ∀ j : ℤ, φ - deckerMinus t ≠ 2 * π * j) :
    ∀ᶠ q in 𝓝 ((φ, t) : ℝ × ℝ), colourShift q = shiftOfTurns (decide (t < 0))
      (if q.1 - deckerPlus q.2 < 2 * π * k then k - 1 else k) (turnsMinus (φ, t)) := by
  have hsnd := continuous_snd.tendsto ((φ, t) : ℝ × ℝ)
  have hn : ∀ᶠ q in 𝓝 ((φ, t) : ℝ × ℝ), turnsPlus q =
      if q.1 - deckerPlus q.2 < 2 * π * k then k - 1 else k :=
    floor_two_sided (f := fun q : ℝ × ℝ => q.1 - deckerPlus q.2)
      (continuous_fst.continuousAt.sub (ContinuousAt.comp (g := deckerPlus) (f := Prod.snd)
        (x := ((φ, t) : ℝ × ℝ)) (continuousAt_deckerPlus h1) continuous_snd.continuousAt)) he
  by_cases hm1 : t = -1
  · subst hm1
    have hM : turnsMinus (φ, -1) = k + 1 :=
      exact_sub (a := φ - deckerPlus (-1)) he (by
        rw [sub_sub_sub_cancel_left]; exact decker_gap_near_neg_one.self_of_nhds)
    filter_upwards [hn, hsnd.eventually (decker_gap_near_neg_one.and
      (Ioo_mem_nhds (show (-2 : ℝ) < -1 by norm_num) (show (-1 : ℝ) < 0 by norm_num)))]
      with q hq ⟨hg, hI⟩
    rw [colourShift, if_pos (show q.2 ∈ Ioo (-2 : ℝ) 2 from ⟨hI.1, by linarith [hI.2]⟩),
      decide_eq_true hI.2, decide_eq_true (show (-1 : ℝ) < 0 by norm_num),
      shiftOfTurns_of_sub _ (by simpa using turns_sub q.1 q.2 hg),
      shiftOfTurns_of_sub _ (by rw [hM]; split_ifs <;> omega), if_pos rfl, if_pos rfl, hq]
  have key : ∀ n : ℤ, (n = k - 1 ∨ n = k) → ∀ᶠ s in 𝓝 t,
      shiftOfTurns (decide (s < 0)) n (turnsMinus (φ, t)) =
        shiftOfTurns (decide (t < 0)) n (turnsMinus (φ, t)) := by
    refine fun n hn' => shiftOfTurns_sign fun h0 => ?_
    subst h0
    have hM : turnsMinus (φ, 0) = k + 2 :=
      exact_sub (a := φ - deckerPlus 0) he (by rw [sub_sub_sub_cancel_left]; exact deckerGap_zero)
    rw [hM]
    omega
  filter_upwards [hn, eventually_turnsMinus_eq (q := (φ, t)) hm1 (hm hm1),
    hsnd.eventually (((key (k - 1) (Or.inl rfl)).and (key k (Or.inr rfl))).and
      (show ∀ᶠ s in 𝓝 t, s ∈ Ioo (-2 : ℝ) 2 from Ioo_mem_nhds ht.1 ht.2))]
    with q hq hq' ⟨⟨hk, hk'⟩, hI⟩
  rw [colourShift, if_pos hI, hq, hq']
  split_ifs
  · exact hk
  · exact hk'

/-- The colouring on the two sides of a curve of the second family. -/
theorem eventually_sides_minus {φ t : ℝ} {k : ℤ} (ht : t ∈ Ioo (-2 : ℝ) 2) (h1 : t ≠ -1)
    (he : φ - deckerMinus t = 2 * π * k)
    (hp : t ≠ 1 → ∀ j : ℤ, φ - deckerPlus t ≠ 2 * π * j) :
    ∀ᶠ q in 𝓝 ((φ, t) : ℝ × ℝ), colourShift q = shiftOfTurns (decide (t < 0))
      (turnsPlus (φ, t)) (if q.1 - deckerMinus q.2 < 2 * π * k then k - 1 else k) := by
  have hsnd := continuous_snd.tendsto ((φ, t) : ℝ × ℝ)
  have hn : ∀ᶠ q in 𝓝 ((φ, t) : ℝ × ℝ), turnsMinus q =
      if q.1 - deckerMinus q.2 < 2 * π * k then k - 1 else k :=
    floor_two_sided (f := fun q : ℝ × ℝ => q.1 - deckerMinus q.2)
      (continuous_fst.continuousAt.sub (ContinuousAt.comp (g := deckerMinus) (f := Prod.snd)
        (x := ((φ, t) : ℝ × ℝ)) (continuousAt_deckerMinus h1) continuous_snd.continuousAt)) he
  by_cases hp1 : t = 1
  · subst hp1
    have hN : turnsPlus (φ, 1) = k - 1 - 1 :=
      exact_sub' (a := φ - deckerPlus 1) (b := φ - deckerMinus 1) (j := 1) he (by
        rw [sub_sub_sub_cancel_left]; exact decker_gap_near_one.self_of_nhds)
    filter_upwards [hn, hsnd.eventually (decker_gap_near_one.and
      (Ioo_mem_nhds (show (0 : ℝ) < 1 by norm_num) (show (1 : ℝ) < 2 by norm_num)))]
      with q hq ⟨hg, hI⟩
    rw [colourShift, if_pos (show q.2 ∈ Ioo (-2 : ℝ) 2 from ⟨by linarith [hI.1], hI.2⟩),
      decide_eq_false (not_lt.2 (le_of_lt hI.1)), decide_eq_false (show ¬(1 : ℝ) < 0 by norm_num),
      shiftOfTurns_of_sub _ (by simpa using turns_sub q.1 q.2 hg),
      shiftOfTurns_of_sub _ (by rw [hN]; split_ifs <;> omega)]
    simp only [Bool.false_eq_true, if_false, hq]
  have key : ∀ n : ℤ, (n = k - 1 ∨ n = k) → ∀ᶠ s in 𝓝 t,
      shiftOfTurns (decide (s < 0)) (turnsPlus (φ, t)) n =
        shiftOfTurns (decide (t < 0)) (turnsPlus (φ, t)) n := by
    refine fun n hn' => shiftOfTurns_sign fun h0 => ?_
    subst h0
    have hN : turnsPlus (φ, 0) = k - 2 - 1 :=
      exact_sub' (a := φ - deckerPlus 0) (b := φ - deckerMinus 0) (j := 2) he
        (by rw [sub_sub_sub_cancel_left]; exact deckerGap_zero)
    rw [hN]
    omega
  filter_upwards [hn, eventually_turnsPlus_eq (q := (φ, t)) hp1 (hp hp1),
    hsnd.eventually (((key (k - 1) (Or.inl rfl)).and (key k (Or.inr rfl))).and
      (show ∀ᶠ s in 𝓝 t, s ∈ Ioo (-2 : ℝ) 2 from Ioo_mem_nhds ht.1 ht.2))]
    with q hq hq' ⟨⟨hk, hk'⟩, hI⟩
  rw [colourShift, if_pos hI, hq, hq']
  split_ifs
  · exact hk
  · exact hk'

/-- A point that is not one of `±1, ±2` is one of three in a plane. -/
theorem exists_isPlane {t : ℝ} (ht : t ∈ Ioo (-2 : ℝ) 2) (h1 : t ≠ 1) (h2 : t ≠ -1) :
    ∃ r i, IsPlane r ∧ r i = t := by
  have ht' := Ioo_subset_Icc_self ht
  have hs := thirdLeft_add_thirdRight t
  have hm := third_mul t ht'
  have hlt := thirdLeft_lt_thirdRight ht
  have hprod : thirdLeft t * thirdRight t + t * (thirdLeft t + thirdRight t) = -3 := by
    rw [hm, hs]; ring
  rcases lt_or_gt_of_ne h2 with h | h
  · exact ⟨![t, thirdLeft t, thirdRight t], 0,
      ⟨lt_thirdLeft ⟨ht.1.le, h⟩, hlt, by simp; linarith, by simp; linarith⟩, rfl⟩
  rcases lt_or_gt_of_ne h1 with h' | h'
  · exact ⟨![thirdLeft t, t, thirdRight t], 1,
      ⟨thirdLeft_lt ⟨h, ht.2.le⟩, lt_thirdRight ⟨ht.1.le, h'⟩, by simp; linarith,
        by simp; linarith⟩, rfl⟩
  · exact ⟨![thirdLeft t, thirdRight t, t], 2,
      ⟨hlt, thirdRight_lt ⟨h', ht.2.le⟩, by simp; linarith, by simp; linarith⟩, rfl⟩

/-- The rule on a curve of the first family, away from the triple points. -/
theorem rule_plus_of_ne {φ t : ℝ} {k : ℤ} (ht : t ∈ Ioo (-2 : ℝ) 2) (h1 : t ≠ 1)
    (hc : cubic t ^ 2 ≠ 1) (he : φ - deckerPlus t = 2 * π * k) :
    shiftOfTurns (decide (t < 0)) (k - 1) (turnsMinus (φ, t)) +
      shiftOfTurns (decide (t < 0)) k (turnsMinus (φ, t)) +
        colourShift (φ, thirdRight t) = 0 := by
  by_cases h2 : t = -1
  · subst h2
    have hM : turnsMinus (φ, -1) = k + 1 :=
      exact_sub (a := φ - deckerPlus (-1)) he (by
        rw [sub_sub_sub_cancel_left]; exact decker_gap_near_neg_one.self_of_nhds)
    have hR := (thirdLeft_eq (a := -1) (b := -1) (c := 2) (by norm_num) (by norm_num)
      (by norm_num)).2
    rw [hR, colourShift, if_neg (fun hh => lt_irrefl _ hh.2), add_zero, hM,
      decide_eq_true (show (-1 : ℝ) < 0 by norm_num), shiftOfTurns_of_sub _ (by omega),
      shiftOfTurns_of_sub _ (by omega), if_pos rfl, if_pos rfl]
    rcases Int.even_or_odd k with hk | hk
    · rw [if_pos hk, if_neg (by simp [parity_simps, hk])]; decide
    · rw [if_neg (Int.not_even_iff_odd.2 hk), if_pos (by simp [parity_simps, hk])]; decide
  obtain ⟨r, i, h, rfl⟩ := exists_isPlane ht h1 h2
  have hcr : cubic (r 1) ^ 2 ≠ 1 := by
    fin_cases i <;> simp only [Fin.isValue, Fin.reduceFinMk, Fin.zero_eta] at hc
    · rwa [h.cubic_eq.1] at hc
    · exact hc
    · rwa [h.cubic_eq.2] at hc
  set l := decide (1 < cubic (r 1))
  have hl := isFlag_decide r
  set N := halfTurns φ r
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, a2, b2⟩ := h.turns_eq φ
  have hadm := fun l' (hl' : IsFlag l' r) => h.isAdmissible φ hl' hcr
  fin_cases i <;> simp only [Fin.isValue, Fin.reduceFinMk, Fin.zero_eta] at he h1 h2 hc ht ⊢
  · rw [deckerPlus, h.third_zero.1, if_pos (show r 0 < 1 by linarith [h.mem_zero.2])] at he
    have hm : φ - chordAngle (r 1) = ((2 * k + 1 : ℤ) : ℝ) * π := by push_cast; linarith
    have hN : N 1 = 2 * k + 1 := by
      simp only [N, halfTurns, hm, mul_div_cancel_right₀ _ pi_ne_zero, Int.floor_intCast]
    have hrule := planeShift_rule (N := N) 1 (hadm l hl) (h.isAdmissible_before hm hl hcr)
    rw [h.third_zero.2, h.colourShift_eq φ hl hcr 2, b0,
      decide_eq_true (show r 0 < 0 by linarith [h.mem_zero.2])]
    have hodd : Odd (N 1) := ⟨k, hN⟩
    simp only [lowerPoint, upperPoint, if_pos hodd, Fin.reduceEq, if_false] at hrule
    refine Eq.trans ?_ hrule
    simp only [planeShift, N, l, before, Matrix.cons_val, Fin.reduceEq, if_true, if_false] at hN ⊢
    simp only [hN,
      show (2 * k + 1 - 1 - 1) / 2 = k - 1 by omega, show (2 * k + 1 - 1) / 2 = k by omega]
  · rw [deckerPlus, h.third_one.1, if_pos h.mem_one.2] at he
    have hm : φ - chordAngle (r 0) = ((2 * k + 1 : ℤ) : ℝ) * π := by push_cast; linarith
    have hN : N 0 = 2 * k + 1 := by
      simp only [N, halfTurns, hm, mul_div_cancel_right₀ _ pi_ne_zero, Int.floor_intCast]
    have hrule := planeShift_rule (N := N) 0 (hadm l hl) (h.isAdmissible_before hm hl hcr)
    have hodd : Odd (N 0) := ⟨k, hN⟩
    simp only [lowerPoint, upperPoint, if_pos hodd, Fin.reduceEq, if_false, if_true] at hrule
    rw [h.third_one.2, h.colourShift_eq φ hl hcr 2, b1]
    refine Eq.trans ?_ hrule
    rw [← h.shiftOfTurns_decide hl hcr (fun l' hl' => h.isAdmissible_before hm hl' hcr),
      ← h.shiftOfTurns_decide hl hcr hadm]
    simp only [before, Fin.reduceEq, if_true, if_false, N, l] at hN ⊢
    simp only [hN,
      show (2 * k + 1 - 1 - 1) / 2 = k - 1 by omega, show (2 * k + 1 - 1) / 2 = k by omega]
  · rw [deckerPlus, h.third_two.1, if_neg (show ¬ r 2 < 1 by linarith [h.mem_two.1]),
      add_zero] at he
    have hm : φ - chordAngle (r 0) = ((2 * k : ℤ) : ℝ) * π := by push_cast; linarith
    have hN : N 0 = 2 * k := by
      simp only [N, halfTurns, hm, mul_div_cancel_right₀ _ pi_ne_zero, Int.floor_intCast]
    have hrule := planeShift_rule (N := N) 0 (hadm l hl) (h.isAdmissible_before hm hl hcr)
    have hev : ¬ Odd (N 0) := by rw [hN, Int.not_odd_iff_even]; exact even_two_mul k
    simp only [lowerPoint, upperPoint, if_neg hev, Fin.reduceEq, if_false, if_true] at hrule
    rw [h.third_two.2, h.colourShift_eq φ hl hcr 1, b2,
      decide_eq_false (show ¬ r 2 < 0 by linarith [h.mem_two.1])]
    refine Eq.trans ?_ hrule
    simp only [planeShift, N, l, before, Matrix.cons_val, Fin.reduceEq, if_true, if_false] at hN ⊢
    simp only [hN,
      show (2 * k - 1) / 2 = k - 1 by omega, show 2 * k / 2 = k by omega]

/-- The rule on a curve of the second family, away from the triple points. -/
theorem rule_minus_of_ne {φ t : ℝ} {k : ℤ} (ht : t ∈ Ioo (-2 : ℝ) 2) (h1 : t ≠ -1)
    (hc : cubic t ^ 2 ≠ 1) (he : φ - deckerMinus t = 2 * π * k) :
    shiftOfTurns (decide (t < 0)) (turnsPlus (φ, t)) (k - 1) +
      shiftOfTurns (decide (t < 0)) (turnsPlus (φ, t)) k +
        colourShift (φ, thirdLeft t) = 0 := by
  by_cases h2 : t = 1
  · subst h2
    have hN : turnsPlus (φ, 1) = k - 1 - 1 :=
      exact_sub' (a := φ - deckerPlus 1) (b := φ - deckerMinus 1) (j := 1) he (by
        rw [sub_sub_sub_cancel_left]; exact decker_gap_near_one.self_of_nhds)
    have hL := (thirdLeft_eq (a := 1) (b := -2) (c := 1) (by norm_num) (by norm_num)
      (by norm_num)).1
    rw [hL, colourShift, if_neg (fun hh => lt_irrefl _ hh.1), add_zero, hN,
      decide_eq_false (show ¬(1 : ℝ) < 0 by norm_num), shiftOfTurns_of_sub _ (by omega),
      shiftOfTurns_of_sub _ (by omega)]
    simp only [Bool.false_eq_true, if_false]
    rcases Int.even_or_odd k with hk | hk
    · rw [if_pos hk, if_neg (by simp [parity_simps, hk])]; decide
    · rw [if_neg (Int.not_even_iff_odd.2 hk), if_pos (by simp [parity_simps, hk])]; decide
  obtain ⟨r, i, h, rfl⟩ := exists_isPlane ht h2 h1
  have hcr : cubic (r 1) ^ 2 ≠ 1 := by
    fin_cases i <;> simp only [Fin.isValue, Fin.reduceFinMk, Fin.zero_eta] at hc
    · rwa [h.cubic_eq.1] at hc
    · exact hc
    · rwa [h.cubic_eq.2] at hc
  set l := decide (1 < cubic (r 1))
  have hl := isFlag_decide r
  set N := halfTurns φ r
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, a2, b2⟩ := h.turns_eq φ
  have hadm := fun l' (hl' : IsFlag l' r) => h.isAdmissible φ hl' hcr
  fin_cases i <;> simp only [Fin.isValue, Fin.reduceFinMk, Fin.zero_eta] at he h1 h2 hc ht ⊢
  · rw [deckerMinus, h.third_zero.2, if_pos h.mem_zero.2] at he
    have hm : φ - chordAngle (r 2) = ((2 * k + 1 : ℤ) : ℝ) * π := by push_cast; linarith
    have hN : N 2 = 2 * k + 1 := by
      simp only [N, halfTurns, hm, mul_div_cancel_right₀ _ pi_ne_zero, Int.floor_intCast]
    have hrule := planeShift_rule (N := N) 2 (hadm l hl) (h.isAdmissible_before hm hl hcr)
    have hodd : Odd (N 2) := ⟨k, hN⟩
    simp only [lowerPoint, upperPoint, if_pos hodd, Fin.reduceEq, if_false, if_true] at hrule
    rw [h.third_zero.1, h.colourShift_eq φ hl hcr 1, a0,
      decide_eq_true (show r 0 < 0 by linarith [h.mem_zero.2])]
    refine Eq.trans ?_ hrule
    simp only [planeShift, N, l, before, Matrix.cons_val, Fin.reduceEq, if_true, if_false] at hN ⊢
    simp only [hN,
      show (2 * k + 1 - 1 - 1) / 2 = k - 1 by omega, show (2 * k + 1 - 1) / 2 = k by omega]
  · rw [deckerMinus, h.third_one.2, if_neg (show ¬ r 1 < -1 by linarith [h.mem_one.1]),
      add_zero] at he
    have hm : φ - chordAngle (r 2) = ((2 * k : ℤ) : ℝ) * π := by push_cast; linarith
    have hN : N 2 = 2 * k := by
      simp only [N, halfTurns, hm, mul_div_cancel_right₀ _ pi_ne_zero, Int.floor_intCast]
    have hrule := planeShift_rule (N := N) 2 (hadm l hl) (h.isAdmissible_before hm hl hcr)
    have hev : ¬ Odd (N 2) := by rw [hN, Int.not_odd_iff_even]; exact even_two_mul k
    simp only [lowerPoint, upperPoint, if_neg hev, Fin.reduceEq, if_false, if_true] at hrule
    rw [h.third_one.1, h.colourShift_eq φ hl hcr 0, a1]
    refine Eq.trans ?_ hrule
    rw [← h.shiftOfTurns_decide hl hcr (fun l' hl' => h.isAdmissible_before hm hl' hcr),
      ← h.shiftOfTurns_decide hl hcr hadm]
    simp only [before, Fin.reduceEq, if_true, if_false, N, l] at hN ⊢
    simp only [hN, show (2 * k - 1) / 2 = k - 1 by omega, show 2 * k / 2 = k by omega]
  · rw [deckerMinus, h.third_two.2, if_neg (show ¬ r 2 < -1 by linarith [h.mem_two.1]),
      add_zero] at he
    have hm : φ - chordAngle (r 1) = ((2 * k : ℤ) : ℝ) * π := by push_cast; linarith
    have hN : N 1 = 2 * k := by
      simp only [N, halfTurns, hm, mul_div_cancel_right₀ _ pi_ne_zero, Int.floor_intCast]
    have hrule := planeShift_rule (N := N) 1 (hadm l hl) (h.isAdmissible_before hm hl hcr)
    have hev : ¬ Odd (N 1) := by rw [hN, Int.not_odd_iff_even]; exact even_two_mul k
    simp only [lowerPoint, upperPoint, if_neg hev, Fin.reduceEq, if_false] at hrule
    rw [h.third_two.1, h.colourShift_eq φ hl hcr 0, a2,
      decide_eq_false (show ¬ r 2 < 0 by linarith [h.mem_two.1])]
    refine Eq.trans ?_ hrule
    simp only [planeShift, N, l, before, Matrix.cons_val, Fin.reduceEq, if_true, if_false] at hN ⊢
    simp only [hN, show (2 * k - 1) / 2 = k - 1 by omega, show 2 * k / 2 = k by omega]

theorem eventually_cubic_sq_ne_one {t : ℝ} (h : cubic t ^ 2 = 1) :
    ∀ᶠ s in 𝓝[≠] t, cubic s ^ 2 ≠ 1 := by
  have hd : HasDerivAt cubic (3 * t ^ 2 - 3) t :=
    (((hasDerivAt_pow 3 t).sub ((hasDerivAt_id' t).const_mul 3))).congr_deriv (by push_cast; ring)
  have hne : 3 * t ^ 2 - 3 ≠ 0 := fun e => by
    have ht : t = 1 ∨ t = -1 := sq_eq_one_iff.1 (by linarith)
    rcases ht with rfl | rfl <;> norm_num [cubic] at h
  filter_upwards [hd.eventually_ne hne (c := cubic t),
    mem_nhdsWithin_of_mem_nhds
      ((continuous_cubic.tendsto t).eventually (isOpen_ne.mem_nhds
        (show cubic t ≠ -cubic t by
          intro e
          have : cubic t = 0 := by linarith
          rw [this] at h
          norm_num at h)))] with s hs hs' hsq
  rw [← h, sq_eq_sq_iff_eq_or_eq_neg] at hsq
  exact hsq.elim hs hs'

/-- The point above a point with one point above it is below none. -/
theorem notMem_lowerSet_of_isBelow {φ t w : ℝ} (h : IsBelow φ t w) (hw : w ≠ 1 ∧ w ≠ -1)
    (hu : ∀ z, z ≠ w → ¬ IsBelow φ t z) : (φ, w) ∉ lowerSet := by
  rw [mem_lowerSet_iff]
  rintro (⟨z, hz⟩ | ⟨e, -⟩ | ⟨e, -⟩)
  · refine hu z (fun e => ?_) ⟨h.1.trans hz.1, h.2.1.trans hz.2.1, h.2.2.trans hz.2.2⟩
    exact lt_irrefl _ (e ▸ hz.2.2)
  · exact hw.1 e
  · exact hw.2 e

theorem ne_one_of_cubic {t w : ℝ} (h : cubic t ^ 2 = 1) (hw : cubic w = cubic t) :
    w ≠ 1 ∧ w ≠ -1 := by
  constructor <;> rintro rfl <;> rw [← hw] at h <;> norm_num [cubic] at h

/-- The rule on a curve of the first family. -/
theorem rule_plus {φ t : ℝ} {k : ℤ} (ht : t ∈ Ioo (-2 : ℝ) 2) (h1 : t ≠ 1)
    (he : φ - deckerPlus t = 2 * π * k)
    (hm : t ≠ -1 → ∀ j : ℤ, φ - deckerMinus t ≠ 2 * π * j) :
    shiftOfTurns (decide (t < 0)) (k - 1) (turnsMinus (φ, t)) +
      shiftOfTurns (decide (t < 0)) k (turnsMinus (φ, t)) +
        colourShift (φ, thirdRight t) = 0 := by
  by_cases hc : cubic t ^ 2 = 1
  swap
  · exact rule_plus_of_ne ht h1 hc he
  have ht' := Ioo_subset_Icc_self ht
  have hm1 : t ≠ -1 := fun e => by subst e; norm_num [cubic] at hc
  have hbelow : IsBelow φ t (thirdRight t) := by
    obtain ⟨hs, hp⟩ := (mem_plus_iff ht' h1).2 ⟨k, he⟩
    refine isBelow_iff.2 ⟨ht', Or.inl ⟨rfl, hs, lt_of_le_of_ne hp fun e => ?_⟩⟩
    rcases mul_eq_zero.1 e.symm with e | e
    · rcases lt_or_gt_of_ne h1 with h | h
      · linarith [lt_thirdRight ⟨ht.1.le, h⟩]
      · linarith [thirdRight_lt ⟨h, ht.2.le⟩]
    · have := sin_sq_add_cos_sq (φ - chordAngle (thirdLeft t))
      rw [hs, e] at this
      norm_num at this
  have hw : (φ, thirdRight t) ∉ lowerSet := by
    refine notMem_lowerSet_of_isBelow hbelow
      (ne_one_of_cubic hc (cubic_thirdRight ht')) fun z hz hb => ?_
    obtain ⟨-, ⟨rfl, -⟩ | ⟨-, hs, hp⟩⟩ := isBelow_iff.1 hb
    · exact hz rfl
    · obtain ⟨j, hj⟩ := (mem_minus_iff ht' hm1).1 ⟨hs, hp.le⟩
      exact hm hm1 j hj
  set γ : ℝ → ℝ := fun s => deckerPlus s + 2 * π * k with hγ
  have hγt : γ t = φ := by simp only [γ]; linarith
  have hγc : ContinuousAt γ t := (continuousAt_deckerPlus h1).add continuousAt_const
  have hpair : Tendsto (fun s => (γ s, s)) (𝓝 t) (𝓝 (φ, t)) :=
    hγt ▸ hγc.prodMk continuousAt_id
  have hover : Tendsto (fun s => (γ s, thirdRight s)) (𝓝 t) (𝓝 (φ, thirdRight t)) :=
    hγt ▸ hγc.prodMk continuous_thirdRight.continuousAt
  have hside : ∀ᶠ s in 𝓝 t, ∀ n : ℤ, (n = k - 1 ∨ n = k) →
      shiftOfTurns (decide (s < 0)) n (turnsMinus (φ, t)) =
        shiftOfTurns (decide (t < 0)) n (turnsMinus (φ, t)) := by
    have : ∀ n, t = 0 → n - turnsMinus (φ, t) = -3 ∨ n - turnsMinus (φ, t) = -2 := fun n h0 => by
      subst h0; norm_num [cubic] at hc
    exact ((shiftOfTurns_sign (this (k - 1))).and (shiftOfTurns_sign (this k))).mono
      fun s hs n hn => by rcases hn with rfl | rfl; exacts [hs.1, hs.2]
  obtain ⟨s, hcs, hm', hov, hsg, hs1, hsI⟩ :=
    ((eventually_cubic_sq_ne_one hc).and (eventually_nhdsWithin_of_eventually_nhds
      ((hpair.eventually (eventually_turnsMinus_eq (q := (φ, t)) hm1 (hm hm1))).and
        ((hover.eventually (eventually_colourShift_eq hw)).and
          (hside.and ((eventually_ne_nhds h1).and
            (show ∀ᶠ s in 𝓝 t, s ∈ Ioo (-2 : ℝ) 2 from Ioo_mem_nhds ht.1 ht.2))))))).exists
  have := rule_plus_of_ne (φ := γ s) (k := k) hsI hs1 hcs (by simp [γ])
  rwa [hm', hov, hsg _ (Or.inl rfl), hsg _ (Or.inr rfl)] at this

/-- The rule on a curve of the second family. -/
theorem rule_minus {φ t : ℝ} {k : ℤ} (ht : t ∈ Ioo (-2 : ℝ) 2) (h1 : t ≠ -1)
    (he : φ - deckerMinus t = 2 * π * k)
    (hp : t ≠ 1 → ∀ j : ℤ, φ - deckerPlus t ≠ 2 * π * j) :
    shiftOfTurns (decide (t < 0)) (turnsPlus (φ, t)) (k - 1) +
      shiftOfTurns (decide (t < 0)) (turnsPlus (φ, t)) k +
        colourShift (φ, thirdLeft t) = 0 := by
  by_cases hc : cubic t ^ 2 = 1
  swap
  · exact rule_minus_of_ne ht h1 hc he
  have ht' := Ioo_subset_Icc_self ht
  have hp1 : t ≠ 1 := fun e => by subst e; norm_num [cubic] at hc
  have hbelow : IsBelow φ t (thirdLeft t) := by
    obtain ⟨hs, hq⟩ := (mem_minus_iff ht' h1).2 ⟨k, he⟩
    refine isBelow_iff.2 ⟨ht', Or.inr ⟨rfl, hs, lt_of_le_of_ne hq fun e => ?_⟩⟩
    rcases mul_eq_zero.1 e.symm with e | e
    · rcases lt_or_gt_of_ne h1 with h | h
      · linarith [lt_thirdLeft ⟨ht.1.le, h⟩]
      · linarith [thirdLeft_lt ⟨h, ht.2.le⟩]
    · have := sin_sq_add_cos_sq (φ - chordAngle (thirdRight t))
      rw [hs, e] at this
      norm_num at this
  have hw : (φ, thirdLeft t) ∉ lowerSet := by
    refine notMem_lowerSet_of_isBelow hbelow
      (ne_one_of_cubic hc (cubic_thirdLeft ht')) fun z hz hb => ?_
    obtain ⟨-, ⟨-, hs, hq⟩ | ⟨rfl, -⟩⟩ := isBelow_iff.1 hb
    · obtain ⟨j, hj⟩ := (mem_plus_iff ht' hp1).1 ⟨hs, hq.le⟩
      exact hp hp1 j hj
    · exact hz rfl
  set γ : ℝ → ℝ := fun s => deckerMinus s + 2 * π * k with hγ
  have hγt : γ t = φ := by simp only [γ]; linarith
  have hγc : ContinuousAt γ t := (continuousAt_deckerMinus h1).add continuousAt_const
  have hpair : Tendsto (fun s => (γ s, s)) (𝓝 t) (𝓝 (φ, t)) :=
    hγt ▸ hγc.prodMk continuousAt_id
  have hover : Tendsto (fun s => (γ s, thirdLeft s)) (𝓝 t) (𝓝 (φ, thirdLeft t)) :=
    hγt ▸ hγc.prodMk continuous_thirdLeft.continuousAt
  have hside : ∀ᶠ s in 𝓝 t, ∀ n : ℤ, (n = k - 1 ∨ n = k) →
      shiftOfTurns (decide (s < 0)) (turnsPlus (φ, t)) n =
        shiftOfTurns (decide (t < 0)) (turnsPlus (φ, t)) n := by
    have : ∀ n, t = 0 → turnsPlus (φ, t) - n = -3 ∨ turnsPlus (φ, t) - n = -2 := fun n h0 => by
      subst h0; norm_num [cubic] at hc
    exact ((shiftOfTurns_sign (this (k - 1))).and (shiftOfTurns_sign (this k))).mono
      fun s hs n hn => by rcases hn with rfl | rfl; exacts [hs.1, hs.2]
  obtain ⟨s, hcs, hm', hov, hsg, hs1, hsI⟩ :=
    ((eventually_cubic_sq_ne_one hc).and (eventually_nhdsWithin_of_eventually_nhds
      ((hpair.eventually (eventually_turnsPlus_eq (q := (φ, t)) hp1 (hp hp1))).and
        ((hover.eventually (eventually_colourShift_eq hw)).and
          (hside.and ((eventually_ne_nhds h1).and
            (show ∀ᶠ s in 𝓝 t, s ∈ Ioo (-2 : ℝ) 2 from Ioo_mem_nhds ht.1 ht.2))))))).exists
  have := rule_minus_of_ne (φ := γ s) (k := k) hsI hs1 hcs (by simp [γ])
  rwa [hm', hov, hsg _ (Or.inl rfl), hsg _ (Or.inr rfl)] at this

end SurfaceKnot.TwistSpun
