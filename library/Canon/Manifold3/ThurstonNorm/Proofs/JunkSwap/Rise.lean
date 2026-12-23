/-
The planar profiles of the junk swap.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.Topology.Grid.Step
import Canon.Manifold3.ThurstonNorm.Proofs.CrossingEuler
import Canon.Other.Proofs.Lemmas.Analysis.Turn
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# The planar profiles of the swap at a crossing

Over the square of the two turns at a crossing the double sum is the two levels `1/2` and `3/2`
of the sum of the two rises, the lower and the upper arc.  The swap keeps, on the square, one of
four exponents, by which of the two arcs are swapped: its level is an axis or an arc of a
smoothed crossing.  Each of these is an interval which off the square of the windows is two
intervals.

## Main definitions

* `Manifold3.JunkSwap.swapExponent`, `Manifold3.JunkSwap.swapCurve`
* `Manifold3.JunkSwap.IsArc`

## Main results

* `Manifold3.JunkSwap.exp_swapExponent_eq_one_iff`
* `Manifold3.JunkSwap.isArc_swapCurve`, `Manifold3.JunkSwap.isArc_sumCurve`
* `Manifold3.JunkSwap.exists_hasFDerivAt_swapExponent`
* `Manifold3.JunkSwap.swapCurve_slice`
-/

noncomputable section

open Set Real Metric Topology
open scoped ContDiff

namespace Manifold3.JunkSwap

open Canon

variable {w : ℝ}

/-- The rise is symmetric about the middle: at `-t` it is one minus its value at `t`. -/
theorem riseWindow_neg (t : ℝ) : riseWindow w (-t) = 1 - riseWindow w t := by
  rw [riseWindow, riseWindow, ← Real.smoothTransition_one_sub]
  congr 1
  ring

/-- For positive width the rise takes the value `1 / 2` only at `0`. -/
theorem riseWindow_eq_half_iff (hw : 0 < w) {t : ℝ} : riseWindow w t = 1 / 2 ↔ t = 0 :=
  ⟨eq_zero_of_riseWindow_eq_half hw, fun h => h ▸ riseWindow_zero⟩

/-- The step next to zero is the rise less a half. -/
theorem step_eq_riseWindow (hw : 0 < w) {t : ℝ} (ht : |t| < 1 / 2) :
    Topology.Grid.step w t = riseWindow w t - 1 / 2 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 ht
  have h0 : round t = 0 := by
    rw [round_eq, Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  rw [Topology.Grid.step, riseWindow, h0]
  push_cast
  rw [show (t - 0 + w) / (2 * w) = t / (2 * w) + 1 / 2 by field_simp; ring]
  ring

/-- Two exponents give one point of the circle exactly when they differ by an integer. -/
theorem exp_two_pi_eq_exp_iff {x y : ℝ} :
    Circle.exp (2 * π * x) = Circle.exp (2 * π * y) ↔ ∃ n : ℤ, x = y + n := by
  refine ⟨exists_int_of_exp_eq, ?_⟩
  rintro ⟨n, rfl⟩
  exact Circle.exp_eq_exp.2 ⟨n, by ring⟩

/-- An exponent gives the point `1` of the circle exactly when it is an integer. -/
theorem exp_two_pi_eq_one_iff {x : ℝ} : Circle.exp (2 * π * x) = 1 ↔ ∃ n : ℤ, x = n := by
  rw [← Circle.exp_zero, ← mul_zero (2 * π), exp_two_pi_eq_exp_iff]
  simp

/-- An exponent gives the point `-1` of the circle exactly when it is a half-integer. -/
theorem exp_two_pi_eq_exp_pi_iff {x : ℝ} :
    Circle.exp (2 * π * x) = Circle.exp π ↔ ∃ n : ℤ, x = 1 / 2 + n := by
  rw [← exp_two_pi_eq_exp_iff, show 2 * π * (1 / 2) = π by ring]

/-! ### The exponents of the swap -/

/-- The exponent of the swap on the square: `i` says whether the lower arc is swapped, `j` whether
the upper one is. -/
def swapExponent (w : ℝ) : Bool → Bool → ℝ × ℝ → ℝ
  | false, false => fun q => smoothTransition (riseWindow w q.2) - 1 / 2
  | true, false => fun q => -1 / 2 - smoothTransition (riseWindow w q.1 - riseWindow w q.2)
  | false, true => fun q => smoothTransition (riseWindow w q.2 - riseWindow w q.1) - 1 / 2
  | true, true => fun q => -1 / 2 - smoothTransition (riseWindow w q.1)

/-- The level of the swap on the square. -/
def swapCurve (w : ℝ) : Bool → Bool → Set (ℝ × ℝ)
  | false, false => {q | q.2 = 0}
  | true, false => {q | riseWindow w q.1 - riseWindow w q.2 = 1 / 2}
  | false, true => {q | riseWindow w q.2 - riseWindow w q.1 = 1 / 2}
  | true, true => {q | q.1 = 0}

/-- The lower and the upper arc of the double sum on the square. -/
def sumCurve (w : ℝ) (j : Bool) : Set (ℝ × ℝ) :=
  {q | riseWindow w q.1 + riseWindow w q.2 = if j then 3 / 2 else 1 / 2}

/-- For `s` in the unit interval, `-1 / 2 - s` is an integer exactly when `s = 1 / 2`. -/
private theorem exp_neg_half_sub_eq_one_iff {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Circle.exp (2 * π * (-1 / 2 - s)) = 1 ↔ s = 1 / 2 := by
  rw [exp_two_pi_eq_one_iff]
  refine ⟨?_, fun h => ⟨-1, by rw [h]; norm_num⟩⟩
  rintro ⟨n, hn⟩
  have h1 : ((-2 : ℤ) : ℝ) < n := by push_cast; linarith [hs.2]
  have h2 : (n : ℝ) < ((0 : ℤ) : ℝ) := by push_cast; linarith [hs.1]
  have : n = -1 := by have := Int.cast_lt.1 h1; have := Int.cast_lt.1 h2; omega
  rw [this] at hn
  push_cast at hn
  linarith

/-- For `s` in the unit interval, `s - 1 / 2` is an integer exactly when `s = 1 / 2`. -/
private theorem exp_sub_half_eq_one_iff {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Circle.exp (2 * π * (s - 1 / 2)) = 1 ↔ s = 1 / 2 := by
  rw [exp_two_pi_eq_one_iff]
  refine ⟨?_, fun h => ⟨0, by rw [h]; norm_num⟩⟩
  rintro ⟨n, hn⟩
  have h1 : ((-1 : ℤ) : ℝ) < n := by push_cast; linarith [hs.1]
  have h2 : (n : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hs.2]
  have : n = 0 := by have := Int.cast_lt.1 h1; have := Int.cast_lt.1 h2; omega
  rw [this] at hn
  push_cast at hn
  linarith

/-- The level `1` of the swap on the square is the swap curve. -/
theorem exp_swapExponent_eq_one_iff (hw : 0 < w) (i j : Bool) (q : ℝ × ℝ) :
    Circle.exp (2 * π * swapExponent w i j q) = 1 ↔ q ∈ swapCurve w i j := by
  have hmem : ∀ x, smoothTransition x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨smoothTransition.nonneg x, smoothTransition.le_one x⟩
  cases i <;> cases j
  · exact (exp_sub_half_eq_one_iff (hmem _)).trans
      (smoothTransition_eq_half_iff.trans (riseWindow_eq_half_iff hw))
  · exact (exp_sub_half_eq_one_iff (hmem _)).trans smoothTransition_eq_half_iff
  · exact (exp_neg_half_sub_eq_one_iff (hmem _)).trans smoothTransition_eq_half_iff
  · exact (exp_neg_half_sub_eq_one_iff (hmem _)).trans
      (smoothTransition_eq_half_iff.trans (riseWindow_eq_half_iff hw))

/-- Each of the four exponents of the swap is smooth. -/
theorem contDiff_swapExponent (i j : Bool) : ContDiff ℝ ∞ (swapExponent w i j) := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => riseWindow w q.1 := contDiff_riseWindow.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => riseWindow w q.2 := contDiff_riseWindow.comp contDiff_snd
  cases i <;> cases j
  · exact (smoothTransition.contDiff.comp h2).sub contDiff_const
  · exact (smoothTransition.contDiff.comp (h2.sub h1)).sub contDiff_const
  · exact contDiff_const.sub (smoothTransition.contDiff.comp (h1.sub h2))
  · exact contDiff_const.sub (smoothTransition.contDiff.comp h1)

/-- Where the first coordinate is off its window one label decides the value of the exponent. -/
theorem exp_swapExponent_of_fst_off (hw : 0 < w) (i j : Bool) {q : ℝ × ℝ} (hq : w ≤ |q.1|) :
    Circle.exp (2 * π * swapExponent w i j q) =
      if (if q.1 < 0 then i else j) then Circle.exp π
      else Circle.exp (2 * π * (smoothTransition (riseWindow w q.2) - 1 / 2)) := by
  obtain ⟨hb0, hb1⟩ := riseWindow_mem_Icc (w := w) q.2
  rcases le_abs.1 hq with h | h
  · have ha := riseWindow_of_ge hw h
    rw [if_neg (show ¬ q.1 < 0 by linarith)]
    cases i <;> cases j <;> simp only [swapExponent, ha, Bool.false_eq_true, if_false, if_true]
    · rw [smoothTransition.zero_of_nonpos (by linarith), exp_two_pi_eq_exp_pi_iff]
      exact ⟨-1, by norm_num⟩
    · rw [exp_two_pi_eq_exp_iff, Real.smoothTransition_one_sub]
      exact ⟨-1, by push_cast; ring⟩
    · rw [smoothTransition.one, exp_two_pi_eq_exp_pi_iff]
      exact ⟨-2, by norm_num⟩
  · have ha := riseWindow_of_le hw (show q.1 ≤ -w by linarith)
    rw [if_pos (show q.1 < 0 by linarith)]
    cases i <;> cases j <;> simp only [swapExponent, ha, Bool.false_eq_true, if_false, if_true]
    · rw [sub_zero]
    · rw [smoothTransition.zero_of_nonpos (by linarith), exp_two_pi_eq_exp_pi_iff]
      exact ⟨-1, by norm_num⟩
    · rw [smoothTransition.zero, exp_two_pi_eq_exp_pi_iff]
      exact ⟨-1, by norm_num⟩

/-- Where the second coordinate is off its window one label decides the value of the exponent. -/
theorem exp_swapExponent_of_snd_off (hw : 0 < w) (i j : Bool) {q : ℝ × ℝ} (hq : w ≤ |q.2|) :
    Circle.exp (2 * π * swapExponent w i j q) =
      if (if q.2 < 0 then i else j) then
        Circle.exp (2 * π * (-1 / 2 - smoothTransition (riseWindow w q.1)))
      else Circle.exp π := by
  obtain ⟨ha0, ha1⟩ := riseWindow_mem_Icc (w := w) q.1
  rcases le_abs.1 hq with h | h
  · have hb := riseWindow_of_ge hw h
    rw [if_neg (show ¬ q.2 < 0 by linarith)]
    cases i <;> cases j <;> simp only [swapExponent, hb, Bool.false_eq_true, if_false, if_true]
    · rw [smoothTransition.one, exp_two_pi_eq_exp_pi_iff]
      exact ⟨0, by norm_num⟩
    · rw [exp_two_pi_eq_exp_iff, Real.smoothTransition_one_sub]
      exact ⟨1, by push_cast; ring⟩
    · rw [smoothTransition.zero_of_nonpos (by linarith), exp_two_pi_eq_exp_pi_iff]
      exact ⟨-1, by norm_num⟩
  · have hb := riseWindow_of_le hw (show q.2 ≤ -w by linarith)
    rw [if_pos (show q.2 < 0 by linarith)]
    cases i <;> cases j <;> simp only [swapExponent, hb, Bool.false_eq_true, if_false, if_true]
    · rw [smoothTransition.zero, exp_two_pi_eq_exp_pi_iff]
      exact ⟨-1, by norm_num⟩
    · rw [smoothTransition.zero_of_nonpos (by linarith), exp_two_pi_eq_exp_pi_iff]
      exact ⟨-1, by norm_num⟩
    · rw [sub_zero]

/-! ### Derivatives -/

/-- Where the rise lies strictly between `0` and `1` its derivative is positive. -/
private theorem deriv_riseWindow_pos (hw : 0 < w) {t : ℝ} (h : riseWindow w t ∈ Ioo (0 : ℝ) 1) :
    0 < deriv (riseWindow w) t := by
  have h1 : 0 < t / (2 * w) + 1 / 2 := by
    by_contra hc
    exact h.1.ne' (smoothTransition.zero_of_nonpos (not_lt.1 hc))
  have h2 : t / (2 * w) + 1 / 2 < 1 := by
    by_contra hc
    exact h.2.ne (smoothTransition.one_of_one_le (not_lt.1 hc))
  rw [deriv_riseWindow]
  exact mul_pos (deriv_smoothTransition_pos h1 h2) (by positivity)

/-- The derivative of the rise is never negative. -/
private theorem deriv_riseWindow_nonneg (hw : 0 < w) (t : ℝ) : 0 ≤ deriv (riseWindow w) t :=
  (monotone_riseWindow hw).deriv_nonneg

/-- On its level the exponent falls in the first and rises in the second direction, strictly in
the second one unless both arcs are swapped or the first coordinate is zero, and strictly in one
of the two. -/
theorem exists_hasFDerivAt_swapExponent (hw : 0 < w) (i j : Bool) {q : ℝ × ℝ}
    (hq : q ∈ swapCurve w i j) :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt (swapExponent w i j) L q ∧ L (1, 0) ≤ 0 ∧ 0 ≤ L (0, 1) ∧
      0 < L (0, 1) - L (1, 0) ∧ ((i && j) = false → q.1 = 0 ∨ 0 < L (0, 1)) ∧
      ((i || j) = false → 0 < L (0, 1)) := by
  have hr : ∀ t, HasDerivAt (riseWindow w) (deriv (riseWindow w) t) t := fun t =>
    (contDiff_riseWindow.differentiable (by simp) t).hasDerivAt
  set a' := deriv (riseWindow w) q.1 with ha'
  set b' := deriv (riseWindow w) q.2 with hb'
  have ha : HasFDerivAt (fun p : ℝ × ℝ => riseWindow w p.1)
      (a' • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    HasDerivAt.comp_hasFDerivAt (f := Prod.fst) q (hr q.1) hasFDerivAt_fst
  have hb : HasFDerivAt (fun p : ℝ × ℝ => riseWindow w p.2)
      (b' • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    HasDerivAt.comp_hasFDerivAt (f := Prod.snd) q (hr q.2) hasFDerivAt_snd
  have hT : ∀ {F : ℝ × ℝ → ℝ} {M : ℝ × ℝ →L[ℝ] ℝ}, HasFDerivAt F M q → F q = 1 / 2 →
      HasFDerivAt (fun p => smoothTransition (F p)) ((2 : ℝ) • M) q := fun {F M} hF hv =>
    (hv.symm ▸ Real.smoothTransition_hasDerivAt_half : HasDerivAt smoothTransition 2 (F q))
      |>.comp_hasFDerivAt q hF
  have ha0 := deriv_riseWindow_nonneg hw q.1
  have hb0 := deriv_riseWindow_nonneg hw q.2
  obtain ⟨hA0, hA1⟩ := riseWindow_mem_Icc (w := w) q.1
  obtain ⟨hB0, hB1⟩ := riseWindow_mem_Icc (w := w) q.2
  have hapos := fun h => deriv_riseWindow_pos (w := w) (t := q.1) hw h
  have hbpos := fun h => deriv_riseWindow_pos (w := w) (t := q.2) hw h
  cases i <;> cases j
  · have hv : riseWindow w q.2 = 1 / 2 := (riseWindow_eq_half_iff hw).2 hq
    have hp : 0 < b' := hbpos (by rw [hv]; constructor <;> norm_num)
    exact ⟨_, (hT hb hv).sub_const _, by simp, by simp [hp.le], by simp [hp], fun _ => Or.inr
      (by simp [hp]), fun _ => by simp [hp]⟩
  · have hv : riseWindow w q.2 - riseWindow w q.1 = 1 / 2 := hq
    have hsum : 0 < a' + b' := by
      by_cases hB : riseWindow w q.2 = 1
      · linarith [hapos ⟨by linarith, by linarith⟩]
      · linarith [hbpos ⟨by linarith, lt_of_le_of_ne hB1 hB⟩]
    refine ⟨_, (hT (hb.sub ha) hv).sub_const _, by simpa [a'] using ha0, by simpa [b'] using hb0,
      by simp; linarith, fun _ => ?_, fun h => by simp at h⟩
    by_cases hB : riseWindow w q.2 = 1
    · exact Or.inl ((riseWindow_eq_half_iff hw).1 (by linarith))
    · exact Or.inr (by simpa using hbpos ⟨by linarith, lt_of_le_of_ne hB1 hB⟩)
  · have hv : riseWindow w q.1 - riseWindow w q.2 = 1 / 2 := hq
    have hsum : 0 < a' + b' := by
      by_cases hB : riseWindow w q.2 = 0
      · linarith [hapos ⟨by linarith, by linarith⟩]
      · linarith [hbpos ⟨lt_of_le_of_ne hB0 (Ne.symm hB), by linarith⟩]
    refine ⟨_, (hT (ha.sub hb) hv).const_sub _, by simpa [a'] using ha0, by simpa [b'] using hb0,
      by simp; linarith, fun _ => ?_, fun h => by simp at h⟩
    by_cases hB : riseWindow w q.2 = 0
    · exact Or.inl ((riseWindow_eq_half_iff hw).1 (by linarith))
    · exact Or.inr (by simpa using hbpos ⟨lt_of_le_of_ne hB0 (Ne.symm hB), by linarith⟩)
  · have hv : riseWindow w q.1 = 1 / 2 := (riseWindow_eq_half_iff hw).2 hq
    have hp : 0 < a' := hapos (by rw [hv]; constructor <;> norm_num)
    exact ⟨_, (hT ha hv).const_sub _, by simp [hp.le], by simp, by simp [hp],
      fun h => by simp at h, fun h => by simp at h⟩

/-- On a vertical line just off the middle the level has at most one point: none if both arcs are
swapped, and none if the one arc swapped lies on the other side of the middle. -/
theorem swapCurve_slice (hw : 0 < w) (i j : Bool) {s : ℝ} (hs : s ≠ 0) (hsw : |s| < w) :
    (∃ t, {t | (s, t) ∈ swapCurve w i j} = {t} ∧ |t| < w ∧ (if s < 0 then i else j) = false) ∨
      ({t | (s, t) ∈ swapCurve w i j} = ∅ ∧ (if s < 0 then i else j) = true) := by
  have hm := monotone_riseWindow hw
  have hA : riseWindow w s ∈ Ioo (0 : ℝ) 1 := by
    obtain ⟨h1, h2⟩ := abs_lt.1 hsw
    refine ⟨smoothTransition.pos_of_pos ?_, smoothTransition.lt_one_of_lt_one ?_⟩
    · have : -(1 / 2) < s / (2 * w) := by rw [lt_div_iff₀ (by positivity)]; linarith
      linarith
    · have : s / (2 * w) < 1 / 2 := by rw [div_lt_iff₀ (by positivity)]; linarith
      linarith
  have hhalf : riseWindow w s ≠ 1 / 2 := fun h => hs (eq_zero_of_riseWindow_eq_half hw h)
  have hside : if s < 0 then riseWindow w s < 1 / 2 else 1 / 2 < riseWindow w s := by
    split_ifs with h
    · exact lt_of_le_of_ne ((hm h.le).trans_eq riseWindow_zero) hhalf
    · exact lt_of_le_of_ne (riseWindow_zero.symm.trans_le (hm (not_lt.1 h))) hhalf.symm
  -- a value strictly between zero and one is taken once
  have hone : ∀ y ∈ Ioo (0 : ℝ) 1, ∃ t, {t | riseWindow w t = y} = {t} ∧ |t| < w := fun y hy => by
    obtain ⟨t, ht, hty⟩ := intermediate_value_Icc (show -w ≤ w by linarith)
      contDiff_riseWindow.continuous.continuousOn
      (show y ∈ Icc (riseWindow w (-w)) (riseWindow w w) by
        rw [riseWindow_of_le hw le_rfl, riseWindow_of_ge hw le_rfl]; exact Ioo_subset_Icc_self hy)
    refine ⟨t, eq_singleton_iff_unique_mem.2 ⟨hty, fun u hu => ?_⟩, ?_⟩
    · exact eq_of_riseWindow_eq hw (hu.trans hty.symm) (hu.symm ▸ hy)
    · refine lt_of_le_of_ne (abs_le.2 ⟨ht.1, ht.2⟩) fun h => ?_
      rcases abs_eq hw.le |>.1 h with rfl | rfl
      · rw [riseWindow_of_ge hw le_rfl] at hty; exact hy.2.ne hty.symm
      · rw [riseWindow_of_le hw le_rfl] at hty; exact hy.1.ne hty
  cases i <;> cases j
  · refine Or.inl ⟨0, ?_, by simpa using hw, by simp⟩
    ext t
    simp [swapCurve]
  · split_ifs at hside with h
    · obtain ⟨t, ht, htw⟩ := hone (riseWindow w s + 1 / 2) ⟨by linarith [hA.1], by linarith⟩
      refine Or.inl ⟨t, ?_, htw, by simp [h]⟩
      rw [← ht]
      ext u
      exact sub_eq_iff_eq_add'
    · refine Or.inr ⟨eq_empty_of_forall_notMem fun t ht => ?_, by simp [h]⟩
      have : riseWindow w t - riseWindow w s = 1 / 2 := ht
      linarith [(riseWindow_mem_Icc (w := w) t).2]
  · split_ifs at hside with h
    · refine Or.inr ⟨eq_empty_of_forall_notMem fun t ht => ?_, by simp [h]⟩
      have : riseWindow w s - riseWindow w t = 1 / 2 := ht
      linarith [(riseWindow_mem_Icc (w := w) t).1]
    · obtain ⟨t, ht, htw⟩ := hone (riseWindow w s - 1 / 2) ⟨by linarith, by linarith [hA.2]⟩
      refine Or.inl ⟨t, ?_, htw, by simp [h]⟩
      rw [← ht]
      ext u
      show riseWindow w s - riseWindow w u = 1 / 2 ↔ riseWindow w u = riseWindow w s - 1 / 2
      constructor <;> intro e <;> linarith
  · refine Or.inr ⟨eq_empty_of_forall_notMem fun t ht => hs ht, by simp⟩

/-! ### Arcs across the square -/

/-- A set that in the square of radius `r` is an interval, and off the square of radius `w` two. -/
structure IsArc (w r : ℝ) (Q : Set (ℝ × ℝ)) : Prop where
  isPreconnected : IsPreconnected (Q ∩ ball 0 r)
  hasEulerChar : ∀ {K : Type} [TopologicalSpace K] {c : ℤ}, HasEulerChar K c →
    HasEulerChar (K × ↥(Q ∩ ball (0 : ℝ × ℝ) r)) c ∧
      HasEulerChar (K × ↥(Q ∩ {q | w < ‖q‖} ∩ ball (0 : ℝ × ℝ) r)) (2 * c)

/-- An arc moved by a homeomorphism that keeps the norm is one. -/
theorem IsArc.preimage {w r : ℝ} {Q : Set (ℝ × ℝ)} (h : IsArc w r Q) (φ : ℝ × ℝ ≃ₜ ℝ × ℝ)
    (hφ : ∀ q, ‖φ q‖ = ‖q‖) : IsArc w r (φ ⁻¹' Q) := by
  refine ⟨?_, fun hK => ⟨?_, ?_⟩⟩
  · rw [show φ ⁻¹' Q ∩ ball 0 r = φ ⁻¹' (Q ∩ ball 0 r) by ext q; simp [hφ]]
    exact φ.isPreconnected_preimage.2 h.isPreconnected
  · exact (h.hasEulerChar hK).1.of_homeomorph
      ((Homeomorph.refl _).prodCongr (φ.subtype fun q => by simp [hφ]).symm)
  · exact (h.hasEulerChar hK).2.of_homeomorph
      ((Homeomorph.refl _).prodCongr (φ.subtype fun q => by simp [hφ]).symm)

/-- The norm of a point of the plane is the larger absolute coordinate. -/
private theorem norm_eq_max (q : ℝ × ℝ) : ‖q‖ = max |q.1| |q.2| := rfl

/-- The horizontal axis is an arc in the square. -/
theorem isArc_axis {w r : ℝ} (hw : 0 < w) (hr : w < r) : IsArc w r {q | q.2 = 0} := by
  have hset : {q : ℝ × ℝ | q.2 = 0} ∩ ball 0 r = Ioo (-r) r ×ˢ ({0} : Set ℝ) := ext fun q => by
    simp only [mem_inter_iff, mem_ofPred_eq, mem_ball_zero_iff, norm_eq_max, max_lt_iff, mem_prod,
      mem_Ioo, mem_singleton_iff, abs_lt]
    constructor
    · rintro ⟨h, h', -⟩; exact ⟨h', h⟩
    · rintro ⟨h', h⟩; exact ⟨h, h', by rw [h]; constructor <;> linarith⟩
  have hconv : Convex ℝ (Ioo (-r) r ×ˢ ({0} : Set ℝ)) :=
    (convex_Ioo _ _).prod (convex_singleton _)
  refine ⟨hset ▸ hconv.isPreconnected, fun hK => ⟨?_, ?_⟩⟩
  · have : ContractibleSpace ↥({q : ℝ × ℝ | q.2 = 0} ∩ ball 0 r) := by
      rw [hset]
      exact hconv.contractibleSpace ((nonempty_Ioo.2 (by linarith)).prod (singleton_nonempty _))
    exact hK.prod_contractible
  · have h1 : ContractibleSpace ↥(Ioo w r ×ˢ ({0} : Set ℝ)) :=
      ((convex_Ioo _ _).prod (convex_singleton _)).contractibleSpace
        ((nonempty_Ioo.2 hr).prod (singleton_nonempty _))
    have h2 : ContractibleSpace ↥(Ioo (-r) (-w) ×ˢ ({0} : Set ℝ)) :=
      ((convex_Ioo _ _).prod (convex_singleton _)).contractibleSpace
        ((nonempty_Ioo.2 (by linarith)).prod (singleton_nonempty _))
    refine hK.prod_two (D₁ := Ioo w r ×ˢ {0}) (D₂ := Ioo (-r) (-w) ×ˢ {0})
      (ext fun q => ?_) (isOpen_Ioi.preimage continuous_fst : IsOpen {q : ℝ × ℝ | 0 < q.1})
      (isOpen_Iio.preimage continuous_fst : IsOpen {q : ℝ × ℝ | q.1 < 0})
      (fun q hq => hw.trans hq.1.1) (fun q hq => show q.1 < 0 by linarith [hq.1.2])
      (disjoint_left.2 fun q (h : 0 < q.1) (h' : q.1 < 0) => lt_asymm h h')
    simp only [mem_inter_iff, mem_ofPred_eq, mem_ball_zero_iff, norm_eq_max, mem_union, mem_prod,
      mem_Ioo, mem_singleton_iff]
    constructor
    · rintro ⟨⟨h0, h1⟩, h2⟩
      rw [h0, abs_zero, max_eq_left (abs_nonneg _)] at h1 h2
      obtain ⟨h3, h4⟩ := abs_lt.1 h2
      exact (lt_abs.1 h1).imp (fun h => ⟨⟨h, h4⟩, h0⟩) fun h => ⟨⟨h3, by linarith⟩, h0⟩
    · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩) <;> rw [h3, abs_zero, max_eq_left (abs_nonneg _)]
      · exact ⟨⟨rfl, h1.trans_le (le_abs_self _)⟩, abs_lt.2 ⟨by linarith, h2⟩⟩
      · exact ⟨⟨rfl, lt_of_lt_of_le (by linarith) (neg_le_abs _)⟩, abs_lt.2 ⟨h1, by linarith⟩⟩

/-- The curve on which the two rises differ by `1 / 2` is an arc in the square. -/
theorem isArc_stair {w r : ℝ} (hw : 0 < w) (hr : w < r) :
    IsArc w r {q | riseWindow w q.1 - riseWindow w q.2 = 1 / 2} := by
  set Q : Set (ℝ × ℝ) := {q | riseWindow w q.1 - riseWindow w q.2 = 1 / 2} with hQ
  have hset : Q ∩ ball 0 r = stairCross w r := inter_comm _ _
  obtain ⟨e⟩ := nonempty_homeomorph_stairCross hw hr
  have hI : ContractibleSpace (Ioo (-r) r) :=
    (convex_Ioo _ _).contractibleSpace (nonempty_Ioo.2 (by linarith))
  refine ⟨?_, fun hK => ⟨?_, ?_⟩⟩
  · rw [hset]
    have : PreconnectedSpace (Ioo (-r) r) :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo
    have h := isPreconnected_range (f := fun t => (e.symm t : ℝ × ℝ))
      (continuous_subtype_val.comp e.symm.continuous)
    rwa [show (fun t => (e.symm t : ℝ × ℝ)) = Subtype.val ∘ e.symm from rfl, range_comp,
      e.symm.range_coe, image_univ, Subtype.range_coe] at h
  · have : ContractibleSpace ↥(Q ∩ ball 0 r) := by
      rw [hset]
      exact e.contractibleSpace
    exact hK.prod_contractible
  · have h1 : ContractibleSpace ↥(Ioo w r ×ˢ ({0} : Set ℝ)) :=
      ((convex_Ioo _ _).prod (convex_singleton _)).contractibleSpace
        ((nonempty_Ioo.2 hr).prod (singleton_nonempty _))
    have h2 : ContractibleSpace ↥(({0} : Set ℝ) ×ˢ Ioo (-r) (-w)) :=
      ((convex_singleton _).prod (convex_Ioo _ _)).contractibleSpace
        ((singleton_nonempty _).prod (nonempty_Ioo.2 (by linarith)))
    refine hK.prod_two (D₁ := Ioo w r ×ˢ {0}) (D₂ := {0} ×ˢ Ioo (-r) (-w))
      (ext fun q => ?_)
      (isOpen_Ioi.preimage (continuous_fst.add continuous_snd) :
        IsOpen {q : ℝ × ℝ | 0 < q.1 + q.2})
      (isOpen_Iio.preimage (continuous_fst.add continuous_snd) :
        IsOpen {q : ℝ × ℝ | q.1 + q.2 < 0})
      (fun q hq => show 0 < q.1 + q.2 by
        rw [show q.2 = 0 from hq.2]; linarith [hq.1.1])
      (fun q hq => show q.1 + q.2 < 0 by
        rw [show q.1 = 0 from hq.1]; linarith [hq.2.2])
      (disjoint_left.2 fun q (h : 0 < q.1 + q.2) (h' : q.1 + q.2 < 0) => lt_asymm h h')
    simp only [hQ, mem_inter_iff, mem_ofPred_eq, mem_ball_zero_iff, norm_eq_max, mem_union,
      mem_prod, mem_Ioo, mem_singleton_iff]
    constructor
    · rintro ⟨⟨h, h1⟩, h2⟩
      obtain ⟨ha, hb, hA, hB⟩ := nonneg_of_riseWindow_sub_eq hw h
      rw [abs_of_nonneg ha, abs_of_nonpos hb] at h1 h2
      obtain ⟨h3, h4⟩ := max_lt_iff.1 h2
      exact (lt_max_iff.1 h1).imp (fun h5 => ⟨⟨h5, h3⟩, hA h5.le⟩)
        fun h5 => ⟨hB (by linarith), by linarith, by linarith⟩
    · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨h3, h1, h2⟩)
      · rw [h3, riseWindow_zero, riseWindow_of_ge hw h1.le, abs_zero,
          max_eq_left (abs_nonneg _), abs_of_pos (hw.trans h1)]
        exact ⟨⟨by norm_num, h1⟩, h2⟩
      · rw [h3, riseWindow_zero, riseWindow_of_le hw h2.le, abs_zero,
          max_eq_right (abs_nonneg _), abs_of_neg (show q.2 < 0 by linarith)]
        exact ⟨⟨by norm_num, by linarith⟩, by linarith⟩

/-- Each of the four levels of the swap is an arc in the square. -/
theorem isArc_swapCurve {w r : ℝ} (hw : 0 < w) (hr : w < r) (i j : Bool) :
    IsArc w r (swapCurve w i j) := by
  have hswap : ∀ q : ℝ × ℝ, ‖Homeomorph.prodComm ℝ ℝ q‖ = ‖q‖ := fun q => max_comm _ _
  cases i <;> cases j
  · exact isArc_axis hw hr
  · exact (isArc_stair hw hr).preimage _ hswap
  · exact isArc_stair hw hr
  · exact (isArc_axis hw hr).preimage _ hswap

/-- The lower and the upper arc of the double sum are arcs in the square. -/
theorem isArc_sumCurve {w r : ℝ} (hw : 0 < w) (hr : w < r) (j : Bool) :
    IsArc w r (sumCurve w j) := by
  cases j
  · convert (isArc_stair hw hr).preimage
      ((Homeomorph.prodComm ℝ ℝ).trans ((Homeomorph.neg ℝ).prodCongr (Homeomorph.refl ℝ)))
      (fun q => by simp [norm_eq_max, max_comm]) using 1
    ext q
    simp only [sumCurve, Bool.false_eq_true, if_false, mem_ofPred_eq, mem_preimage]
    show _ ↔ riseWindow w (-q.2) - riseWindow w q.1 = 1 / 2
    rw [riseWindow_neg]
    constructor <;> intro e <;> linarith
  · convert (isArc_stair hw hr).preimage
      ((Homeomorph.refl ℝ).prodCongr (Homeomorph.neg ℝ)) (fun q => by simp [norm_eq_max]) using 1
    ext q
    simp only [sumCurve, if_true, mem_ofPred_eq, mem_preimage]
    show _ ↔ riseWindow w q.1 - riseWindow w (-q.2) = 1 / 2
    rw [riseWindow_neg]
    constructor <;> intro e <;> linarith

end Manifold3.JunkSwap

end
