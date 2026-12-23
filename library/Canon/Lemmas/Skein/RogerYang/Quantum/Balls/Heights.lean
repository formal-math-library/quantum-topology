/-
Changes of height which depend smoothly on two intervals.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Heights of a family of balls

An explicit increasing change of heights carries the intervals of radius `1 / 4` around `± 1`
linearly onto two given intervals, and `[-3, 3]` to a small neighbourhood of their hull; it is
affine in the centres and radii of the intervals, hence smooth along families.

## Main definitions and statements

* `Skein.RogerYang.Quantum.twoHeights`, with `twoHeights_upper`, `twoHeights_lower`,
  `deriv_twoHeights_pos`, `twoHeights_mem`.
-/

open scoped ContDiff
open Set MeasureTheory

noncomputable section

namespace Skein.RogerYang.Quantum

/-- A bump which is `1` on `[-1/4, 1/4]` and vanishes outside the radius `1/4 + ε`. -/
def intervalBump (ε t : ℝ) : ℝ :=
  Real.smoothTransition ((1 / 4 + ε - t) / ε) * Real.smoothTransition ((1 / 4 + ε + t) / ε)

/-- The primitive of the bump. -/
def intervalSlope (ε t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..t, intervalBump ε x

theorem contDiff_intervalBump (ε : ℝ) : ContDiff ℝ ∞ (intervalBump ε) :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem intervalBump_mem (ε t : ℝ) : intervalBump ε t ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩

theorem intervalBump_of_le {ε t : ℝ} (hε : 0 < ε) (ht : |t| ≤ 1 / 4) : intervalBump ε t = 1 := by
  obtain ⟨h0, h1⟩ := abs_le.1 ht
  rw [intervalBump, Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hε]; linarith),
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hε]; linarith), mul_one]

theorem intervalBump_of_ge {ε t : ℝ} (hε : 0 < ε) (ht : 1 / 4 + ε ≤ |t|) :
    intervalBump ε t = 0 := by
  rcases le_abs.1 ht with h | h
  · rw [intervalBump, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le), zero_mul]
  · rw [intervalBump, Real.smoothTransition.zero_of_nonpos (x := (1 / 4 + ε + t) / ε)
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le), mul_zero]

theorem hasDerivAt_intervalSlope (ε t : ℝ) :
    HasDerivAt (intervalSlope ε) (intervalBump ε t) t :=
  ((contDiff_intervalBump ε).continuous.integral_hasStrictDerivAt 0 t).hasDerivAt

theorem contDiff_intervalSlope (ε : ℝ) : ContDiff ℝ ∞ (intervalSlope ε) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t => (hasDerivAt_intervalSlope ε t).differentiableAt, ?_⟩
  rw [show deriv (intervalSlope ε) = intervalBump ε from
    funext fun t => (hasDerivAt_intervalSlope ε t).deriv]
  exact contDiff_intervalBump ε

theorem intervalSlope_of_le {ε t : ℝ} (hε : 0 < ε) (ht : |t| ≤ 1 / 4) :
    intervalSlope ε t = t := by
  rw [intervalSlope, intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun x hx => ?_]
  · simp
  refine intervalBump_of_le hε (abs_le.2 ?_)
  obtain ⟨h0, h1⟩ := abs_le.1 ht
  rcases le_total 0 t with h | h
  · rw [uIcc_of_le h] at hx
    exact ⟨by linarith [hx.1], hx.2.trans h1⟩
  · rw [uIcc_of_ge h] at hx
    exact ⟨h0.trans hx.1, by linarith [hx.2]⟩

theorem monotone_intervalSlope (ε : ℝ) : Monotone (intervalSlope ε) :=
  monotone_of_hasDerivAt_nonneg (hasDerivAt_intervalSlope ε) fun t => (intervalBump_mem ε t).1

theorem intervalSlope_eq_of_ge {ε t : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (ht : 1 / 2 ≤ t) :
    intervalSlope ε t = intervalSlope ε (1 / 2) := by
  rw [intervalSlope, intervalSlope, ← intervalIntegral.integral_add_adjacent_intervals
    ((contDiff_intervalBump ε).continuous.intervalIntegrable 0 (1 / 2))
    ((contDiff_intervalBump ε).continuous.intervalIntegrable (1 / 2) t),
    intervalIntegral.integral_congr (a := 1 / 2) (b := t) (g := fun _ => (0 : ℝ)) fun x hx => ?_]
  · simp
  rw [uIcc_of_le ht] at hx
  exact intervalBump_of_ge hε (le_trans (by linarith [hx.1]) (le_abs_self x))

theorem intervalSlope_eq_of_le {ε t : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (ht : t ≤ -(1 / 2)) :
    intervalSlope ε t = intervalSlope ε (-(1 / 2)) := by
  rw [intervalSlope, intervalSlope, ← intervalIntegral.integral_add_adjacent_intervals
    ((contDiff_intervalBump ε).continuous.intervalIntegrable 0 (-(1 / 2)))
    ((contDiff_intervalBump ε).continuous.intervalIntegrable (-(1 / 2)) t),
    intervalIntegral.integral_congr (a := -(1 / 2)) (b := t) (g := fun _ => (0 : ℝ)) fun x hx => ?_]
  · simp
  rw [uIcc_of_ge ht] at hx
  exact intervalBump_of_ge hε (le_trans (by linarith [hx.2]) (neg_le_abs x))

theorem abs_intervalSlope_le {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    |intervalSlope ε t| ≤ 1 / 4 + ε := by
  set a : ℝ := 1 / 4 + ε
  have key : ∀ {x y : ℝ}, x ≤ y → intervalSlope ε y - intervalSlope ε x ≤ y - x := fun {x y} h => by
    rw [intervalSlope, intervalSlope, intervalIntegral.integral_interval_sub_left
      ((contDiff_intervalBump ε).continuous.intervalIntegrable _ _)
      ((contDiff_intervalBump ε).continuous.intervalIntegrable _ _)]
    refine (intervalIntegral.integral_mono_on h
      ((contDiff_intervalBump ε).continuous.intervalIntegrable _ _)
      intervalIntegrable_const fun z _ => (intervalBump_mem ε z).2).trans ?_
    simp
  have h0 : intervalSlope ε 0 = 0 := intervalIntegral.integral_same
  have ha : intervalSlope ε a ≤ a := by linarith [key (show (0 : ℝ) ≤ a by positivity)]
  have hb : -a ≤ intervalSlope ε (-a) := by
    linarith [key (show -a ≤ (0 : ℝ) by linarith [show 0 ≤ a by positivity])]
  have hc : ∀ y, a ≤ |y| → intervalBump ε y = 0 := fun y => intervalBump_of_ge hε
  have hmono := monotone_intervalSlope ε
  refine abs_le.2 ⟨?_, ?_⟩
  · rcases le_total (-a) t with h | h
    · exact hb.trans (hmono h)
    · refine hb.trans (le_of_eq ?_)
      rw [intervalSlope, intervalSlope, ← intervalIntegral.integral_add_adjacent_intervals
        ((contDiff_intervalBump ε).continuous.intervalIntegrable 0 (-a))
        ((contDiff_intervalBump ε).continuous.intervalIntegrable (-a) t),
        intervalIntegral.integral_congr (a := -a) (b := t) (g := fun _ => (0 : ℝ)) fun x hx => ?_]
      · simp
      rw [uIcc_of_ge h] at hx
      exact hc x (le_trans (by linarith [hx.2]) (neg_le_abs x))
  · rcases le_total t a with h | h
    · exact (hmono h).trans ha
    · refine le_trans (le_of_eq ?_) ha
      rw [intervalSlope, intervalSlope, ← intervalIntegral.integral_add_adjacent_intervals
        ((contDiff_intervalBump ε).continuous.intervalIntegrable 0 a)
        ((contDiff_intervalBump ε).continuous.intervalIntegrable a t),
        intervalIntegral.integral_congr (a := a) (b := t) (g := fun _ => (0 : ℝ)) fun x hx => ?_]
      · simp
      rw [uIcc_of_le h] at hx
      exact hc x (le_trans hx.1 (le_abs_self x))

/-- The change of heights which carries the intervals around `1` and `-1` linearly onto
`m₁ ± w₁` and `m₂ ± w₂`. -/
def twoHeights (ε m₁ w₁ m₂ w₂ z : ℝ) : ℝ :=
  let a := intervalSlope ε (-(1 / 2))
  let b := intervalSlope ε (1 / 2)
  m₂ - 4 * w₁ * a + ε * (1 + a) + 4 * w₂ * intervalSlope ε (z + 1) +
    4 * w₁ * intervalSlope ε (z - 1) + ε * (z - intervalSlope ε (z + 1) - intervalSlope ε (z - 1)) +
    (m₁ - m₂ + 4 * w₁ * a - 4 * w₂ * b - ε * (2 + a - b)) * Real.smoothTransition (2 * z + 1 / 2)

/-- The change of heights is smooth in the intervals and the height. -/
theorem contDiff_twoHeights {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (ε : ℝ)
    {m₁ w₁ m₂ w₂ z : P → ℝ} (h₁ : ContDiff ℝ ∞ m₁) (h₂ : ContDiff ℝ ∞ w₁) (h₃ : ContDiff ℝ ∞ m₂)
    (h₄ : ContDiff ℝ ∞ w₂) (h₅ : ContDiff ℝ ∞ z) :
    ContDiff ℝ ∞ fun p => twoHeights ε (m₁ p) (w₁ p) (m₂ p) (w₂ p) (z p) := by
  have hu := (contDiff_intervalSlope ε).comp (h₅.add (contDiff_const (c := (1 : ℝ))))
  have hl := (contDiff_intervalSlope ε).comp (h₅.sub (contDiff_const (c := (1 : ℝ))))
  have hs : ContDiff ℝ ∞ fun p => Real.smoothTransition (2 * z p + 1 / 2) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul h₅).add contDiff_const)
  simp only [Function.comp_def] at hu hl
  unfold twoHeights
  fun_prop

variable {ε m₁ w₁ m₂ w₂ : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4)
include hε hε'

theorem twoHeights_lower {s : ℝ} (hs : |s| ≤ 1) :
    twoHeights ε m₁ w₁ m₂ w₂ (-1 + s / 4) = m₂ + w₂ * s := by
  obtain ⟨h0, h1⟩ := abs_le.1 hs
  have e1 : intervalSlope ε (-1 + s / 4 + 1) = s / 4 := by
    rw [show -1 + s / 4 + 1 = s / 4 by ring]
    exact intervalSlope_of_le hε (by rw [abs_div, abs_of_pos (four_pos (α := ℝ))]; linarith)
  simp only [twoHeights, e1, intervalSlope_eq_of_le hε hε' (show -1 + s / 4 - 1 ≤ -(1 / 2) by linarith),
    Real.smoothTransition.zero_of_nonpos (show 2 * (-1 + s / 4) + 1 / 2 ≤ 0 by linarith)]
  ring

theorem twoHeights_upper {s : ℝ} (hs : |s| ≤ 1) :
    twoHeights ε m₁ w₁ m₂ w₂ (1 + s / 4) = m₁ + w₁ * s := by
  obtain ⟨h0, h1⟩ := abs_le.1 hs
  have e1 : intervalSlope ε (1 + s / 4 - 1) = s / 4 := by
    rw [show 1 + s / 4 - 1 = s / 4 by ring]
    exact intervalSlope_of_le hε (by rw [abs_div, abs_of_pos (four_pos (α := ℝ))]; linarith)
  simp only [twoHeights, e1, intervalSlope_eq_of_ge hε hε' (show 1 / 2 ≤ 1 + s / 4 + 1 by linarith),
    Real.smoothTransition.one_of_one_le (show 1 ≤ 2 * (1 + s / 4) + 1 / 2 by linarith)]
  ring

variable (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
  (hgap : ε * (4 * (w₁ + w₂) + 2) ≤ (m₁ - w₁) - (m₂ + w₂))
include hw₁ hw₂ hgap

omit hε' in
theorem gap_nonneg :
    0 ≤ m₁ - m₂ + 4 * w₁ * intervalSlope ε (-(1 / 2)) - 4 * w₂ * intervalSlope ε (1 / 2) -
      ε * (2 + intervalSlope ε (-(1 / 2)) - intervalSlope ε (1 / 2)) := by
  obtain ⟨ha, -⟩ := abs_le.1 (abs_intervalSlope_le hε (-(1 / 2)))
  obtain ⟨-, hb⟩ := abs_le.1 (abs_intervalSlope_le hε (1 / 2))
  have hab := monotone_intervalSlope ε (show -(1 / 2 : ℝ) ≤ 1 / 2 by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left hb hw₂.le, mul_le_mul_of_nonneg_left ha hw₁.le,
    mul_nonneg hε.le (sub_nonneg.2 hab)]

theorem deriv_twoHeights_pos (z : ℝ) : 0 < deriv (twoHeights ε m₁ w₁ m₂ w₂) z := by
  have hu := (hasDerivAt_intervalSlope ε (z + 1)).comp z ((hasDerivAt_id z).add_const 1)
  have hl := (hasDerivAt_intervalSlope ε (z - 1)).comp z ((hasDerivAt_id z).sub_const 1)
  simp only [Function.comp_def, id, mul_one] at hu hl
  have hS := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
    (2 * z + 1 / 2)).hasDerivAt.comp z (((hasDerivAt_id z).const_mul 2).add_const (1 / 2))
  have hd : HasDerivAt (twoHeights ε m₁ w₁ m₂ w₂)
      (4 * w₂ * intervalBump ε (z + 1) + 4 * w₁ * intervalBump ε (z - 1) +
        ε * (1 - intervalBump ε (z + 1) - intervalBump ε (z - 1)) +
        (m₁ - m₂ + 4 * w₁ * intervalSlope ε (-(1 / 2)) - 4 * w₂ * intervalSlope ε (1 / 2) -
          ε * (2 + intervalSlope ε (-(1 / 2)) - intervalSlope ε (1 / 2))) *
          (deriv Real.smoothTransition (2 * z + 1 / 2) * 2)) z := by
    simp only [Function.comp_def, id, mul_one] at hS
    exact ((((hu.const_mul (4 * w₂)).const_add _).add (hl.const_mul (4 * w₁))).add
      ((((hasDerivAt_id z).sub hu).sub hl).const_mul ε)).add (hS.const_mul _)
  rw [hd.deriv]
  have hS0 : 0 ≤ deriv Real.smoothTransition (2 * z + 1 / 2) :=
    Real.smoothTransition.monotone.deriv_nonneg
  have hG := mul_nonneg (gap_nonneg hε hw₁ hw₂ hgap) (mul_nonneg hS0 two_pos.le)
  obtain ⟨hu0, hu1⟩ := intervalBump_mem ε (z + 1)
  obtain ⟨hl0, hl1⟩ := intervalBump_mem ε (z - 1)
  rcases le_total z 0 with hz | hz
  · rw [intervalBump_of_ge hε (t := z - 1) (by rw [abs_of_nonpos (by linarith)]; linarith)] at *
    rcases hu0.eq_or_lt with h | h
    · rw [← h] at *; nlinarith
    · nlinarith [mul_pos hw₂ h, mul_nonneg hε.le (sub_nonneg.2 hu1)]
  · rw [intervalBump_of_ge hε (t := z + 1) (by rw [abs_of_nonneg (by linarith)]; linarith)] at *
    rcases hl0.eq_or_lt with h | h
    · rw [← h] at *; nlinarith
    · nlinarith [mul_pos hw₁ h, mul_nonneg hε.le (sub_nonneg.2 hl1)]

/-- The heights of the ball lie near the hull of the two intervals. -/
theorem twoHeights_mem {z : ℝ} (hz : z ∈ Icc (-3 : ℝ) 3) :
    twoHeights ε m₁ w₁ m₂ w₂ z ∈
      Icc (m₂ - w₂ - ε * (4 * w₂ + 2)) (m₁ + w₁ + ε * (4 * w₁ + 2)) := by
  have hmono := (strictMono_of_deriv_pos (deriv_twoHeights_pos hε hε' hw₁ hw₂ hgap)).monotone
  obtain ⟨ha, -⟩ := abs_le.1 (abs_intervalSlope_le hε (-(1 / 2)))
  obtain ⟨-, hb⟩ := abs_le.1 (abs_intervalSlope_le hε (1 / 2))
  have h0 : intervalSlope ε 0 = 0 := intervalIntegral.integral_same
  have ha' : intervalSlope ε (-(1 / 2)) ≤ 0 :=
    h0 ▸ monotone_intervalSlope ε (by norm_num)
  have hb' : 0 ≤ intervalSlope ε (1 / 2) := h0 ▸ monotone_intervalSlope ε (by norm_num)
  constructor
  · refine le_trans ?_ (hmono hz.1)
    simp only [twoHeights,
      intervalSlope_eq_of_le hε hε' (show (-3 : ℝ) + 1 ≤ -(1 / 2) by norm_num),
      intervalSlope_eq_of_le hε hε' (show (-3 : ℝ) - 1 ≤ -(1 / 2) by norm_num),
      Real.smoothTransition.zero_of_nonpos (show 2 * (-3 : ℝ) + 1 / 2 ≤ 0 by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left ha hw₂.le, mul_le_mul_of_nonneg_left ha' hε.le]
  · refine le_trans (hmono hz.2) ?_
    simp only [twoHeights,
      intervalSlope_eq_of_ge hε hε' (show 1 / 2 ≤ (3 : ℝ) + 1 by norm_num),
      intervalSlope_eq_of_ge hε hε' (show 1 / 2 ≤ (3 : ℝ) - 1 by norm_num),
      Real.smoothTransition.one_of_one_le (show 1 ≤ 2 * (3 : ℝ) + 1 / 2 by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left hb hw₁.le, mul_le_mul_of_nonneg_left hb' hε.le]

end Skein.RogerYang.Quantum
