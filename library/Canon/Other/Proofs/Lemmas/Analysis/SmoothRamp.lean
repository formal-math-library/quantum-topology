import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith

/-!
# The smoothed ramp

The function `x`, smoothed to vanish on `x ≤ 0` and unchanged on `1 ≤ x`.

## Main definitions

* `Canon.smoothRamp`

## Main results

* `Canon.monotone_smoothRamp`, `Canon.deriv_smoothRamp_pos`
* `Canon.exists_bound_deriv_smoothRamp`
-/

noncomputable section

open Set Filter Real
open scoped Topology ContDiff

namespace Canon

/-- The function `x` smoothed to vanish for `x ≤ 0`. -/
def smoothRamp (x : ℝ) : ℝ := x * smoothTransition x

/-- The smoothed ramp vanishes on the left. -/
theorem smoothRamp_of_nonpos {x : ℝ} (h : x ≤ 0) : smoothRamp x = 0 := by
  simp [smoothRamp, smoothTransition.zero_of_nonpos h]

/-- The smoothed ramp is non-negative and at least `x - 1`. -/
theorem smoothRamp_nonneg (x : ℝ) : 0 ≤ smoothRamp x ∧ x - 1 ≤ smoothRamp x := by
  rcases le_total x 0 with h | h
  · rw [smoothRamp_of_nonpos h]; exact ⟨le_rfl, by linarith⟩
  · rcases le_total 1 x with h1 | h1
    · rw [smoothRamp, smoothTransition.one_of_one_le h1, mul_one]
      exact ⟨h, by linarith⟩
    · have := mul_nonneg h (smoothTransition.nonneg x)
      exact ⟨this, (show x - 1 ≤ 0 by linarith).trans this⟩

/-- The smoothed ramp is smooth. -/
theorem contDiff_smoothRamp : ContDiff ℝ ∞ smoothRamp :=
  contDiff_id.mul smoothTransition.contDiff

/-- The derivative of the smoothed ramp is bounded. -/
theorem exists_bound_deriv_smoothRamp : ∃ C > 0, ∀ x, |deriv smoothRamp x| ≤ C := by
  have hc : Continuous (deriv smoothRamp) :=
    contDiff_smoothRamp.continuous_deriv (WithTop.coe_le_coe.2 le_top)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hc.continuousOn
  refine ⟨max C 1, lt_max_of_lt_right one_pos, fun x => ?_⟩
  rcases lt_or_ge x 0 with h | h
  · have e : smoothRamp =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      (eventually_lt_nhds h).mono fun y hy => smoothRamp_of_nonpos hy.le
    simp [e.deriv_eq]
  rcases le_or_gt x 1 with h1 | h1
  · exact (hC x ⟨h, h1⟩).trans (le_max_left _ _)
  · have e : smoothRamp =ᶠ[𝓝 x] fun y => y :=
      (eventually_gt_nhds h1).mono fun y hy => by
        simp [smoothRamp, smoothTransition.one_of_one_le hy.le]
    simp [e.deriv_eq]

/-- The smoothed ramp is the identity from one on. -/
theorem smoothRamp_of_one_le {x : ℝ} (h : 1 ≤ x) : smoothRamp x = x := by
  rw [smoothRamp, smoothTransition.one_of_one_le h, mul_one]

/-- The smoothed ramp is the positive part times the transition. -/
theorem smoothRamp_eq_max (x : ℝ) : smoothRamp x = max x 0 * smoothTransition x := by
  rcases le_total x 0 with h | h
  · rw [smoothRamp_of_nonpos h, max_eq_right h, zero_mul]
  · rw [smoothRamp, max_eq_left h]

/-- The smoothed ramp is at most the positive part. -/
theorem smoothRamp_le_max (x : ℝ) : smoothRamp x ≤ max x 0 := by
  rw [smoothRamp_eq_max]
  exact mul_le_of_le_one_right (le_max_right _ _) (smoothTransition.le_one _)

/-- The smoothed ramp is monotone. -/
theorem monotone_smoothRamp : Monotone smoothRamp := by
  rw [show smoothRamp = fun x => max x 0 * smoothTransition x from funext smoothRamp_eq_max]
  exact (monotone_id.max monotone_const).mul smoothTransition.monotone
    (fun x => le_max_right _ _) fun x => smoothTransition.nonneg x

/-- The smoothed ramp has positive slope on the right. -/
theorem deriv_smoothRamp_pos {x : ℝ} (h : 0 < x) : 0 < deriv smoothRamp x := by
  have hd : HasDerivAt smoothRamp (1 * smoothTransition x + x * deriv smoothTransition x) x :=
    (hasDerivAt_id' x).mul
      ((smoothTransition.contDiffAt (n := 1)).differentiableAt (by simp)).hasDerivAt
  rw [hd.deriv]
  nlinarith [smoothTransition.pos_of_pos h,
    mul_nonneg h.le (smoothTransition.monotone.deriv_nonneg (x := x))]

end Canon

end
