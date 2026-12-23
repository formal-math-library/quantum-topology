import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The angle `2πt`

The derivative of `t ↦ 2πt`, and the parameters over one point of the unit circle.
-/

open scoped Real

namespace Canon

lemma hasDerivAt_two_pi_mul (t : ℝ) : HasDerivAt (fun u : ℝ => 2 * π * u) (2 * π) t := by
  simpa using (hasDerivAt_id t).const_mul (2 * π)

/-- The map `t ↦ (cos 2πt, sin 2πt)` determines `t` modulo integers. -/
lemma exists_int_of_cos_sin {s t : ℝ} (hc : Real.cos (2 * π * s) = Real.cos (2 * π * t))
    (hs : Real.sin (2 * π * s) = Real.sin (2 * π * t)) : ∃ k : ℤ, t = s + k := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp
    (Real.Angle.cos_sin_inj hc hs :
      ((2 * π * s : ℝ) : Real.Angle) = ((2 * π * t : ℝ) : Real.Angle))
  refine ⟨-k, mul_left_cancel₀ (show (2 * π) ≠ 0 by positivity) ?_⟩
  push_cast
  linear_combination -hk

end Canon
