/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Bridge.Defs
import Canon.Lemmas.Skein.GridAnalysis
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The angle of the turn and the turned bands

The basic facts about the angle `Skein.Bridge.angle` by which the bands of the standard crossing
are turned about their cores and about the turned bands `Skein.Bridge.turnedOver`,
`Skein.Bridge.turnedUnder`: the angle is smooth, with values between `0` and `π / 2`, equal to
`π / 2` where `|x| ≤ 8 / 3` and to `0` where `17 / 6 ≤ |x|`; the turned bands are smooth, they
are the flat bands where the angle vanishes and the upright ribbons where it is `π / 2`, and
they have the cores of the flat bands.
-/

open scoped ContDiff

noncomputable section

namespace Skein.Bridge

/-! ### The angle -/

/-- The angle of the turn is smooth. -/
theorem contDiff_angle : ContDiff ℝ ∞ angle := by
  have h : ContDiff ℝ ∞ fun x : ℝ =>
      Real.pi / 2 * Real.smoothTransition ((289 - 36 * (x * x)) / 33) :=
    contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub (contDiff_const.mul (contDiff_id.mul contDiff_id))).div_const 33))
  exact h

/-- The angle of the turn is `π / 2` where `|x| ≤ 8 / 3`. -/
theorem angle_of_abs_le {x : ℝ} (h : |x| ≤ 8 / 3) : angle x = Real.pi / 2 := by
  have h1 : x * x ≤ 8 / 3 * (8 / 3) := by
    have := abs_mul_abs_self x
    nlinarith [abs_nonneg x]
  rw [angle, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

/-- The angle of the turn vanishes where `17 / 6 ≤ |x|`. -/
theorem angle_of_le_abs {x : ℝ} (h : 17 / 6 ≤ |x|) : angle x = 0 := by
  have h1 : 17 / 6 * (17 / 6) ≤ x * x := by
    have := abs_mul_abs_self x
    nlinarith [abs_nonneg x]
  rw [angle, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

/-- The angle of the turn is nonnegative. -/
theorem angle_nonneg (x : ℝ) : 0 ≤ angle x :=
  mul_nonneg (by positivity) (Real.smoothTransition.nonneg _)

/-- The angle of the turn is at most `π / 2`. -/
theorem angle_le (x : ℝ) : angle x ≤ Real.pi / 2 :=
  mul_le_of_le_one_right (by positivity) (Real.smoothTransition.le_one _)

/-- The sine of the angle of the turn is nonnegative. -/
theorem sin_angle_nonneg (x : ℝ) : 0 ≤ Real.sin (angle x) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (angle_nonneg x)
    ((angle_le x).trans (by linarith [Real.pi_pos]))

/-- The cosine of the angle of the turn is nonnegative. -/
theorem cos_angle_nonneg (x : ℝ) : 0 ≤ Real.cos (angle x) :=
  Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [angle_nonneg x, Real.pi_pos]) (angle_le x)

/-! ### The turned bands -/

/-- The upper band of the standard crossing, turned about its core, is smooth. -/
theorem contDiff_turnedOver (e : ℝ) : ContDiff ℝ ∞ (turnedOver e) := by
  have ha : ContDiff ℝ ∞ fun p : ℝ × ℝ => angle p.1 := contDiff_angle.comp contDiff_fst
  rw [contDiff_euclidean]
  intro k
  fin_cases k
  · exact contDiff_fst
  · exact (contDiff_const.mul (contDiff_snd.div_const 4)).mul (Real.contDiff_cos.comp ha)
  · exact (contDiff_hill.comp contDiff_fst).add
      ((contDiff_snd.div_const 4).mul (Real.contDiff_sin.comp ha))

/-- The lower band of the standard crossing, turned about its core, is smooth. -/
theorem contDiff_turnedUnder (e : ℝ) : ContDiff ℝ ∞ (turnedUnder e) := by
  have ha : ContDiff ℝ ∞ fun p : ℝ × ℝ => angle p.1 := contDiff_angle.comp contDiff_fst
  rw [contDiff_euclidean]
  intro k
  fin_cases k
  · exact (contDiff_const.mul (contDiff_snd.div_const 4)).mul (Real.contDiff_cos.comp ha)
  · exact contDiff_fst
  · exact (contDiff_hill.comp contDiff_fst).neg.add
      ((contDiff_snd.div_const 4).mul (Real.contDiff_sin.comp ha))

/-- Near the two ends the turned upper band is the flat band, run through across with the
sign `e`. -/
theorem turnedOver_of_le_abs (e : ℝ) {x : ℝ} (h : 17 / 6 ≤ |x|) (t : ℝ) :
    turnedOver e (x, t) = overStrip (x, e * t) := by
  simp only [turnedOver, overStrip, angle_of_le_abs h, Real.cos_zero, Real.sin_zero, mul_one,
    mul_zero, add_zero, mul_div_assoc]

/-- In the middle the turned upper band is the upright ribbon over the first axis. -/
theorem turnedOver_of_abs_le (e : ℝ) {x : ℝ} (h : |x| ≤ 8 / 3) (t : ℝ) :
    turnedOver e (x, t) = !₂[x, 0, hill x + t / 4] := by
  simp only [turnedOver, angle_of_abs_le h, Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero,
    mul_one]

/-- The turned upper band has the core of the flat band. -/
theorem turnedOver_zero (e x : ℝ) : turnedOver e (x, 0) = overStrip (x, 0) := by
  simp [turnedOver, overStrip]

/-- Near the two ends the turned lower band is the flat band, run through across with the
sign `e`. -/
theorem turnedUnder_of_le_abs (e : ℝ) {y : ℝ} (h : 17 / 6 ≤ |y|) (t : ℝ) :
    turnedUnder e (y, t) = underStrip (y, e * t) := by
  simp only [turnedUnder, underStrip, angle_of_le_abs h, Real.cos_zero, Real.sin_zero, mul_one,
    mul_zero, add_zero, mul_div_assoc]

/-- In the middle the turned lower band is the upright ribbon over the second axis. -/
theorem turnedUnder_of_abs_le (e : ℝ) {y : ℝ} (h : |y| ≤ 8 / 3) (t : ℝ) :
    turnedUnder e (y, t) = !₂[0, y, -hill y + t / 4] := by
  simp only [turnedUnder, angle_of_abs_le h, Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero,
    mul_one]

/-- The turned lower band has the core of the flat band. -/
theorem turnedUnder_zero (e y : ℝ) : turnedUnder e (y, 0) = underStrip (y, 0) := by
  simp [turnedUnder, underStrip]

end Skein.Bridge
