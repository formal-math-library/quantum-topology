/-
The limaçon of the kinked outer loop in polar coordinates about the centre of the disc.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc.CurlLoop
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The kinked outer loop in polar coordinates about the centre

The limaçon `Skein.TwicePuncturedDisc.curlCurve` is written in polar coordinates about the
centre of the disc: the point of parameter `t`, with `φ = 2πt`, has the radius
`3 / 10 √(89 + 80 sin φ)` and the polar angle `φ - arctan (5 cos φ / (8 + 5 sin φ))`.  The radius
is an increasing function of `sin φ`, and the angle advances by `2π` over a period; its
derivative is `2π (114 + 120 sin φ) / (89 + 80 sin φ)`, which is negative at the innermost point
`sin φ = -1` of the small loop and positive at the outermost point `sin φ = 1` of the big loop.

## Main definitions and results

* `Skein.TwicePuncturedDisc.curlRadius`, `Skein.TwicePuncturedDisc.curlAngle`: the polar radius
  and angle.
* `Skein.TwicePuncturedDisc.curlCurve_eq_polar`: the limaçon in these coordinates.
* `Skein.TwicePuncturedDisc.hasDerivAt_curlAngle`: the derivative of the angle.
-/

open Real TopologicalSpace
open scoped ContDiff

noncomputable section

namespace Skein.TwicePuncturedDisc

/-- The distance from the centre of the disc to the point of parameter `t` of the limaçon. -/
def curlRadius (t : ℝ) : ℝ := 3 / 10 * √(89 + 80 * sin (angle t))

/-- The polar angle about the centre of the disc of the point of parameter `t` of the
limaçon. -/
def curlAngle (t : ℝ) : ℝ := angle t - arctan (5 * cos (angle t) / (8 + 5 * sin (angle t)))

/-- The quantity under the square root of the radius is at least `9`. -/
theorem nine_le_curl (θ : ℝ) : 9 ≤ 89 + 80 * sin θ := by
  linarith [neg_one_le_sin θ]

/-- The denominator in the angle is at least `3`. -/
theorem three_le_curl (θ : ℝ) : 3 ≤ 8 + 5 * sin θ := by
  linarith [neg_one_le_sin θ]

/-- The radius of the limaçon is positive. -/
theorem curlRadius_pos (t : ℝ) : 0 < curlRadius t :=
  mul_pos (by norm_num) (Real.sqrt_pos.2 (by linarith [nine_le_curl (angle t)]))

/-- The square of the radius of the limaçon. -/
theorem curlRadius_sq (t : ℝ) : curlRadius t ^ 2 = 801 / 100 + 36 / 5 * sin (angle t) := by
  unfold curlRadius
  rw [mul_pow, Real.sq_sqrt (by linarith [nine_le_curl (angle t)])]
  ring

/-- The radius of the limaçon has period `1`. -/
theorem curlRadius_add_one (t : ℝ) : curlRadius (t + 1) = curlRadius t := by
  have e : angle (t + 1) = angle t + 2 * π := by
    simp only [angle]
    ring
  simp only [curlRadius, e, sin_add_two_pi]

/-- The polar angle of the limaçon advances by `2π` over a period. -/
theorem curlAngle_add_one (t : ℝ) : curlAngle (t + 1) = curlAngle t + 2 * π := by
  have e : angle (t + 1) = angle t + 2 * π := by
    simp only [angle]
    ring
  simp only [curlAngle, e, sin_add_two_pi, cos_add_two_pi]
  ring

/-- The cosine and the sine of the correction `arctan (5 cos φ / (8 + 5 sin φ))` to the polar
angle. -/
theorem cos_sin_arctan_curl (θ : ℝ) :
    cos (arctan (5 * cos θ / (8 + 5 * sin θ))) = (8 + 5 * sin θ) / √(89 + 80 * sin θ) ∧
      sin (arctan (5 * cos θ / (8 + 5 * sin θ))) = 5 * cos θ / √(89 + 80 * sin θ) := by
  have hd : 0 < 8 + 5 * sin θ := by linarith [three_le_curl θ]
  have hE : 0 < 89 + 80 * sin θ := by linarith [nine_le_curl θ]
  have hE' : 0 < √(89 + 80 * sin θ) := Real.sqrt_pos.2 hE
  have hcs := sin_sq_add_cos_sq θ
  have hD : √(1 + (5 * cos θ / (8 + 5 * sin θ)) ^ 2) = √(89 + 80 * sin θ) / (8 + 5 * sin θ) := by
    have e : 1 + (5 * cos θ / (8 + 5 * sin θ)) ^ 2 = (89 + 80 * sin θ) / (8 + 5 * sin θ) ^ 2 := by
      field_simp
      linear_combination 25 * hcs
    rw [e, Real.sqrt_div hE.le, Real.sqrt_sq hd.le]
  rw [cos_arctan, sin_arctan, hD]
  constructor <;> field_simp

/-- **The limaçon in polar coordinates about the centre of the disc.** -/
theorem curlCurve_eq_polar (t : ℝ) :
    curlCurve t = !₂[curlRadius t * cos (curlAngle t), curlRadius t * sin (curlAngle t)] := by
  obtain ⟨hc, hs⟩ := cos_sin_arctan_curl (angle t)
  have hE : 0 < 89 + 80 * sin (angle t) := by linarith [nine_le_curl (angle t)]
  have hE0 : √(89 + 80 * sin (angle t)) ≠ 0 := (Real.sqrt_pos.2 hE).ne'
  have hcs := sin_sq_add_cos_sq (angle t)
  unfold curlCurve curlRadius curlAngle
  rw [cos_sub, sin_sub, hc, hs]
  generalize √(89 + 80 * sin (angle t)) = E at hE0
  generalize sin (angle t) = s at hcs
  generalize cos (angle t) = c at hcs
  have e1 : 3 / 10 * E * (c * ((8 + 5 * s) / E) + s * (5 * c / E)) = 3 / 10 * (8 * c + 10 * s * c) := by
    field_simp
    ring
  have e2 : 3 / 10 * E * (s * ((8 + 5 * s) / E) - c * (5 * c / E)) =
      3 / 10 * (8 * s + 5 * s ^ 2 - 5 * c ^ 2) := by
    field_simp
  rw [e1, e2]
  refine euclidean_two_eq_iff.2 ⟨by ring, by linear_combination (3 / 2 : ℝ) * hcs⟩

/-- The polar radius of the limaçon is smooth. -/
theorem contDiff_curlRadius : ContDiff ℝ ∞ curlRadius := by
  have hs : ContDiff ℝ ∞ fun t => sin (angle t) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  exact contDiff_const.mul ((contDiff_const.add (contDiff_const.mul hs)).sqrt
    fun t => by linarith [nine_le_curl (angle t)])

/-- The polar angle of the limaçon is smooth. -/
theorem contDiff_curlAngle : ContDiff ℝ ∞ curlAngle := by
  have ha : ContDiff ℝ ∞ angle := contDiff_const.mul contDiff_id
  have hs : ContDiff ℝ ∞ fun t => sin (angle t) := Real.contDiff_sin.comp ha
  have hc : ContDiff ℝ ∞ fun t => cos (angle t) := Real.contDiff_cos.comp ha
  exact ha.sub (((contDiff_const.mul hc).div (contDiff_const.add (contDiff_const.mul hs))
    fun t => by linarith [three_le_curl (angle t)]).arctan)

/-- The derivative of the polar angle of the limaçon. -/
theorem hasDerivAt_curlAngle (t : ℝ) :
    HasDerivAt curlAngle
      (2 * π * ((114 + 120 * sin (angle t)) / (89 + 80 * sin (angle t)))) t := by
  have hd : 0 < 8 + 5 * sin (angle t) := by linarith [three_le_curl (angle t)]
  have hE : 0 < 89 + 80 * sin (angle t) := by linarith [nine_le_curl (angle t)]
  have hcs := sin_sq_add_cos_sq (angle t)
  have ha : HasDerivAt angle (2 * π) t := by
    show HasDerivAt (fun t => 2 * π * t) (2 * π) t
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  have hsin : HasDerivAt (fun t => sin (angle t)) (cos (angle t) * (2 * π)) t :=
    (Real.hasDerivAt_sin (angle t)).comp t ha
  have hcos : HasDerivAt (fun t => cos (angle t)) (-sin (angle t) * (2 * π)) t :=
    (Real.hasDerivAt_cos (angle t)).comp t ha
  have hy := ((hcos.const_mul 5).div ((hsin.const_mul 5).const_add 8) hd.ne').arctan
  have h := ha.sub hy
  have e : 2 * π * ((114 + 120 * sin (angle t)) / (89 + 80 * sin (angle t))) =
      2 * π - 1 / (1 + (5 * cos (angle t) / (8 + 5 * sin (angle t))) ^ 2) *
        ((5 * (-sin (angle t) * (2 * π)) * (8 + 5 * sin (angle t)) -
          5 * cos (angle t) * (5 * (cos (angle t) * (2 * π)))) / (8 + 5 * sin (angle t)) ^ 2) := by
    have hd0 := hd.ne'
    have hE0 := hE.ne'
    generalize sin (angle t) = s at hcs hd0 hE0
    generalize cos (angle t) = c at hcs
    have e1 : 1 + (5 * c / (8 + 5 * s)) ^ 2 = (89 + 80 * s) / (8 + 5 * s) ^ 2 := by
      field_simp
      linear_combination 25 * hcs
    have e2 : 5 * (-s * (2 * π)) * (8 + 5 * s) - 5 * c * (5 * (c * (2 * π))) =
        -(2 * π) * (25 + 40 * s) := by
      linear_combination (-50 * π) * hcs
    have e3 : 1 / ((89 + 80 * s) / (8 + 5 * s) ^ 2) * (-(2 * π) * (25 + 40 * s) / (8 + 5 * s) ^ 2) =
        -(2 * π) * (25 + 40 * s) / (89 + 80 * s) := by
      rw [one_div, inv_div, div_mul_div_comm, mul_comm ((8 + 5 * s) ^ 2),
        mul_div_mul_right _ _ (pow_ne_zero 2 hd0)]
    have e4 : (114 + 120 * s) / (89 + 80 * s) = 1 + (25 + 40 * s) / (89 + 80 * s) := by
      rw [one_add_div hE0]
      congr 1
      ring
    rw [e1, e2, e3, e4]
    ring
  rw [e]
  exact h

end Skein.TwicePuncturedDisc
