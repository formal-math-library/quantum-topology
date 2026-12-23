import Canon.Hyperbolic.FigureEightVolume
import Canon.Lemmas.Hyperbolic.FigureEightClosedForm
import Canon.Lemmas.VolumeConjecture.FigureEightStructure

/-!
# The volume function of the figure-eight knot at `y = π|a - 1|`

For `|a - 1| ≤ 1/10` and `y = π|a - 1|` the volume `Hyperbolic.figureEightVolume y`, an integral
along the A-polynomial curve of the figure-eight knot, is `2 (Λ(θ + y) + Λ(θ - y))` with
`θ = VolumeConjecture.figureEightAngle a`, and it is positive.  The first is the closed form of the
integral, the second holds since the integrand `log |l|` is positive on `(0, π/3)` and its
integral over `[0, π/3]` is the volume `6 Λ(π/3)` of the complete structure.

## Main results

* `VolumeConjecture.figureEightVolume_eq_sub_integral`: the volume function as an integral, for
  `0 ≤ y ≤ π/2`.
* `VolumeConjecture.figureEightVolume_eq_lobachevsky_figureEightAngle`: the closed form.
* `VolumeConjecture.figureEightVolume_pos_of_abs_sub_one_le`: positivity.
-/

open Real Hyperbolic

namespace VolumeConjecture

/-- For `0 ≤ y ≤ π/2` the volume function of the figure-eight knot is the volume of the complete
structure minus twice the integral of `log |l|` from `0` to `y`. -/
theorem figureEightVolume_eq_sub_integral {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ π / 2) :
    figureEightVolume y = 6 * lobachevsky (π / 3) -
      2 * ∫ t in (0 : ℝ)..y, log ‖figureEightVolume.longitude t‖ := by
  have h : |y - round (y / π) * π| = y := by
    rw [div_eq_inv_mul, ← AddCircle.norm_eq, (AddCircle.norm_coe_eq_abs_iff π pi_ne_zero).2
      (by rwa [abs_of_nonneg hy0, abs_of_pos pi_pos]), abs_of_nonneg hy0]
  rw [figureEightVolume, h]

/-- For `|a - 1| ≤ 1/10` and `y = π|a - 1|`: the volume function of the figure-eight knot at `y`
is `2 (Λ(θ + y) + Λ(θ - y))`, where `θ = arccos (cos 2y - 1/2) / 2`. -/
theorem figureEightVolume_eq_lobachevsky_figureEightAngle {a : ℝ} (ha : |a - 1| ≤ 1 / 10) :
    figureEightVolume (π * |a - 1|) =
      2 * (lobachevsky (figureEightAngle a + π * |a - 1|) +
        lobachevsky (figureEightAngle a - π * |a - 1|)) := by
  obtain ⟨hy0, hy1⟩ := pi_mul_abs_sub_one_mem ha
  have hpi := Real.pi_pos
  have h := FigureEightLongitude.sub_two_mul_integral_log_norm_eq
    (Z := figureEightVolume.longitude) (fun _ => rfl) hy0 (by linarith)
  rw [figureEightVolume_eq_sub_integral hy0 (by linarith), h, figureEightAngle]

/-- For `|a - 1| ≤ 1/10` the volume function of the figure-eight knot is positive at
`y = π|a - 1|`. -/
theorem figureEightVolume_pos_of_abs_sub_one_le {a : ℝ} (ha : |a - 1| ≤ 1 / 10) :
    0 < figureEightVolume (π * |a - 1|) := by
  obtain ⟨hy0, hy1⟩ := pi_mul_abs_sub_one_mem ha
  have hpi := Real.pi_pos
  have hc := FigureEightLongitude.continuous_log_norm (Z := figureEightVolume.longitude)
    fun _ => rfl
  have hpos := FigureEightLongitude.integral_log_norm_pos (Z := figureEightVolume.longitude)
    (fun _ => rfl) hy0 (b := π / 3) (by linarith) le_rfl
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 (π * |a - 1|))
    (hc.intervalIntegrable (μ := MeasureTheory.volume) (π * |a - 1|) (π / 3))
  have h3 := FigureEightLongitude.two_mul_integral_log_norm_pi_div_three
    (Z := figureEightVolume.longitude) fun _ => rfl
  rw [figureEightVolume_eq_sub_integral hy0 (by linarith)]
  linarith

end VolumeConjecture
