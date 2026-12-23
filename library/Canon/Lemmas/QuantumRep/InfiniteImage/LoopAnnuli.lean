/-
Annuli round the first two holes in the loop chart, on the upper sheet.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.ChartAnnuli
import Canon.Lemmas.QuantumRep.InfiniteImage.TwoCentreRegion
import Canon.Lemmas.Skein.TwoCentre.RayPoints

/-!
# Annuli round the first two holes in the loop chart

For `g ≥ 2` let `x₀` be the point half-way between the centres `x₀ ∓ 3ρ` of the holes `0` and
`1` of the standard surface of genus `g`.  The loop chart `Skein.TwoCentre.loopChart` about
the two centres gives the two-centre coordinate `(z - x₀)² - (3ρ)²` in polar form, on the
curves which run round both holes.  This file places the annulus of the link `u` of the model
in this chart, and shows that the points of the chart between the holes and the annulus of `u`
lie in the region of the sheets.

## Main statements

* `Surface.StandardModel.loopChart_mem_sheetRegion`: the points of the loop chart outside the
  holes and inside the annulus of `u` lie in the region of the sheets.
* `Surface.StandardModel.neckAnnulus_eq_chartAnnulus_loopChart`: the annulus of `u` in the loop
  chart.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.TwoCentre

variable {f P : ℝ}

/-- The radius of the image of a circle about the midpoint is at least `P ^ 2 - f ^ 2`, its
value on the ray away from the centres. -/
theorem sq_sub_sq_le_circleRadius (hfP : |f| < P) (α : ℝ) :
    P ^ 2 - f ^ 2 ≤ circleRadius f P α := by
  have hP : 0 ≤ P := (abs_nonneg f).trans hfP.le
  have hf2 : f ^ 2 ≤ P ^ 2 := by
    rw [← sq_abs f]
    exact pow_le_pow_left₀ (abs_nonneg f) hfP.le 2
  have hcs := Real.sin_sq_add_cos_sq α
  have hc := Real.cos_le_one α
  have h1 : (P ^ 2 - f ^ 2 * (1 - Real.cos α)) ^ 2 ≤ P ^ 4 - f ^ 4 * Real.sin α ^ 2 := by
    have h2 : 0 ≤ (1 - Real.cos α) * (f ^ 2 * (P ^ 2 - f ^ 2)) :=
      mul_nonneg (by linarith) (mul_nonneg (sq_nonneg f) (by linarith))
    have e : P ^ 4 - f ^ 4 * Real.sin α ^ 2 - (P ^ 2 - f ^ 2 * (1 - Real.cos α)) ^ 2 =
        2 * ((1 - Real.cos α) * (f ^ 2 * (P ^ 2 - f ^ 2))) := by
      linear_combination (-f ^ 4) * hcs
    linarith
  have h3 := (le_abs_self _).trans (Real.abs_le_sqrt h1)
  rw [circleRadius]
  linarith

/-- The radius of the image of a circle about the midpoint is a function of the angle of the
loop chart. -/
theorem circleRadius_loop_add_one (f P s : ℝ) :
    circleRadius f P (4 * Real.pi * (s + 1)) = circleRadius f P (4 * Real.pi * s) := by
  rw [show 4 * Real.pi * (s + 1) = 4 * Real.pi * s + 2 * Real.pi + 2 * Real.pi by ring,
    circleRadius_add_two_pi, circleRadius_add_two_pi]

end Skein.TwoCentre

namespace Surface.StandardModel

open Skein Skein.PlanarAnnuli Skein.CircleBand Skein.TwoCentre

variable {g : ℕ}

/-- The points of the loop chart about the centres of the holes `0` and `1` with radius more
than `7 ρ²`, inside the circle of radius `23/4 ρ` about the midpoint, lie in the region of the
sheets. -/
theorem loopChart_mem_sheetRegion (hg : 2 ≤ g) {s R : ℝ} (h1 : 7 * holeRadius g ^ 2 < R)
    (h2 : R < circleRadius (3 * holeRadius g) (23 / 4 * holeRadius g) (4 * Real.pi * s)) :
    loopChart (neckCentre g) (3 * holeRadius g) (s, R) ∈ sheetRegion g := by
  have hρ := holeRadius_pos (by omega : 0 < g)
  have hR : 0 < R := lt_trans (by positivity) h1
  have hf : |3 * holeRadius g| < 23 / 4 * holeRadius g := by
    rw [abs_of_pos (by positivity)]
    linarith
  have hnorm : ‖(R : ℂ) * curve (2 * s)‖ = R := by
    rw [norm_mul, norm_curve, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  refine mem_sheetRegion_of_sq_eq_of_norm_lt hg (ζ := R * curve (2 * s))
    (loopChart_sub_sq (neckCentre g : ℂ) (3 * holeRadius g) (s, R)) (by rw [hnorm]; exact h1) ?_
  have h3 := (norm_lt_iff_lt_circleRadius hf hR.le
    (loopChart_sub_sq_exp (neckCentre g : ℂ) (3 * holeRadius g) s R)).2 h2
  linarith

/-- **The annulus of `u` in the loop chart**: the annulus between the images of the circles of
the radii `26/5 ρ` and `11/2 ρ` about the midpoint. -/
theorem neckAnnulus_eq_chartAnnulus_loopChart (hg : 2 ≤ g) :
    neckAnnulus g = chartAnnulus (loopChart (neckCentre g) (3 * holeRadius g))
      (fun s => circleRadius (3 * holeRadius g) (26 / 5 * holeRadius g) (4 * Real.pi * s))
      fun s => circleRadius (3 * holeRadius g) (11 / 2 * holeRadius g) (4 * Real.pi * s) := by
  have hρ := holeRadius_pos (by omega : 0 < g)
  have hf : |3 * holeRadius g| < 26 / 5 * holeRadius g := by
    rw [abs_of_pos (by positivity)]
    linarith
  rw [chartAnnulus_loopChart_circleRadius _ hf (by linarith)]
  rfl

end Surface.StandardModel
