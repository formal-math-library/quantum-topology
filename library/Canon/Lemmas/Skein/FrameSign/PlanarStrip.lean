/-
The frames of a band which is flat in a chart.
-/
import Canon.Lemmas.Skein.FrameSign.Chart
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The frames of a planar band in a chart

Let a band of a parallelized manifold `M` be seen through a chart `φ : ℝ³ → M` as a strip `S`
of the horizontal plane of `ℝ³`, lying face up: its lengthwise and crosswise derivatives are
horizontal and form a positively oriented pair.  Its frame at a point is then the frame, in the
chart, of the horizontal unit vector in the direction of travel and of the horizontal unit
vector a quarter turn further (`Skein.FrameSign.IsParallelization.bandFrame_chart_comp_of_planar`).

The direction of travel is measured by the angle `Skein.FrameSign.planeAngle ψ u` of a
horizontal vector `u` lying in the open half-plane around the direction of angle `ψ`: it is the
angle of `u` between `ψ - π / 2` and `ψ + π / 2`, and it depends continuously on `u`.
-/

open scoped Manifold ContDiff Topology
open Matrix Set Real

noncomputable section

namespace Skein.FrameSign

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {τ : TangentBundle J M → Fin 3 → ℝ} {φ : EuclideanSpace ℝ (Fin 3) → M}

/-- A horizontal vector of `ℝ³` in terms of the horizontal unit vectors at the angles `α` and
`α + π / 2`. -/
theorem eq_planeDir_combination (α : ℝ) {w : EuclideanSpace ℝ (Fin 3)} (hw : w 2 = 0) :
    w = (w 0 * cos α + w 1 * sin α) • planeDir α +
      (-w 0 * sin α + w 1 * cos α) • planeDir (α + π / 2) := by
  have h := sin_sq_add_cos_sq α
  ext i
  fin_cases i
  · simp only [planeDir, cos_add_pi_div_two, sin_add_pi_div_two]
    simp
    linear_combination (-w 0) * h
  · simp only [planeDir, cos_add_pi_div_two, sin_add_pi_div_two]
    simp
    linear_combination (-w 1) * h
  · simpa [planeDir] using hw

/-- The angle, between `ψ - π / 2` and `ψ + π / 2`, of a horizontal vector `u` of `ℝ³` whose
scalar product with the horizontal unit vector at the angle `ψ` is positive. -/
def planeAngle (ψ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ψ + arctan ((-u 0 * sin ψ + u 1 * cos ψ) / (u 0 * cos ψ + u 1 * sin ψ))

/-- A horizontal vector in the open half-plane around the direction of angle `ψ` is a positive
multiple of the horizontal unit vector at its angle. -/
theorem exists_eq_smul_planeDir_planeAngle {ψ : ℝ} {u : EuclideanSpace ℝ (Fin 3)}
    (hu : u 2 = 0) (hp : 0 < u 0 * cos ψ + u 1 * sin ψ) :
    ∃ r : ℝ, 0 < r ∧ u = r • planeDir (planeAngle ψ u) := by
  set p := u 0 * cos ψ + u 1 * sin ψ with hpdef
  set n := -u 0 * sin ψ + u 1 * cos ψ with hndef
  have hsq : 0 < √(1 + (n / p) ^ 2) := sqrt_pos.2 (by positivity)
  have h := sin_sq_add_cos_sq ψ
  refine ⟨p * √(1 + (n / p) ^ 2), mul_pos hp hsq, ?_⟩
  have hc : p * √(1 + (n / p) ^ 2) * cos (arctan (n / p)) = p := by
    rw [cos_arctan]
    field_simp
  have hs : p * √(1 + (n / p) ^ 2) * sin (arctan (n / p)) = n := by
    rw [sin_arctan]
    field_simp
  ext i
  fin_cases i
  · simp only [planeAngle, planeDir, cos_add, ← hpdef, ← hndef]
    simp
    linear_combination (-cos ψ) * hc + sin ψ * hs + (-u 0) * h
  · simp only [planeAngle, planeDir, sin_add, ← hpdef, ← hndef]
    simp
    linear_combination (-sin ψ) * hc - cos ψ * hs + (-u 1) * h
  · simpa [planeDir] using hu

/-- The angle of a positive multiple of the horizontal unit vector at the angle `θ`, measured
around a direction `ψ` less than a quarter turn away from `θ`, is `θ`. -/
theorem planeAngle_smul_planeDir {ψ θ r : ℝ} (hr : 0 < r) (h : |θ - ψ| < π / 2) :
    planeAngle ψ (r • planeDir θ) = θ := by
  have h1 := abs_lt.1 h
  have hcos : 0 < cos (θ - ψ) := cos_pos_of_mem_Ioo ⟨h1.1, h1.2⟩
  have h2 : (-(r • planeDir θ) 0 * sin ψ + (r • planeDir θ) 1 * cos ψ) /
      ((r • planeDir θ) 0 * cos ψ + (r • planeDir θ) 1 * sin ψ) = tan (θ - ψ) := by
    rw [tan_eq_sin_div_cos, sin_sub, cos_sub]
    simp only [planeDir]
    simp
    rw [cos_sub] at hcos
    field_simp
    ring
  rw [planeAngle, h2, arctan_tan h1.1 h1.2]
  ring

/-- The angle of a horizontal vector depends continuously on the vector, on the open half-plane
around the direction from which it is measured. -/
theorem continuousOn_planeAngle (ψ : ℝ) :
    ContinuousOn (planeAngle ψ) {u | 0 < u 0 * cos ψ + u 1 * sin ψ} := by
  have h0 : Continuous fun u : EuclideanSpace ℝ (Fin 3) => u 0 := by fun_prop
  have h1 : Continuous fun u : EuclideanSpace ℝ (Fin 3) => u 1 := by fun_prop
  refine continuousOn_const.add (continuous_arctan.comp_continuousOn ?_)
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu => ne_of_gt hu

variable [IsManifold J ∞ M]

/-- The frame, in a chart, of a positive multiple of the horizontal unit vector at the angle
`α` and of a horizontal vector on its left is the frame of the horizontal unit vectors at the
angles `α` and `α + π / 2`. -/
theorem IsParallelization.chartFrame_of_planar (hτ : IsParallelization J τ)
    (φ : EuclideanSpace ℝ (Fin 3) → M) (p : EuclideanSpace ℝ (Fin 3))
    {u w : EuclideanSpace ℝ (Fin 3)} {α r : ℝ} (hr : 0 < r) (hu : u = r • planeDir α)
    (hw : w 2 = 0) (hdet : 0 < u 0 * w 1 - u 1 * w 0) :
    chartFrame J τ φ p u w = chartFrame J τ φ p (planeDir α) (planeDir (α + π / 2)) := by
  have hν : 0 < -w 0 * sin α + w 1 * cos α := by
    have h1 : u 0 * w 1 - u 1 * w 0 = r * (-w 0 * sin α + w 1 * cos α) := by
      rw [hu]
      simp only [planeDir]
      simp
      ring
    rw [h1] at hdet
    exact (mul_pos_iff_of_pos_left hr).1 hdet
  have h2 := flagFrame_smul_add (chartVec J τ φ p (planeDir α))
    (chartVec J τ φ p (planeDir (α + π / 2))) hr (w 0 * cos α + w 1 * sin α) hν
  rw [chartFrame, chartFrame, ← h2, ← hτ.chartVec_smul, ← hτ.chartVec_smul, ← hτ.chartVec_smul,
    ← hτ.chartVec_add, ← hu, ← eq_planeDir_combination α hw]

/-- **The frame of a planar band in a chart.**  Let the band `φ ∘ S` be seen through the chart
`φ` as the strip `S` of `ℝ³`, whose two derivatives at the point `q` are horizontal and form a
positively oriented pair, the lengthwise derivative lying in the open half-plane around the
direction of angle `ψ`.  The frame of the band at `q` is the frame, in the chart, of the
horizontal unit vectors at the angle of the lengthwise derivative and a quarter turn further. -/
theorem IsParallelization.bandFrame_chart_comp_of_planar (hτ : IsParallelization J τ)
    {S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {q : ℝ × ℝ}
    (hφ : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J φ (S q))
    (hS : DifferentiableAt ℝ S q) (h1 : fderiv ℝ S q (1, 0) 2 = 0)
    (h2 : fderiv ℝ S q (0, 1) 2 = 0)
    (hdet : 0 < fderiv ℝ S q (1, 0) 0 * fderiv ℝ S q (0, 1) 1 -
      fderiv ℝ S q (1, 0) 1 * fderiv ℝ S q (0, 1) 0) {ψ : ℝ}
    (hψ : 0 < fderiv ℝ S q (1, 0) 0 * cos ψ + fderiv ℝ S q (1, 0) 1 * sin ψ) :
    bandFrame J τ (fun q => φ (S q)) q =
      chartFrame J τ φ (S q) (planeDir (planeAngle ψ (fderiv ℝ S q (1, 0))))
        (planeDir (planeAngle ψ (fderiv ℝ S q (1, 0)) + π / 2)) := by
  obtain ⟨r, hr, hu⟩ := exists_eq_smul_planeDir_planeAngle h1 hψ
  rw [bandFrame_chart_comp hφ hS]
  exact hτ.chartFrame_of_planar φ _ hr hu h2 hdet

end Skein.FrameSign
