import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Topology.Compactification.OnePoint.Basic
import Canon.Geometry.Manifold.RiemannSurface

/-!
# The Riemann sphere as the one-point compactification of the plane

The two coordinates `z` and `1 / z` of `OnePoint ℂ`, their analytic change of coordinates, and the
resulting structure of a Riemann surface, which is not registered as an instance: see
`sphereChartedSpace`.
-/

open Set Topology Filter TopologicalSpace OnePoint
open scoped Manifold ContDiff

noncomputable section

namespace Canon.Models.RiemannSphereOnePoint

/-- The inversion `z ↦ 1 / z` of the Riemann sphere, exchanging `0` and `∞`. -/
def sphereInv (x : OnePoint ℂ) : OnePoint ℂ :=
  x.elim ((0 : ℂ) : OnePoint ℂ) fun z =>
    if z = 0 then (∞ : OnePoint ℂ) else ((z⁻¹ : ℂ) : OnePoint ℂ)

/-- The inversion sends `∞` to `0`. -/
@[simp] theorem sphereInv_infty : sphereInv (∞ : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := rfl

/-- The inversion on a point of the plane. -/
theorem sphereInv_coe (z : ℂ) :
    sphereInv z = if z = 0 then (∞ : OnePoint ℂ) else ((z⁻¹ : ℂ) : OnePoint ℂ) := rfl

/-- The inversion sends `0` to `∞`. -/
@[simp] theorem sphereInv_zero : sphereInv ((0 : ℂ) : OnePoint ℂ) = (∞ : OnePoint ℂ) := by
  simp [sphereInv_coe]

/-- The inversion sends a nonzero point `z` of the plane to `z⁻¹`. -/
theorem sphereInv_coe_of_ne {z : ℂ} (hz : z ≠ 0) :
    sphereInv z = ((z⁻¹ : ℂ) : OnePoint ℂ) := by
  simp [sphereInv_coe, hz]

/-- The inversion is an involution. -/
theorem sphereInv_sphereInv (x : OnePoint ℂ) : sphereInv (sphereInv x) = x := by
  induction x using OnePoint.rec with
  | infty => simp
  | coe z =>
    by_cases hz : z = 0
    · subst hz; simp
    · rw [sphereInv_coe_of_ne hz, sphereInv_coe_of_ne (inv_ne_zero hz), inv_inv]

/-- The inversion of the sphere is continuous. -/
theorem continuous_sphereInv : Continuous sphereInv := by
  rw [OnePoint.continuous_iff]
  have hcc : coclosedCompact ℂ = Bornology.cobounded ℂ := by
    rw [Filter.coclosedCompact_eq_cocompact, Metric.cobounded_eq_cocompact]
  refine ⟨?_, ?_⟩
  · rw [sphereInv_infty, hcc]
    have hev : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, z ≠ 0 := by
      rw [← hcc, Filter.coclosedCompact_eq_cocompact]
      exact (isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact
    refine Tendsto.congr' (f₁ := fun z : ℂ => ((z⁻¹ : ℂ) : OnePoint ℂ)) ?_ ?_
    · filter_upwards [hev] with z hz
      exact (sphereInv_coe_of_ne hz).symm
    · exact (continuous_coe.tendsto 0).comp tendsto_inv₀_cobounded
  · rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z = 0
    · subst hz
      rw [← continuousWithinAt_compl_self, ContinuousWithinAt]
      simp only [sphereInv_zero]
      refine Tendsto.congr' (f₁ := fun z : ℂ => ((z⁻¹ : ℂ) : OnePoint ℂ)) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with w hw
        exact (sphereInv_coe_of_ne hw).symm
      · refine tendsto_coe_infty.comp ?_
        rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
        exact tendsto_inv₀_nhdsNE_zero
    · refine ContinuousAt.congr (f := fun z : ℂ => ((z⁻¹ : ℂ) : OnePoint ℂ)) ?_ ?_
      · exact continuous_coe.continuousAt.comp (continuousAt_inv₀ hz)
      · filter_upwards [isOpen_ne.mem_nhds hz] with w hw
        exact (sphereInv_coe_of_ne hw).symm

/-- The inversion as a homeomorphism of the sphere. -/
def sphereInvHomeomorph : OnePoint ℂ ≃ₜ OnePoint ℂ where
  toFun := sphereInv
  invFun := sphereInv
  left_inv := sphereInv_sphereInv
  right_inv := sphereInv_sphereInv
  continuous_toFun := continuous_sphereInv
  continuous_invFun := continuous_sphereInv


/-- The coordinate `z` of the sphere, defined on the plane. -/
def chartZero : OpenPartialHomeomorph (OnePoint ℂ) ℂ :=
  (OnePoint.isOpenEmbedding_coe.toOpenPartialHomeomorph ((↑) : ℂ → OnePoint ℂ)).symm

/-- The coordinate `1 / z` of the sphere, defined off `0`. -/
def chartInfty : OpenPartialHomeomorph (OnePoint ℂ) ℂ :=
  sphereInvHomeomorph.toOpenPartialHomeomorph ≫ₕ chartZero

/-- The inverse of the coordinate `z` is the inclusion of the plane. -/
@[simp] theorem chartZero_symm_apply (w : ℂ) : chartZero.symm w = (w : OnePoint ℂ) := rfl

/-- The coordinate `z` of a point of the plane is the point. -/
@[simp] theorem chartZero_coe (z : ℂ) : chartZero (z : OnePoint ℂ) = z :=
  OnePoint.isOpenEmbedding_coe.toOpenPartialHomeomorph_left_inv _

/-- The coordinate `z` is defined on the plane. -/
theorem chartZero_source : chartZero.source = range ((↑) : ℂ → OnePoint ℂ) := by
  rw [chartZero, OpenPartialHomeomorph.symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_target]

/-- The coordinate `z` takes every value. -/
theorem chartZero_target : chartZero.target = univ := by
  rw [chartZero, OpenPartialHomeomorph.symm_target, IsOpenEmbedding.toOpenPartialHomeomorph_source]

/-- The coordinate `1 / z` is the coordinate `z` of the inverted point. -/
theorem chartInfty_apply (x : OnePoint ℂ) : chartInfty x = chartZero (sphereInv x) := rfl

/-- The inverse of the coordinate `1 / z` is the inversion of the inclusion. -/
theorem chartInfty_symm_apply (w : ℂ) : chartInfty.symm w = sphereInv (w : OnePoint ℂ) := rfl

/-- The coordinate `1 / z` is defined where the inverted point is in the plane. -/
theorem chartInfty_source : chartInfty.source = sphereInv ⁻¹' range ((↑) : ℂ → OnePoint ℂ) := by
  simp [chartInfty, chartZero_source, sphereInvHomeomorph]

/-- The coordinate `1 / z` takes every value. -/
theorem chartInfty_target : chartInfty.target = univ := by
  simp [chartInfty, chartZero_target]

/-- If the inverse of a point `w` of the plane is in the plane, it is `w⁻¹` and `w ≠ 0`. -/
theorem chartZero_sphereInv {w : ℂ} (hw : sphereInv (w : OnePoint ℂ) ∈ range ((↑) : ℂ → _)) :
    w ≠ 0 ∧ chartZero (sphereInv (w : OnePoint ℂ)) = w⁻¹ := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    obtain ⟨z, hz⟩ := hw
    simp at hz
  exact ⟨hw0, by rw [sphereInv_coe_of_ne hw0, chartZero_coe]⟩

/-- The sphere with its two coordinates `z` and `1 / z`.  It is not an instance: a file that
wants the sphere as a manifold makes it, `sphere_isManifold` and `sphere_riemannSurface` local
instances. -/
@[reducible] def sphereChartedSpace : ChartedSpace ℂ (OnePoint ℂ) where
  atlas := {chartZero, chartInfty}
  chartAt x := x.elim chartInfty fun _ => chartZero
  mem_chart_source x := by
    induction x using OnePoint.rec with
    | infty => simp [chartInfty_source]
    | coe z => simp [chartZero_source]
  chart_mem_atlas x := by
    induction x using OnePoint.rec with
    | infty => simp
    | coe z => simp

section

attribute [local instance] sphereChartedSpace

/-- The coordinate `z` is a chart of the sphere. -/
theorem chartZero_mem_atlas : chartZero ∈ atlas ℂ (OnePoint ℂ) := Or.inl rfl

/-- The coordinate `1 / z` is a chart of the sphere. -/
theorem chartInfty_mem_atlas : chartInfty ∈ atlas ℂ (OnePoint ℂ) := Or.inr rfl

/-- The changes of coordinates of the sphere are analytic. -/
theorem contDiffOn_sphere_transition (e e' : OpenPartialHomeomorph (OnePoint ℂ) ℂ)
    (he : e ∈ atlas ℂ (OnePoint ℂ)) (he' : e' ∈ atlas ℂ (OnePoint ℂ)) :
    ContDiffOn ℂ ω (e.symm ≫ₕ e') (e.symm ≫ₕ e').source := by
  have hid : ∀ w : ℂ, chartZero (sphereInv (sphereInv (w : OnePoint ℂ))) = w := fun w => by
    rw [sphereInv_sphereInv, chartZero_coe]
  have hinv : ContDiffOn ℂ ω (fun w : ℂ => chartZero (sphereInv (w : OnePoint ℂ)))
      {w | sphereInv (w : OnePoint ℂ) ∈ range ((↑) : ℂ → _)} :=
    (contDiffOn_inv ℂ).congr_mono (fun w hw => (chartZero_sphereInv hw).2)
      (fun w hw => (chartZero_sphereInv hw).1)
  simp only [atlas] at he he'
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl
  · exact contDiffOn_id.congr fun w _ => by simp
  · refine hinv.mono fun w hw => ?_
    simpa [chartInfty_source] using hw.2
  · refine hinv.congr_mono (fun w _ => ?_) fun w hw => ?_
    · simp [chartInfty_symm_apply]
    · simpa [chartInfty_symm_apply, chartZero_source] using hw.2
  · exact contDiffOn_id.congr fun w _ => by simp [chartInfty_apply, chartInfty_symm_apply, hid]

/-- The sphere is an analytic manifold. -/
theorem sphere_isManifold : IsManifold 𝓘(ℂ) ω (OnePoint ℂ) :=
  isManifold_of_contDiffOn 𝓘(ℂ) ω (OnePoint ℂ) fun e e' he he' => by
    simpa using contDiffOn_sphere_transition e e' he he'

attribute [local instance] sphere_isManifold

/-- The sphere is a Riemann surface. -/
theorem sphere_riemannSurface : _root_.RiemannSurface (OnePoint ℂ) where

end

end Canon.Models.RiemannSphereOnePoint

end
