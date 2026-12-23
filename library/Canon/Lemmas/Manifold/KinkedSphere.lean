import Canon.Lemmas.Manifold.KinkedPlane
import Canon.Lemmas.RiemannSurface.SphereCharts

/-!
# The sphere with a chart that has a kink

`KinkedSphere.chartedSpace` is the Riemann sphere with its two charts, which stay the preferred ones,
and one more: the coordinate `z` followed by a homeomorphism of the plane with a kink along the
imaginary axis.  The third chart does not fit together smoothly with the others, so this charted
space is no smooth surface, although what is read in preferred charts alone cannot see it.
-/

open Set Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff

noncomputable section

namespace KinkedSphere

/-- The homeomorphism `x + i y ↦ 2 x + |x| + i y` of the plane, which has a kink at `x = 0`. -/
def kink : ℂ ≃ₜ ℂ :=
  (Complex.equivRealProdCLM.toHomeomorph.trans (KinkedPlane.kink.prodCongr (.refl ℝ))).trans
    Complex.equivRealProdCLM.symm.toHomeomorph

/-- The sphere with its two charts and one more, which has a kink. -/
@[reducible] def chartedSpace : ChartedSpace ℂ (OnePoint ℂ) where
  __ := sphereChartedSpace
  atlas := insert (chartZero ≫ₕ kink.toOpenPartialHomeomorph) sphereChartedSpace.atlas
  chart_mem_atlas x := mem_insert_of_mem _ (sphereChartedSpace.chart_mem_atlas x)

attribute [local instance] chartedSpace

/-- The sphere with a chart that has a kink is no smooth surface. -/
theorem not_isManifold : ¬ IsManifold 𝓘(ℝ, ℂ) ∞ (OnePoint ℂ) := by
  intro h
  have h1 := h.compatible (mem_insert_of_mem _ chartZero_mem_atlas)
    (mem_insert (chartZero ≫ₕ kink.toOpenPartialHomeomorph) _)
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h1
  have h2 : ContDiff ℝ ∞ kink := by
    have e : (chartZero.symm : ℂ → OnePoint ℂ) = (↑) := rfl
    simpa [contDiffPregroupoid, chartZero_target, chartZero_source, contDiffOn_univ,
      Function.comp_def, e] using h1.1
  have h3 : Differentiable ℝ fun t : ℝ => (kink t).re :=
    (Complex.reCLM.contDiff.comp (h2.comp Complex.ofRealCLM.contDiff)).differentiable (by simp)
  have h4 := (h3 0).sub (differentiableAt_id.const_mul 2)
  refine not_differentiableAt_abs_zero
    (h4.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_))
  simp [kink, KinkedPlane.kink]

end KinkedSphere

end
