/-
Hyperbolic three-space of any negative curvature.
-/
import Canon.Lemmas.Published5.VectorSpaceMetric
import Canon.Lemmas.Riemannian.ConstantCurvatureTensors
import Canon.Lemmas.Riemannian.WarpedExpCurvature

/-!
# Metrics of constant negative curvature

* `Published5.exists_hasConstantCurvature_neg`: three-space has metrics of any constant negative
  curvature.
-/

open scoped Manifold ContDiff
open Bundle Riemannian

namespace Published5

/-- For each `X > 0` there is a metric of constant curvature `-X` on three-space. -/
theorem exists_hasConstantCurvature_neg {X : ℝ} (hX : 0 < X) :
    ∃ g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : EuclideanSpace ℝ (Fin 3) => TangentSpace (𝓡 3) x), HasConstantCurvature g (-X) := by
  have h : HasConstantCurvature hyperbolicMetric (-1) := fun e he y _ u v huv => by
    rw [chartedSpaceSelf_atlas] at he
    subst he
    rw [show AdmitsCompleteMetricWithCurvatureIn.chartMetric (M := EuclideanSpace ℝ (Fin 3))
      hyperbolicMetric.inner (OpenPartialHomeomorph.refl _) = warpedMetric Real.exp Real.exp from
        funext fun z => chartMetric_of_symm_eq_id (warpedMetric Real.exp Real.exp) rfl z]
    have h0 := Real.exp_ne_zero (y 0)
    rw [sectionalCurvature, warpedMetric_exp_curvature_apply Real.contDiff_exp.contDiffAt h0,
      warpedMetric_gram, div_eq_iff (warpedMetric_gram_pos h0 h0 huv).ne']
    simp only [Real.deriv_exp]
    ring
  refine ⟨scaleMetric hyperbolicMetric X⁻¹, ?_⟩
  have := h.scaleMetric (inv_pos.2 hX)
  rwa [neg_div, one_div, inv_inv] at this

end Published5
