/-
Charts of a surface with an oriented atlas preserve orientation.
-/
import Canon.Lemmas.RibbonGraph.Surface.Oriented
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Charts of an oriented atlas and orientations

Let `N` be a surface with an oriented atlas, and let its model plane `ℝ × ℝ` be identified
linearly with a vector space `E`, so that `N` is a manifold modelled on `E`. A chart of `N`,
followed by a linear identification of `ℝ × ℝ` with `E`, is a map from `N` to `E`, and its
differential is known from the changes of charts.

## Main results

* `RibbonGraphB.det_comp_comp_symm`: the determinant of an endomorphism of the plane read through
  two linear identifications.
* `RibbonGraphB.preservesAt_chart_of_isOrientedAtlas`: charts preserve orientation when the two
  identifications agree.
* `RibbonGraphB.preservesAt_neg_chart_of_isOrientedAtlas`: charts reverse orientation when the
  two identifications differ by a linear map of negative determinant.
-/

open scoped Manifold ContDiff Topology
open Module

noncomputable section

namespace RibbonGraphB

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The determinant of an endomorphism of the plane read through two linear identifications of
the plane with a vector space. -/
theorem det_comp_comp_symm (ε ε' : (ℝ × ℝ) ≃L[ℝ] E) (A : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
    LinearMap.det (((ε' : (ℝ × ℝ) →L[ℝ] E).comp (A.comp (ε.symm : E →L[ℝ] ℝ × ℝ)) :
      E →L[ℝ] E) : E →ₗ[ℝ] E) =
      A.det * LinearMap.det ((ε.symm.trans ε').toLinearEquiv : E →ₗ[ℝ] E) := by
  have h : (((ε' : (ℝ × ℝ) →L[ℝ] E).comp (A.comp (ε.symm : E →L[ℝ] ℝ × ℝ)) : E →L[ℝ] E) :
      E →ₗ[ℝ] E) = ((ε.symm.trans ε').toLinearEquiv : E →ₗ[ℝ] E) ∘ₗ
        ((ε.toLinearEquiv : (ℝ × ℝ) →ₗ[ℝ] E) ∘ₗ (A : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ) ∘ₗ
          (ε.toLinearEquiv.symm : E →ₗ[ℝ] ℝ × ℝ)) := by
    ext v
    simp
  rw [h, LinearMap.det_comp, LinearMap.det_conj, mul_comm]

/-- The derivative of the change of charts from the preferred chart at a point to a chart around
it has positive determinant at that point, for an oriented atlas. -/
theorem det_fderiv_chartAt_symm_trans_pos [IsOrientedAtlas N]
    {e : OpenPartialHomeomorph N (ℝ × ℝ)} (he : e ∈ atlas (ℝ × ℝ) N) {x : N}
    (hx : x ∈ e.source) :
    0 < (fderiv ℝ ((chartAt (ℝ × ℝ) x).symm ≫ₕ e) (chartAt (ℝ × ℝ) x x)).det := by
  refine IsOrientedAtlas.det_pos _ (chart_mem_atlas _ x) _ he _ ?_
  simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    Set.mem_inter_iff, Set.mem_preimage]
  exact ⟨(chartAt (ℝ × ℝ) x).map_source (mem_chart_source _ x),
    by rwa [(chartAt (ℝ × ℝ) x).left_inv (mem_chart_source _ x)]⟩

/-- A chart of a surface with an oriented atlas preserves orientation at a point, from the
surface with an orientation that reads `ω` there to the model vector space with an orientation
that reads `ω` at the image, when the model plane and the plane of values are identified with
the vector space in the same way. -/
theorem preservesAt_chart_of_isOrientedAtlas [FiniteDimensional ℝ E]
    [IsManifold 𝓘(ℝ, ℝ × ℝ) 1 N] [IsOrientedAtlas N] (ε : (ℝ × ℝ) ≃L[ℝ] E)
    {o : Manifold.Orientation (𝓘(ℝ, ℝ × ℝ).transContinuousLinearEquiv ε) N}
    {o' : Manifold.Orientation 𝓘(ℝ, E) E} {e : OpenPartialHomeomorph N (ℝ × ℝ)}
    (he : e ∈ atlas (ℝ × ℝ) N) {x : N} (hx : x ∈ e.source)
    (h : o.toFun x = o'.toFun (ε (e x))) :
    o.PreservesAt o' (fun y => ε (e y)) x := by
  refine Manifold.Orientation.preservesAt_of_det_mfderiv_pos h rfl
    (mfderiv_chart_transContinuousLinearEquiv ε ε he hx) ?_
  rw [det_comp_comp_symm]
  have h1 : LinearMap.det ((ε.symm.trans ε).toLinearEquiv : E →ₗ[ℝ] E) = 1 := by
    have : ((ε.symm.trans ε).toLinearEquiv : E →ₗ[ℝ] E) = LinearMap.id := by
      ext v
      simp
    rw [this, LinearMap.det_id]
  rw [h1, mul_one]
  exact det_fderiv_chartAt_symm_trans_pos he hx

/-- A chart of a surface with an oriented atlas reverses orientation at a point when the model
plane of the surface and the plane of values are identified with the vector space in ways that
differ by a linear map of negative determinant. -/
theorem preservesAt_neg_chart_of_isOrientedAtlas [FiniteDimensional ℝ E]
    [IsManifold 𝓘(ℝ, ℝ × ℝ) 1 N] [IsOrientedAtlas N] (ε ε' : (ℝ × ℝ) ≃L[ℝ] E)
    (hε : LinearMap.det ((ε.symm.trans ε').toLinearEquiv : E →ₗ[ℝ] E) < 0)
    {o : Manifold.Orientation (𝓘(ℝ, ℝ × ℝ).transContinuousLinearEquiv ε) N}
    {o' : Manifold.Orientation 𝓘(ℝ, E) E} {e : OpenPartialHomeomorph N (ℝ × ℝ)}
    (he : e ∈ atlas (ℝ × ℝ) N) {x : N} (hx : x ∈ e.source)
    (h : o.toFun x = o'.toFun (ε' (e x))) :
    o.PreservesAt (-o') (fun y => ε' (e y)) x := by
  refine Manifold.Orientation.preservesAt_neg_of_det_mfderiv_neg h rfl
    (mfderiv_chart_transContinuousLinearEquiv ε ε' he hx) ?_
  rw [det_comp_comp_symm]
  exact mul_neg_of_pos_of_neg (det_fderiv_chartAt_symm_trans_pos he hx) hε

end RibbonGraphB
