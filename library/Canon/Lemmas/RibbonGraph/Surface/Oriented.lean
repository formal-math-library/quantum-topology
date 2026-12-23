/-
The derivative of a change of charts of a surface with an oriented atlas.
-/
import Canon.RibbonGraph.Surface.Diagram
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Changes of charts of an oriented atlas

## Main results

* `RibbonGraphB.det_tangentCoordChange_pos`: for a surface with an oriented atlas, the change of
  coordinates of the tangent bundle between two preferred charts has positive determinant, also
  when the model plane `ℝ × ℝ` is identified linearly with another vector space.
* `RibbonGraphB.differentiableAt_chart_transition`: changes of charts are differentiable.
* `RibbonGraphB.mfderiv_chart_transContinuousLinearEquiv`: the differential of a chart, when the
  model plane and the plane of values are identified linearly with other vector spaces.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace RibbonGraphB

/-- The derivative of a change of preferred charts of a surface with an oriented atlas, read
through a linear identification of the plane with another model vector space, has positive
determinant. -/
theorem det_tangentCoordChange_pos {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N]
    [IsManifold 𝓘(ℝ, ℝ × ℝ) 1 N] [IsOrientedAtlas N] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (e : (ℝ × ℝ) ≃L[ℝ] E) {x x₀ : N} (hx : x ∈ (chartAt (ℝ × ℝ) x₀).source) :
    0 < (tangentCoordChange (𝓘(ℝ, ℝ × ℝ).transContinuousLinearEquiv e) x x₀ x).det := by
  have hfun : (extChartAt (𝓘(ℝ, ℝ × ℝ).transContinuousLinearEquiv e) x₀ ∘
      (extChartAt (𝓘(ℝ, ℝ × ℝ).transContinuousLinearEquiv e) x).symm) =
      e ∘ ((chartAt (ℝ × ℝ) x).symm ≫ₕ chartAt (ℝ × ℝ) x₀) ∘ e.symm := by
    funext p
    simp
  have hpt : extChartAt (𝓘(ℝ, ℝ × ℝ).transContinuousLinearEquiv e) x x =
      e (chartAt (ℝ × ℝ) x x) := by
    simp
  have hrange : Set.range (𝓘(ℝ, ℝ × ℝ).transContinuousLinearEquiv e) = Set.univ := by
    rw [ModelWithCorners.transContinuousLinearEquiv_range]
    simp
  have hD : tangentCoordChange (𝓘(ℝ, ℝ × ℝ).transContinuousLinearEquiv e) x x₀ x =
      (e : (ℝ × ℝ) →L[ℝ] E).comp ((fderiv ℝ ((chartAt (ℝ × ℝ) x).symm ≫ₕ chartAt (ℝ × ℝ) x₀)
        (chartAt (ℝ × ℝ) x x)).comp (e.symm : E →L[ℝ] (ℝ × ℝ))) := by
    rw [tangentCoordChange_def, hrange, fderivWithin_univ, hfun, hpt,
      ContinuousLinearEquiv.comp_fderiv, ContinuousLinearEquiv.comp_right_fderiv,
      ContinuousLinearEquiv.symm_apply_apply]
  have hdet : (tangentCoordChange (𝓘(ℝ, ℝ × ℝ).transContinuousLinearEquiv e) x x₀ x).det =
      (fderiv ℝ ((chartAt (ℝ × ℝ) x).symm ≫ₕ chartAt (ℝ × ℝ) x₀) (chartAt (ℝ × ℝ) x x)).det := by
    rw [hD]
    exact LinearMap.det_conj _ e.toLinearEquiv
  rw [hdet]
  refine IsOrientedAtlas.det_pos _ (chart_mem_atlas _ x) _ (chart_mem_atlas _ x₀) _ ?_
  simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    Set.mem_inter_iff, Set.mem_preimage]
  exact ⟨(chartAt (ℝ × ℝ) x).map_source (mem_chart_source _ x),
    by rwa [(chartAt (ℝ × ℝ) x).left_inv (mem_chart_source _ x)]⟩

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- A change of charts of a `C¹` surface is differentiable. -/
theorem differentiableAt_chart_transition [IsManifold 𝓘(ℝ, ℝ × ℝ) 1 N]
    {e e' : OpenPartialHomeomorph N (ℝ × ℝ)} (he : e ∈ atlas (ℝ × ℝ) N)
    (he' : e' ∈ atlas (ℝ × ℝ) N) {p : ℝ × ℝ} (hp : p ∈ (e.symm ≫ₕ e').source) :
    DifferentiableAt ℝ (e.symm ≫ₕ e') p := by
  have h := (contDiffGroupoid 1 𝓘(ℝ, ℝ × ℝ)).compatible he he'
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h
  have h1 : ContDiffOn ℝ 1 (e.symm ≫ₕ e') (e.symm ≫ₕ e').source := by
    have h2 := h.1
    simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.comp_id, Function.id_comp, Set.preimage_id, Set.range_id, Set.inter_univ] at h2
    exact h2
  exact (h1.differentiableOn one_ne_zero).differentiableAt
    ((e.symm ≫ₕ e').open_source.mem_nhds hp)

/-- The differential of a chart of a surface, when the model plane of the surface and the plane
in which the chart takes its values are identified linearly with other vector spaces: it is the
derivative of the change of charts from the preferred chart. -/
theorem mfderiv_chart_transContinuousLinearEquiv [IsManifold 𝓘(ℝ, ℝ × ℝ) 1 N]
    (ε : (ℝ × ℝ) ≃L[ℝ] E) (ε' : (ℝ × ℝ) ≃L[ℝ] E') {e : OpenPartialHomeomorph N (ℝ × ℝ)}
    (he : e ∈ atlas (ℝ × ℝ) N) {x : N} (hx : x ∈ e.source) :
    mfderiv (𝓘(ℝ, ℝ × ℝ).transContinuousLinearEquiv ε) 𝓘(ℝ, E') (fun y => ε' (e y)) x =
      (ε' : (ℝ × ℝ) →L[ℝ] E').comp
        ((fderiv ℝ ((chartAt (ℝ × ℝ) x).symm ≫ₕ e) (chartAt (ℝ × ℝ) x x)).comp
          (ε.symm : E →L[ℝ] ℝ × ℝ)) := by
  have hsrc : chartAt (ℝ × ℝ) x x ∈ ((chartAt (ℝ × ℝ) x).symm ≫ₕ e).source := by
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      Set.mem_inter_iff, Set.mem_preimage]
    exact ⟨(chartAt (ℝ × ℝ) x).map_source (mem_chart_source _ x),
      by rwa [(chartAt (ℝ × ℝ) x).left_inv (mem_chart_source _ x)]⟩
  have hdiff := differentiableAt_chart_transition (chart_mem_atlas (ℝ × ℝ) x) he hsrc
  have hfun : writtenInExtChartAt (𝓘(ℝ, ℝ × ℝ).transContinuousLinearEquiv ε) 𝓘(ℝ, E') x
      (fun y => ε' (e y)) = ε' ∘ ((chartAt (ℝ × ℝ) x).symm ≫ₕ e) ∘ ε.symm := by
    funext p
    simp [writtenInExtChartAt, chartAt_self_eq]
  have hpt : extChartAt (𝓘(ℝ, ℝ × ℝ).transContinuousLinearEquiv ε) x x =
      ε (chartAt (ℝ × ℝ) x x) := by
    simp
  have hrange : Set.range (𝓘(ℝ, ℝ × ℝ).transContinuousLinearEquiv ε) = Set.univ := by
    rw [ModelWithCorners.transContinuousLinearEquiv_range]
    simp
  have hmd : MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).transContinuousLinearEquiv ε) 𝓘(ℝ, E')
      (fun y => ε' (e y)) x := by
    rw [mdifferentiableAt_iff]
    refine ⟨ε'.continuous.continuousAt.comp (e.continuousAt hx), ?_⟩
    rw [hfun, hpt, hrange, differentiableWithinAt_univ]
    refine ε'.differentiableAt.comp _ (DifferentiableAt.comp _ ?_ ε.symm.differentiableAt)
    rwa [ContinuousLinearEquiv.symm_apply_apply]
  rw [hmd.mfderiv, hfun, hpt, hrange, fderivWithin_univ, ContinuousLinearEquiv.comp_fderiv,
    ContinuousLinearEquiv.comp_right_fderiv, ContinuousLinearEquiv.symm_apply_apply]

end RibbonGraphB
