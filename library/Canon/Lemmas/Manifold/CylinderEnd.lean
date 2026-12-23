/-
The two ends of a cylinder over a manifold without boundary.
-/
import Canon.Lemmas.Manifold.ChartTransport
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# The ends of a cylinder `N × [0, 1]`

For a manifold `N` without boundary the cylinder `N × [0, 1]` is a manifold with boundary
`N × {0, 1}`.  A diffeomorphism `a : M → N` followed by the inclusion of `N` at one end,
`x ↦ (a x, t)` with `t = 0` or `t = 1`, is a smooth embedding of `M` in the cylinder.

## Main results

* `Manifold.extChartAt_unitInterval_end`: the preferred chart of `[0, 1]` at an end point sends
  it to `0`.
* `Manifold.isSmoothEmbedding_prodMk_end`: the embedding `x ↦ (a x, t)`.
* `Manifold.boundary_prod_unitInterval`: the boundary of the cylinder is `N × {0, 1}`.
* `Manifold.range_prodMk_level`: the image of the copy of `M` at the level `t` is `N × {t}`;
  in particular those of the two end embeddings are `N × {0}` and `N × {1}`.
-/

open Set
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold

/-- The preferred chart of the unit interval at an end point sends that point to `0`. -/
theorem extChartAt_unitInterval_end {t : I} (ht : t = 0 ∨ t = 1) : extChartAt (𝓡∂ 1) t t = 0 := by
  rcases ht with rfl | rfl
  · have hc : chartAt (EuclideanHalfSpace 1) (0 : I) = IccLeftChart 0 1 :=
      Icc_chartedSpaceChartAt_of_le_top (by norm_num)
    simp only [extChartAt, hc]
    exact IccLeftChart_extend_bot
  · have hc : chartAt (EuclideanHalfSpace 1) (1 : I) = IccRightChart 0 1 :=
      Icc_chartedSpaceChartAt_of_top_le (by norm_num)
    simp only [extChartAt, hc]
    exact IccRightChart_extend_top

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M] [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N]

/-- A diffeomorphism `a : M → N` followed by the inclusion of `N` at an end of the cylinder
`N × [0, 1]` is a smooth embedding: in the chart of `M` transported from `N` by `a` and the
product chart of the cylinder it is `u ↦ (u, 0)`. -/
theorem isSmoothEmbedding_prodMk_end (a : M ≃ₘ^∞⟮J, J⟯ N) {t : I} (ht : t = 0 ∨ t = 1) :
    IsSmoothEmbedding J (J.prod (𝓡∂ 1)) ∞ fun x : M => (a x, t) := by
  refine ⟨IsImmersionOfComplement.isImmersion (F := EuclideanSpace ℝ (Fin 1)) fun x => ?_,
    (isEmbedding_prodMkLeft t).comp a.toHomeomorph.isEmbedding⟩
  refine IsImmersionAtOfComplement.mk_of_continuousAt
    (a.continuous.prodMk continuous_const).continuousAt (ContinuousLinearEquiv.refl ℝ _)
    (chartMap a.symm.toHomeomorph (chartAt H (a x))) (chartAt (ModelProd H _) (a x, t))
    (by simpa using ⟨a x, mem_chart_source H (a x), a.symm_apply_apply x⟩)
    (mem_chart_source _ _)
    (chartMap_mem_maximalAtlas a.symm le_rfl (IsManifold.chart_mem_maximalAtlas _))
    (IsManifold.chart_mem_maximalAtlas _) fun u hu => ?_
  have hu' : u ∈ (extChartAt J (a x)).target := by simpa [chartMap] using hu
  have h1 : extChartAt J (a x) ((extChartAt J (a x)).symm u) = u :=
    (extChartAt J (a x)).right_inv hu'
  show extChartAt (J.prod (𝓡∂ 1)) (a x, t)
    (a (a.symm ((extChartAt J (a x)).symm u)), t) = (u, 0)
  rw [a.apply_symm_apply, extChartAt_prod]
  exact Prod.ext h1 (extChartAt_unitInterval_end ht)

omit [IsManifold J ∞ N] in
/-- The boundary of the cylinder over a manifold without boundary consists of its two ends. -/
theorem boundary_prod_unitInterval [J.Boundaryless] :
    (J.prod (𝓡∂ 1)).boundary (N × I) = univ ×ˢ {0, 1} :=
  boundary_product J

omit [IsManifold J ∞ M] [IsManifold J ∞ N] in
/-- The image of the embedding `x ↦ (a x, t)` is the level `N × {t}` of the cylinder. -/
theorem range_prodMk_level (a : M ≃ₘ^∞⟮J, J⟯ N) (t : I) :
    (range fun x : M => (a x, t)) = univ ×ˢ {t} := by
  ext ⟨y, s⟩
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨mem_univ _, (congrArg Prod.snd hx).symm⟩
  · rintro ⟨-, hs⟩
    exact ⟨a.symm y, Prod.ext (a.apply_symm_apply y) (hs : s = t).symm⟩

end Manifold
