/-
The circles of one family of a balanced diagram are pairwise disjoint.
-/
import Canon.Lemmas.Bordism.FlowLine
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Sutured.Diagram

/-!
# The circles of a balanced diagram

The lower circles of a balanced diagram are where trajectories from different zeros of index one
meet the surface, so two of them are disjoint because trajectories through one point agree; the
upper circles likewise.  Hence each family is a family of embedded closed curves.

## Main results

* `Sutured.BalancedDiagram.lower_pairwise_disjoint`,
  `Sutured.BalancedDiagram.upper_pairwise_disjoint`: the circles of a family are disjoint.
* `Sutured.BalancedDiagram.isCurveFamily_lower`, `Sutured.BalancedDiagram.isCurveFamily_upper`:
  the two families are curve families.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

namespace Sutured.BalancedDiagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- Two integral curves of a smooth field on `[0, ∞)` with the same starting point agree; they
may run in the boundary. -/
theorem eqOn_Ici_of_isMIntegralCurveOn [T2Space M] {v : ∀ q : M, TangentSpace (𝓡∂ 3) q}
    (hv : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ fun q => (⟨q, v q⟩ : TangentBundle (𝓡∂ 3) M))
    {c c' : ℝ → M} (hc : IsMIntegralCurveOn c v (Ici 0)) (hc' : IsMIntegralCurveOn c' v (Ici 0))
    (h : c 0 = c' 0) : EqOn c c' (Ici 0) := by
  have : IsManifold (𝓡∂ 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  intro t ht
  exact Manifold.eqOn_Icc_of_isMIntegralCurveOn (hc.mono Icc_subset_Ici_self)
    (hc'.mono Icc_subset_Ici_self) (fun s _ => hv.contMDiffAt.of_le (by simp)) h
    (right_mem_Icc.2 ht)

/-- Two integral curves of a smooth field on `(-∞, 0]` with the same end point agree; they may
run in the boundary. -/
theorem eqOn_Iic_of_isMIntegralCurveOn [T2Space M] {v : ∀ q : M, TangentSpace (𝓡∂ 3) q}
    (hv : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ fun q => (⟨q, v q⟩ : TangentBundle (𝓡∂ 3) M))
    {c c' : ℝ → M} (hc : IsMIntegralCurveOn c v (Iic 0)) (hc' : IsMIntegralCurveOn c' v (Iic 0))
    (h : c 0 = c' 0) : EqOn c c' (Iic 0) := by
  have hneg : ∀ {g : ℝ → M}, IsMIntegralCurveOn g v (Iic 0) →
      IsMIntegralCurveOn (g ∘ fun t => t * (-1)) ((-1 : ℝ) • v) (Ici 0) := fun hg =>
    (hg.comp_mul (-1)).mono fun t (ht : (0 : ℝ) ≤ t) => by simpa using ht
  have hv' : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      fun q => (⟨q, ((-1 : ℝ) • v) q⟩ : TangentBundle (𝓡∂ 3) M) :=
    hv.const_smul_section
  intro t (ht : t ≤ 0)
  simpa using eqOn_Ici_of_isMIntegralCurveOn hv' (hneg hc) (hneg hc') (by simpa using h)
    (show (-t : ℝ) ∈ Ici 0 from neg_nonneg.2 ht)

variable [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} (D : BalancedDiagram γ)

/-- Distinct lower circles of a balanced diagram are disjoint. -/
theorem lower_pairwise_disjoint :
    Pairwise fun i j => Disjoint (range (D.lower i)) (range (D.lower j)) := by
  intro i j hij
  refine disjoint_left.2 fun x hi hj => hij (D.isGradientLike.2.2.1.1 ?_)
  obtain ⟨-, c, hc, hc0, hci⟩ := (D.range_lower i).subset (mem_image_of_mem D.inclusion hi)
  obtain ⟨-, c', hc', hc0', hcj⟩ := (D.range_lower j).subset (mem_image_of_mem D.inclusion hj)
  refine tendsto_nhds_unique hci (hcj.congr' ?_)
  filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
  exact eqOn_Iic_of_isMIntegralCurveOn D.isGradientLike.1 hc' hc (hc0'.trans hc0.symm) ht

/-- Distinct upper circles of a balanced diagram are disjoint. -/
theorem upper_pairwise_disjoint :
    Pairwise fun i j => Disjoint (range (D.upper i)) (range (D.upper j)) := by
  intro i j hij
  refine disjoint_left.2 fun x hi hj => hij (D.isGradientLike.2.2.1.2.1 ?_)
  obtain ⟨-, c, hc, hc0, hci⟩ := (D.range_upper i).subset (mem_image_of_mem D.inclusion hi)
  obtain ⟨-, c', hc', hc0', hcj⟩ := (D.range_upper j).subset (mem_image_of_mem D.inclusion hj)
  refine tendsto_nhds_unique hci (hcj.congr' ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact eqOn_Ici_of_isMIntegralCurveOn D.isGradientLike.1 hc' hc (hc0'.trans hc0.symm) ht

/-- The lower circles of a balanced diagram are a family of embedded closed curves. -/
theorem isCurveFamily_lower : HeegaardFloer.CurveFamily.IsCurveFamily D.lower :=
  FloerAnalysis.Diag.isCurveFamily_of_isSmoothEmbedding D.lower_isSmoothEmbedding
    D.lower_pairwise_disjoint

/-- The upper circles of a balanced diagram are a family of embedded closed curves. -/
theorem isCurveFamily_upper : HeegaardFloer.CurveFamily.IsCurveFamily D.upper :=
  FloerAnalysis.Diag.isCurveFamily_of_isSmoothEmbedding D.upper_isSmoothEmbedding
    D.upper_pairwise_disjoint

end Sutured.BalancedDiagram
