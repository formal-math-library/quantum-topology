/-
Near a point of the boundary of a manifold the interior is connected.
-/
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# The interior of a manifold near its boundary

In a chart the interior of a manifold is an open part of the interior of the range of the model,
which is convex.  So every point, also one of the boundary, has small neighbourhoods whose interior
points lie in a connected set of interior points nearby.

## Main result

* `Manifold.exists_nhds_isPreconnected_interior`
-/

open scoped Manifold ContDiff Topology
open Metric Set

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]

/-- Every point has a neighbourhood whose interior points lie in a connected set of interior points,
inside any given neighbourhood. -/
theorem exists_nhds_isPreconnected_interior {x : S} {O : Set S} (hO : O ∈ 𝓝 x) :
    ∃ W ∈ 𝓝 x, ∃ s, IsPreconnected s ∧ s ⊆ O ∩ (I.boundary S)ᶜ ∧ (I.boundary S)ᶜ ∩ W ⊆ s := by
  have hO' := extChartAt_preimage_mem_nhdsWithin (I := I) (nhdsWithin_univ x ▸ hO : O ∈ 𝓝[univ] x)
  rw [preimage_univ, univ_inter] at hO'
  have hV : (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' O ∈ 𝓝[range I] extChartAt I x x :=
    Filter.inter_mem (extChartAt_target_mem_nhdsWithin x) hO'
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhdsWithin_iff.1 hV
  have hint : ∀ y ∈ (extChartAt I x).source,
      y ∉ I.boundary S ↔ extChartAt I x y ∈ interior (range I) := by
    intro y hy
    rw [← ModelWithCorners.compl_interior, notMem_compl_iff]
    have hy' : y ∈ (chartAt H x).source := extChartAt_source I x ▸ hy
    refine (I.isInteriorPoint_iff_of_mem_atlas one_ne_zero (chart_mem_atlas H x) hy').trans
      ⟨fun h => OpenPartialHomeomorph.interior_extend_target_subset_interior_range _ h, fun h => ?_⟩
    exact (chartAt H x).mem_interior_extend_target ((chartAt H x).map_source hy') h
  refine ⟨(extChartAt I x).source ∩ extChartAt I x ⁻¹' ball (extChartAt I x x) ε, ?_,
    (extChartAt I x).symm '' (ball (extChartAt I x x) ε ∩ interior (range I)), ?_, ?_, ?_⟩
  · exact Filter.inter_mem (extChartAt_source_mem_nhds x)
      ((continuousAt_extChartAt x).preimage_mem_nhds (ball_mem_nhds _ hε))
  · refine (((convex_ball _ ε).inter I.convex_range.interior).isPreconnected).image _ ?_
    exact (continuousOn_extChartAt_symm x).mono fun z hz => (hb ⟨hz.1, interior_subset hz.2⟩).1
  · rintro _ ⟨z, hz, rfl⟩
    have h := hb ⟨hz.1, interior_subset hz.2⟩
    refine ⟨h.2, (hint _ ((extChartAt I x).map_target h.1)).2 ?_⟩
    rw [(extChartAt I x).right_inv h.1]
    exact hz.2
  · rintro y ⟨hy, hys, hyb⟩
    exact ⟨extChartAt I x y, ⟨hyb, (hint y hys).1 hy⟩, (extChartAt I x).left_inv hys⟩

end Manifold
