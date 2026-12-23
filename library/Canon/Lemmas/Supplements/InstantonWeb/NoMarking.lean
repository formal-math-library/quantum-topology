/-
A marked region in which the surface is everything carries no marked connection.
-/
import Canon.InstantonFloer.Webs.BifoldConnection

/-!
# Marking data without a marked connection

The set `w` of marking data is a submanifold of codimension two of the marked region.  If it
contains a neighbourhood of a regular point of that region, it is not, and then no bifold connection
over any atlas is marked by these data.

## Main results

* `Supplements.isEmpty_markedConnection`: there is no marked connection.
-/

open scoped Manifold Topology
open Set InstantonWeb

namespace Supplements

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S U w : Set M}

/-- A neighbourhood of a point is no submanifold of positive codimension. -/
theorem not_hasFlatChartAt_of_mem_nhds {k : ℕ} {m : M} (hk : k < n) (hw : w ∈ 𝓝 m) :
    ¬ TopManifold.HasFlatChartAt n k w m := by
  rintro ⟨Φ, hm, hΦ⟩
  have h1 : Φ '' (Φ.source ∩ w) ∈ 𝓝 (Φ m) :=
    Φ.map_nhds_eq hm ▸ Filter.image_mem_map (Filter.inter_mem (Φ.open_source.mem_nhds hm) hw)
  have h2 : TopManifold.coordPlane n k ∈ 𝓝 (Φ m) :=
    Filter.mem_of_superset h1 (hΦ.subset.trans inter_subset_right)
  have h3 : Filter.Tendsto (fun t : ℝ => Φ m + t • EuclideanSpace.single (⟨k, hk⟩ : Fin n) (1 : ℝ))
      (𝓝[≠] 0) (𝓝 (Φ m)) := by
    have : ContinuousAt
        (fun t : ℝ => Φ m + t • EuclideanSpace.single (⟨k, hk⟩ : Fin n) (1 : ℝ)) 0 := by
      fun_prop
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht, ht0⟩ := ((h3.eventually h2).and self_mem_nhdsWithin).exists
  have h4 := ht ⟨k, hk⟩ le_rfl
  have h5 := mem_of_mem_nhds h2 ⟨k, hk⟩ le_rfl
  simp [h5] at h4
  exact ht0 h4

/-- **No connection is marked if the surface fills a part of the marked region**, over any atlas. -/
theorem isEmpty_markedConnection (A : BifoldAtlas n I M S) {m : M} (hU : m ∈ U \ S)
    (hw : w ∈ 𝓝 m) : IsEmpty (MarkedConnection A U w) := by
  refine ⟨fun c => ?_⟩
  obtain ⟨⟨-, k, hk, h⟩, -⟩ := c.isMarking.2 m ⟨⟨mem_of_mem_nhds hw, hU.1⟩, hU.2⟩
  exact not_hasFlatChartAt_of_mem_nhds (by omega) hw h

end Supplements
