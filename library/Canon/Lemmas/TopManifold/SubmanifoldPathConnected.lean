/-
Proper submanifolds are locally path connected.
-/
import Canon.Lemmas.TopManifold.SubmanifoldBoundary
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Proper submanifolds are locally path connected

A proper `k`-dimensional submanifold `S` of an `n`-manifold, in the sense of
`TopManifold.IsProperSubmanifold`, is covered by charts of the subspace `S` with values in `ℝᵏ` or
in the closed half-space of `ℝᵏ` (`HasFlatChartAt.exists_chart_subtype`,
`HasBoundaryChartAt.exists_chart_subtype`). Both models are locally path connected, and a path
connected neighbourhood in the model is carried back by the chart, so `S` is locally path
connected (`IsProperSubmanifold.locallyPathConnectedSpace`).
-/

open Set Topology

namespace TopManifold

/-- If a point `x` lies in the source of an open partial homeomorphism to a locally path connected
space, then every neighbourhood of `x` contains a path connected neighbourhood of `x`. -/
theorem exists_isPathConnected_subset_of_mem_source {X H : Type*} [TopologicalSpace X]
    [TopologicalSpace H] [LocallyPathConnectedSpace H] (e : OpenPartialHomeomorph X H) {x : X}
    (hx : x ∈ e.source) {s : Set X} (hs : s ∈ 𝓝 x) :
    ∃ t ∈ 𝓝 x, IsPathConnected t ∧ t ⊆ s := by
  have ht : s ∩ e.source ∈ 𝓝 x := Filter.inter_mem hs (e.open_source.mem_nhds hx)
  have hsub : pathComponentIn (e '' (s ∩ e.source)) (e x) ⊆ e.target :=
    pathComponentIn_subset.trans ((image_mono inter_subset_right).trans e.image_source_subset)
  refine ⟨e.symm '' pathComponentIn (e '' (s ∩ e.source)) (e x), ?_, ?_, ?_⟩
  · have h1 : e.symm '' pathComponentIn (e '' (s ∩ e.source)) (e x) ∈ 𝓝 (e.symm (e x)) :=
      e.symm.image_mem_nhds (e.map_source hx)
        (pathComponentIn_mem_nhds (e.image_mem_nhds hx ht))
    rwa [e.left_inv hx] at h1
  · exact (isPathConnected_pathComponentIn (mem_image_of_mem e (mem_of_mem_nhds ht))).image'
      (e.continuousOn_symm.mono hsub)
  · exact ((image_mono pathComponentIn_subset).trans
      (PartialEquiv.symm_image_image_of_subset_source _ inter_subset_right).subset).trans
      inter_subset_left

variable {M : Type*} [TopologicalSpace M]

/-- A proper submanifold of positive dimension, with the subspace topology, is locally path
connected: it is covered by charts with values in `ℝᵏ` or in the closed half-space of `ℝᵏ`. -/
theorem IsProperSubmanifold.locallyPathConnectedSpace {n k : ℕ} [NeZero n] [NeZero k] {S : Set M}
    (h : IsProperSubmanifold n k S) : LocallyPathConnectedSpace ↥S := by
  refine ⟨fun x => ⟨fun s => ⟨fun hs => ?_, fun ⟨u, hu⟩ => Filter.mem_of_superset hu.1.1 hu.2⟩⟩⟩
  rcases h.2.2 x.1 x.2 with hα | hβ
  · obtain ⟨ψ, hψ⟩ := hα.exists_chart_subtype h.1 x.2
    obtain ⟨t, ht, hpc, hts⟩ := exists_isPathConnected_subset_of_mem_source ψ hψ hs
    exact ⟨t, ⟨ht, hpc⟩, hts⟩
  · obtain ⟨ψ, hψ, -⟩ := hβ.exists_chart_subtype h.1 x.2
    obtain ⟨t, ht, hpc, hts⟩ := exists_isPathConnected_subset_of_mem_source ψ hψ hs
    exact ⟨t, ⟨ht, hpc⟩, hts⟩

end TopManifold
