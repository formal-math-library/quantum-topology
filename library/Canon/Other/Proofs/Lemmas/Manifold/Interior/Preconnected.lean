import Canon.Other.Proofs.Lemmas.Topology.Flow.Connected
import Mathlib.Analysis.Convex.Topology
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# The interior of a connected manifold with corners

Round each point the interior is the image of a convex set, the interior of the range of the
model in a ball, which reaches that point. So the interior of a connected manifold is connected,
whatever the model with corners.
-/

noncomputable section

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- The interior of a connected manifold is preconnected. -/
theorem isPreconnected_manifold_interior [PreconnectedSpace M] : IsPreconnected (I.interior M) := by
  have hloc : ∀ x : M, ∀ V ∈ 𝓝 x, ∃ N ∈ 𝓝 x, N ⊆ V ∧ (N \ I.boundary M).Nonempty ∧
      IsPreconnected (N \ I.boundary M) := by
    intro x V hV
    set φ := extChartAt I x
    obtain ⟨r, hr, hball⟩ := mem_nhdsWithin_iff.1 (inter_mem (extChartAt_target_mem_nhdsWithin x)
      (by simpa using
        extChartAt_preimage_mem_nhdsWithin (s := univ) (I := I) (by rwa [nhdsWithin_univ])))
    refine ⟨φ.source ∩ φ ⁻¹' ball (φ x) r ∩ V, inter_mem (inter_mem (extChartAt_source_mem_nhds x)
      ((continuousAt_extChartAt x).preimage_mem_nhds (ball_mem_nhds _ hr))) hV,
      inter_subset_right, ?_⟩
    set B := ball (φ x) r ∩ interior (range I)
    have hBsub : B ⊆ φ.target ∩ φ.symm ⁻¹' V := fun y hy => hball ⟨hy.1, interior_subset hy.2⟩
    have hint : ∀ y ∈ φ.source, y ∉ I.boundary M ↔ φ y ∈ interior (range I) := fun y hy => by
      have hys : y ∈ (chartAt H x).source := by simpa [φ] using hy
      rw [← mem_compl_iff, I.compl_boundary]
      exact (I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas H x)
        hys).trans
        ⟨fun h => (chartAt H x).interior_extend_target_subset_interior_range h, fun h =>
          (chartAt H x).mem_interior_extend_target ((chartAt H x).map_source hys) h⟩
    have himage : (φ.source ∩ φ ⁻¹' ball (φ x) r ∩ V) \ I.boundary M = φ.symm '' B := by
      ext y
      constructor
      · rintro ⟨⟨⟨hys, hyb⟩, -⟩, hyi⟩
        exact ⟨φ y, ⟨hyb, (hint y hys).1 hyi⟩, φ.left_inv hys⟩
      · rintro ⟨z, hzB, rfl⟩
        have hz := hBsub hzB
        have hzs := φ.map_target hz.1
        refine ⟨⟨⟨hzs, ?_⟩, hz.2⟩, (hint _ hzs).2 (by rw [φ.right_inv hz.1]; exact hzB.2)⟩
        rw [mem_preimage, φ.right_inv hz.1]; exact hzB.1
    rw [himage]
    obtain ⟨y, hy, hyb⟩ := mem_closure_iff_nhds.1 (I.range_subset_closure_interior
      (extChartAt_target_subset_range x (mem_extChartAt_target x))) _ (ball_mem_nhds (φ x) hr)
    exact ⟨⟨_, y, ⟨hy, hyb⟩, rfl⟩, ((convex_ball _ r).inter I.convex_range.interior).isPreconnected
      |>.image _ ((continuousOn_extChartAt_symm x).mono fun z hz => (hBsub hz).1)⟩
  rw [← I.compl_boundary]
  refine isPreconnected_compl_of_locally (I.isClosed_boundary (n := ∞) (by simp))
    (eq_empty_of_forall_notMem fun x hx => ?_) fun x _ => ?_
  · obtain ⟨N, -, hNV, ⟨y, hy, hy'⟩, -⟩ := hloc x _ (mem_interior_iff_mem_nhds.1 hx)
    exact hy' (hNV hy)
  · obtain ⟨N, hN, -, -, hc⟩ := hloc x univ univ_mem
    exact ⟨N, hN, hc⟩

end Canon
