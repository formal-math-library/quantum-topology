import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.IdealArc
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.FlipRegion

/-!
# Every boundary circle of a triangulated surface has a marked point

A point of the boundary is marked or on an edge, and that edge runs in the boundary to a marked
point.

## Main results

* `Canon.IdealTriangulation.exists_marked_mem_boundary`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.IdealTriangulation

variable {S : MarkedSurface}

/-- Every boundary circle of an ideally triangulated surface has a marked point. -/
theorem exists_marked_mem_boundary (T : IdealTriangulation S) {x : S.carrier}
    (hx : x ∈ S.boundary) : ∃ p ∈ S.marked, p ∈ connectedComponentIn S.boundary x := by
  rcases T.cover x with h | ⟨i, hi⟩ | ⟨f, z, hz, rfl⟩
  · exact ⟨x, h, mem_connectedComponentIn hx⟩
  · have hb : (T.edge i).IsBoundary := (T.edge i).isInterior_or_isBoundary.resolve_left fun h =>
      (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left (h hi) hx
    have hsub : T.edge i '' Icc 0 1 ⊆ S.boundary := by
      rw [← closure_Ioo zero_ne_one]
      refine ((T.edge i).continuousOn.mono ?_).image_closure.trans
        (closure_minimal hb ((𝓡∂ 2).isClosed_boundary (n := 1) one_ne_zero))
      rw [closure_Ioo zero_ne_one]
    exact ⟨_, (T.edge i).zero_mem,
      (isPreconnected_Icc.image _ (T.edge i).continuousOn).subset_connectedComponentIn
        (image_mono Ioo_subset_Icc_self hi) hsub
          (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one))⟩
  · exact absurd hx
      ((𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left
        (T.isInteriorPoint_of_mem_openFace ⟨z, hz, rfl⟩))

end Canon.IdealTriangulation

end
