import Canon.Lemmas.Port.Manifold.IdealTriangulation.TriangleSymmetry

/-!
# The open faces of an ideal triangulation

The open faces are connected open sets, and together they are the complement of the skeleton of
marked points and open edges. So they are recovered from the skeleton, as its complementary
components.
-/

noncomputable section

open scoped Manifold ContDiff
open Set Topology

namespace Port

variable {S : MarkedSurface}

namespace IdealTriangulation

variable (T : IdealTriangulation S)

/-- A face map sends exactly the corners to marked points. -/
lemma face_mem_marked_iff {f : Fin T.numFaces} {z : EuclideanPlane} (hz : z ∈ stdTriangle) :
    T.face f z ∈ S.marked ↔ z ∈ range stdTriangleVertex := by
  refine ⟨fun h => ?_, fun ⟨k, hk⟩ => hk ▸ T.face_vertex_mem_marked f k⟩
  rcases mem_stdTriangle_cases hz with hz | ⟨k, hk⟩ | ⟨k, rfl⟩
  · exact absurd h (T.notMem_marked f z hz)
  · obtain ⟨t, ht, e⟩ := (T.face_side f k).mapsTo hk
    exact absurd (e ▸ h) ((T.edge _).notMem_marked t ht)
  · exact ⟨k, rfl⟩

end IdealTriangulation

end Port

end
