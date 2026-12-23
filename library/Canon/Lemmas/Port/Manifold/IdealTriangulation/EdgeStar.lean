import Canon.Lemmas.Port.Manifold.IdealTriangulation.Count

/-!
# Open faces and edge stars of an ideal triangulation

Each face is cut into three sectors by the segments from its barycentre to its vertices. The open
faces, together with the star of each edge, which is the open edge with the sectors along it, form
an open cover of the surface less the marked points; two stars are disjoint and a star meets an
open face in the sectors along its edge.
-/

noncomputable section

open scoped Topology
open Set

namespace Port

/-- A point of the open triangle lies in the triangle. -/
lemma stdTriangleInterior_subset : stdTriangleInterior ⊆ stdTriangle := fun _ hz =>
  ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩

/-- A point of an open side lies in the triangle. -/
lemma stdTriangleSide_subset (k : Fin 3) : stdTriangleSide k ⊆ stdTriangle := fun z hz => by
  rw [← sidePath_image] at hz
  obtain ⟨s, hs, rfl⟩ := hz
  exact sidePath_mem_stdTriangle k (Ioo_subset_Icc_self hs)

namespace IdealTriangulation

variable {S : MarkedSurface} (T : IdealTriangulation S)

/-- The image of the open face. -/
def openFace (f : Fin T.numFaces) : Set S.carrier := T.face f '' stdTriangleInterior

/-- A point of the open triangle is the only point of any triangle with its image. -/
lemma eq_of_face_eq_interior {f g : Fin T.numFaces} {z w : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ stdTriangle) (hw : w ∈ stdTriangleInterior) (h : T.face f z = T.face g w) :
    f = g ∧ z = w := by
  rcases mem_stdTriangle_cases hz with hi | ⟨k, hk⟩ | ⟨k, rfl⟩
  · have hfg : f = g := by_contra fun hne =>
      disjoint_left.1 (T.face_disjoint hne) ⟨z, hi, rfl⟩ ⟨w, hw, h.symm⟩
    subst hfg
    exact ⟨rfl, T.face_injOn f hi hw h⟩
  · exact (disjoint_left.1 (T.edge_face_disjoint _ g) ((T.face_side f k).mapsTo hk)
      ⟨w, hw, h.symm⟩).elim
  · exact (T.notMem_marked g w hw (h ▸ T.face_vertex_mem_marked f k)).elim

/-- A point of the triangle sent into an open edge lies on a side along this edge. -/
lemma exists_side_of_face_mem_inner {f : Fin T.numFaces} {z : EuclideanSpace ℝ (Fin 2)}
    {i : Fin T.numEdges} (hz : z ∈ stdTriangle) (h : T.face f z ∈ (T.edge i).inner) :
    ∃ k, z ∈ stdTriangleSide k ∧ T.side f k = i := by
  rcases mem_stdTriangle_cases hz with hi | ⟨k, hk⟩ | ⟨k, rfl⟩
  · exact (disjoint_left.1 (T.edge_face_disjoint i f) h ⟨z, hi, rfl⟩).elim
  · refine ⟨k, hk, by_contra fun hne => ?_⟩
    exact disjoint_left.1 (T.edge_disjoint hne) ((T.face_side f k).mapsTo hk) h
  · obtain ⟨t, ht, e⟩ := h
    exact ((T.edge i).notMem_marked t ht (e ▸ T.face_vertex_mem_marked f k)).elim

/-- Every edge is a side of some face. -/
lemma exists_side_eq (i : Fin T.numEdges) :
    ∃ p : Fin T.numFaces × Fin 3, T.side p.1 p.2 = i := by
  rcases (T.edge i).isInterior_or_isBoundary with h | h
  · exact nonempty_of_ncard_ne_zero (s := {p : Fin T.numFaces × Fin 3 | T.side p.1 p.2 = i})
      (by rw [T.ncard_interior i h]; omega)
  · exact nonempty_of_ncard_ne_zero (s := {p : Fin T.numFaces × Fin 3 | T.side p.1 p.2 = i})
      (by rw [T.ncard_boundary i h]; omega)

/-- The points outside the union of the images of all triangles are marked, and every other point
is in an open face or on an open edge. -/
lemma mem_marked_or_exists_face (x : S.carrier) :
    x ∈ S.marked ∨ ∃ f, ∃ z ∈ stdTriangle, T.face f z = x := by
  rcases T.cover x with h | ⟨i, h⟩ | ⟨f, z, hz, rfl⟩
  · exact .inl h
  · obtain ⟨⟨f, k⟩, hp⟩ := T.exists_side_eq i
    obtain ⟨z, hz, rfl⟩ := (T.face_side f k).surjOn (hp ▸ h)
    exact .inr ⟨f, z, stdTriangleSide_subset k hz, rfl⟩
  · exact .inr ⟨f, z, stdTriangleInterior_subset hz, rfl⟩

end IdealTriangulation

end Port

end
