/-
The boundary of a surface with an ideal triangulation is the union of the boundary edges.
-/
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Surface.IdealRealization.Boundary
import Canon.Lemmas.Surface.IdealTriangulation

/-!
# The boundary of a triangulated surface

The boundary of a surface is determined by its topology: it is the set of the points without a
neighbourhood homeomorphic to the plane.  An ideal triangulation of a surface charted over the
closed half-plane identifies it with the glued space of its triangles, whose boundary is the
union of the sides glued to no other side.  Hence, whatever the charts of the surface are, its
boundary is the union of the boundary edges of the triangulation.

* `Surface.IdealTriangulation.boundary_eq_iUnion_edgeSet`: the boundary of a triangulated
  surface is the union of the boundary edges.
* `Surface.IdealTriangulation.coe_mem_boundary_iff`,
  `Surface.IdealTriangulation.forall_coe_mem_boundary_iff`: for a triangulation of an open part
  of a surface, a point of that part lies on the boundary of the surface exactly when it lies on
  a boundary edge, and an edge lies in the boundary exactly when it is a boundary edge.
-/

open scoped Manifold

namespace Surface.IdealTriangulation

variable {F E : Type*} {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The boundary of a surface with an ideal triangulation is the union of the boundary edges of
the triangulation, the edges that are a side of a face only once. -/
theorem boundary_eq_iUnion_edgeSet (T : IdealTriangulation S F E) :
    (𝓡∂ 2).boundary S = ⋃ e ∈ {e | T.IsBoundaryEdge e}, T.edgeSet e := by
  have : Fact (SideLeTwo T.side) := ⟨T.side_le_two⟩
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have hR := Surface.boundary_eq_setOf_not_isPlanarAt (𝓡∂ 2) (S := IdealRealization T.side) hE
  rw [IdealRealization.boundary_eq] at hR
  ext s
  rw [Surface.boundary_eq_setOf_not_isPlanarAt (𝓡∂ 2) hE]
  have h1 : IsPlanarAt s ↔ IsPlanarAt (T.toHomeomorph.symm s) :=
    ⟨fun h => h.map T.toHomeomorph.symm.isOpenEmbedding,
      fun h => by simpa using h.map T.toHomeomorph.isOpenEmbedding⟩
  have h2 : ¬ IsPlanarAt (T.toHomeomorph.symm s) ↔
      ∃ (g : F) (x : idealTriangle) (j : Fin 3), IdealRealization.mk T.side g x =
        T.toHomeomorph.symm s ∧ (x : Fin 3 → ℝ) (j + 2) = 0 ∧
          IdealRealization.IsBoundarySide T.side g j := by
    have := Set.ext_iff.1 hR (T.toHomeomorph.symm s)
    exact this.symm
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  rw [h1, h2]
  constructor
  · rintro ⟨g, x, j, hx, hj, hb⟩
    refine ⟨T.side g j, ⟨(g, j), rfl, fun q hq => hb q hq⟩, g, j, x, rfl, hj, ?_⟩
    change T.toHomeomorph (IdealRealization.mk T.side g x) = s
    rw [hx, Homeomorph.apply_symm_apply]
  · rintro ⟨e, ⟨p, hp, huniq⟩, f, k, x, hk, hx, rfl⟩
    refine ⟨f, x, k, (T.toHomeomorph.symm_apply_apply _).symm, hx, fun q hq => ?_⟩
    exact (huniq q (hq.trans hk)).trans (huniq (f, k) hk).symm

/-- For an ideal triangulation of an open part `U` of a surface `S`, a point of `U` lies on the
boundary of `S` exactly when it lies on a boundary edge of the triangulation. -/
theorem coe_mem_boundary_iff {U : TopologicalSpace.Opens S} (T : IdealTriangulation U F E)
    (x : U) :
    (x : S) ∈ (𝓡∂ 2).boundary S ↔ ∃ e, T.IsBoundaryEdge e ∧ x ∈ T.edgeSet e := by
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have h1 : (x : S) ∈ (𝓡∂ 2).boundary S ↔ x ∈ (𝓡∂ 2).boundary U := by
    rw [Surface.boundary_eq_setOf_not_isPlanarAt (𝓡∂ 2) hE,
      Surface.boundary_eq_setOf_not_isPlanarAt (𝓡∂ 2) hE]
    exact not_congr (isPlanarAt_subtype_iff U.isOpen)
  rw [h1, T.boundary_eq_iUnion_edgeSet]
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]

/-- An edge of an ideal triangulation of an open part `U` of a surface `S` lies in the boundary
of `S` exactly when it is a boundary edge. -/
theorem forall_coe_mem_boundary_iff {U : TopologicalSpace.Opens S} (T : IdealTriangulation U F E)
    (e : E) : (∀ x ∈ T.edgeSet e, (x : S) ∈ (𝓡∂ 2).boundary S) ↔ T.IsBoundaryEdge e := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := T.edgeSet_nonempty e
    obtain ⟨e', he', hx'⟩ := (T.coe_mem_boundary_iff x).1 (h x hx)
    by_cases hee : e = e'
    · rwa [hee]
    · exact absurd hx' (Set.disjoint_left.1 (T.edgeSet_disjoint hee) hx)
  · exact fun he x hx => (T.coe_mem_boundary_iff x).2 ⟨e, he, hx⟩

end Surface.IdealTriangulation
