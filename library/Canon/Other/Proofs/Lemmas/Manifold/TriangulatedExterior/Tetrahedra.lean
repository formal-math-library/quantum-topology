import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Surface
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.CycleSide
import Canon.Other.Proofs.Lemmas.Manifold.PL.BoundaryTriangles
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.Realization

/-!
# The tetrahedra of a polyhedral triangulation

When the realisation of a triangulation is a piecewise-linear three-manifold, every face is in a
tetrahedron, the boundary triangles of the complex of tetrahedra fill the boundary, and each edge
on the boundary is in two of them.

## Main results

* `Canon.Triangulation.isBoundaryTriangle_iff`
* `Canon.Triangulation.card_boundary_trianglesAt`
* `Canon.Triangulation.exists_isBoundaryTriangle_of_mem_plBoundary`
-/

open Set Finset
open Canon.TriangleSurface

namespace Canon

namespace Triangulation

variable {M : Type*} [TopologicalSpace M] (T : Triangulation M)
  {s F e : Finset (Fin T.numVertices)}

/-- A face of the geometric complex comes from a face. -/
theorem map_mem_faces_geometricComplex :
    s.map unitVertex ∈ T.geometricComplex.faces ↔ s ∈ T.complex.faces :=
  ⟨fun ⟨_, hu, e⟩ ↦ Finset.map_injective _ e ▸ hu, fun h ↦ ⟨s, h, rfl⟩⟩

/-- The tetrahedra are the faces with four vertices. -/
theorem mem_tets : s ∈ T.tetraComplex.tets ↔ s ∈ T.complex.faces ∧ s.card = 4 := by
  classical
  simp [tetraComplex, simplicesOfDim]

open scoped Classical in
/-- The largest faces of the geometric complex are the tetrahedra on the unit vectors. -/
theorem topFaces_geometricComplex :
    topFaces T.finite_faces_geometricComplex 3 = T.tetraComplex.tets.image (·.map unitVertex) := by
  ext q
  rw [mem_topFaces, Finset.mem_image, T.mem_faces_geometricComplex]
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, hc⟩
    exact ⟨u, T.mem_tets.2 ⟨hu, by simpa using hc⟩, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨hu, hc⟩ := T.mem_tets.1 hu
    exact ⟨⟨u, hu, rfl⟩, by simp [hc]⟩

open scoped Classical in
/-- The tetrahedra at a face, counted in the geometric complex. -/
theorem degree_topFaces_map :
    degree (topFaces T.finite_faces_geometricComplex 3) (s.map unitVertex) =
      (T.tetraComplex.tetsAt s).card := by
  rw [degree, T.topFaces_geometricComplex, Finset.filter_image,
    Finset.card_image_of_injective _ (Finset.map_injective _)]
  simp [TetraComplex.tetsAt]

variable {T}

/-- Every face of a polyhedral triangulation is in a tetrahedron. -/
theorem exists_tet_superset (hX : IsPLManifoldSet 3 T.geometricComplex.space)
    (hs : s ∈ T.complex.faces) : ∃ t ∈ T.tetraComplex.tets, s ⊆ t := by
  classical
  obtain ⟨q, hq, hsq⟩ := exists_topFace_superset T.finite_faces_geometricComplex hX
    (T.map_mem_faces_geometricComplex.2 hs)
  rw [T.topFaces_geometricComplex, Finset.mem_image] at hq
  obtain ⟨t, ht, rfl⟩ := hq
  exact ⟨t, ht, Finset.map_subset_map.1 hsq⟩

/-- A face of a tetrahedron is a face. -/
theorem mem_faces_of_subset_tet {t : Finset (Fin T.numVertices)} (ht : t ∈ T.tetraComplex.tets)
    (hst : s ⊆ t) (hne : s.Nonempty) : s ∈ T.complex.faces :=
  (T.complex.isRelLowerSet_faces ((T.mem_tets).1 ht).1).2 hst hne

/-- A face has four vertices or fewer. -/
theorem card_le_four (hX : IsPLManifoldSet 3 T.geometricComplex.space)
    (hs : s ∈ T.complex.faces) : s.card ≤ 4 := by
  obtain ⟨t, ht, hst⟩ := exists_tet_superset hX hs
  exact (T.mem_tets.1 ht).2 ▸ Finset.card_le_card hst

/-- The triangles are the faces with three vertices. -/
theorem mem_triangles_iff (hX : IsPLManifoldSet 3 T.geometricComplex.space) :
    F ∈ T.tetraComplex.triangles ↔ F ∈ T.complex.faces ∧ F.card = 3 := by
  rw [TetraComplex.mem_triangles]
  refine ⟨fun ⟨t, ht, hFt, hF⟩ ↦ ⟨mem_faces_of_subset_tet ht hFt
    (Finset.card_pos.1 (by omega)), hF⟩, fun ⟨hF, hF₃⟩ ↦ ?_⟩
  obtain ⟨t, ht, hFt⟩ := exists_tet_superset hX hF
  exact ⟨t, ht, hFt, hF₃⟩

/-- The edges are the faces with two vertices. -/
theorem mem_edges_iff (hX : IsPLManifoldSet 3 T.geometricComplex.space) :
    e ∈ T.tetraComplex.edges ↔ e ∈ T.complex.faces ∧ e.card = 2 := by
  rw [TetraComplex.mem_edges]
  refine ⟨fun ⟨t, ht, het, he⟩ ↦ ⟨mem_faces_of_subset_tet ht het
    (Finset.card_pos.1 (by omega)), he⟩, fun ⟨he, he₂⟩ ↦ ?_⟩
  obtain ⟨t, ht, het⟩ := exists_tet_superset hX he
  exact ⟨t, ht, het, he₂⟩

open scoped Classical in
variable (T) in
/-- The boundary triangles of the complex of tetrahedra are those of the geometric complex. -/
theorem isBoundaryTriangle_iff :
    T.tetraComplex.IsBoundaryTriangle F ↔
      F.map unitVertex ∈ boundaryTriangles (topFaces T.finite_faces_geometricComplex 3) := by
  rw [TetraComplex.IsBoundaryTriangle, mem_boundaryTriangles, T.degree_topFaces_map,
    Finset.card_map, TetraComplex.mem_triangles]
  refine ⟨fun ⟨⟨_, _, _, h⟩, h₁⟩ ↦ ⟨h, h₁⟩, fun ⟨h, h₁⟩ ↦ ⟨?_, h₁⟩⟩
  obtain ⟨t, ht⟩ := Finset.card_pos.1 (show 0 < (T.tetraComplex.tetsAt F).card by omega)
  obtain ⟨ht, hFt⟩ := Finset.mem_filter.1 ht
  exact ⟨t, ht, hFt, h⟩

open scoped Classical in
variable (T) in
/-- A boundary triangle of the geometric complex comes from one of the complex of tetrahedra. -/
theorem exists_of_mem_boundaryTriangles {u : Finset (Fin T.numVertices → ℝ)}
    (hu : u ∈ boundaryTriangles (topFaces T.finite_faces_geometricComplex 3)) :
    ∃ F, T.tetraComplex.IsBoundaryTriangle F ∧ F.map unitVertex = u := by
  obtain ⟨huK, -⟩ := (mem_boundaryTriangles_topFaces T.finite_faces_geometricComplex).1 hu
  obtain ⟨F, -, rfl⟩ := T.mem_faces_geometricComplex.1 huK
  exact ⟨F, T.isBoundaryTriangle_iff.2 hu, rfl⟩

/-- A closed boundary triangle lies in the boundary. -/
theorem closedSimplex_subset_plBoundary (hX : IsPLManifoldSet 3 T.geometricComplex.space)
    (hF : T.tetraComplex.IsBoundaryTriangle F) :
    closedSimplex F ⊆ plBoundary 3 T.geometricComplex.space := by
  classical
  rw [← convexHull_map_unitVertex]
  exact convexHull_subset_plBoundary T.finite_faces_geometricComplex hX
    (T.isBoundaryTriangle_iff.1 hF)

/-- A face with a boundary point in its open face is on a boundary triangle. -/
theorem exists_isBoundaryTriangle_superset (hX : IsPLManifoldSet 3 T.geometricComplex.space)
    (hs : s ∈ T.complex.faces) {x : Fin T.numVertices → ℝ}
    (hx : x ∈ openFace (s.map unitVertex)) (hxb : x ∈ plBoundary 3 T.geometricComplex.space) :
    ∃ F, T.tetraComplex.IsBoundaryTriangle F ∧ s ⊆ F := by
  classical
  obtain ⟨u, hu, hsu⟩ := exists_boundaryTriangle_superset T.finite_faces_geometricComplex hX
    (T.map_mem_faces_geometricComplex.2 hs) hx hxb
  obtain ⟨F, hF, rfl⟩ := T.exists_of_mem_boundaryTriangles hu
  exact ⟨F, hF, Finset.map_subset_map.1 hsu⟩

/-- The closed boundary triangles fill the boundary. -/
theorem exists_isBoundaryTriangle_of_mem_plBoundary
    (hX : IsPLManifoldSet 3 T.geometricComplex.space) {x : Fin T.numVertices → ℝ}
    (hx : x ∈ plBoundary 3 T.geometricComplex.space) :
    ∃ F, T.tetraComplex.IsBoundaryTriangle F ∧ x ∈ closedSimplex F := by
  obtain ⟨_, ⟨s, hs, rfl⟩, hxs⟩ := exists_face_mem_openFace T.geometricComplex hx.1
  obtain ⟨F, hF, hsF⟩ := exists_isBoundaryTriangle_superset hX hs hxs hx
  exact ⟨F, hF, convexHull_map_unitVertex F ▸ convexHull_mono
    (Finset.coe_subset.2 (Finset.map_subset_map.2 hsF)) (openFace_subset_convexHull _ hxs)⟩

/-- An edge on the boundary is in two boundary triangles. -/
theorem card_boundary_trianglesAt (hX : IsPLManifoldSet 3 T.geometricComplex.space)
    (he₂ : e.card = 2) (he : T.tetraComplex.IsBoundaryEdge e) :
    {F ∈ T.tetraComplex.trianglesAt e | (T.tetraComplex.tetsAt F).card = 1}.card = 2 := by
  classical
  have hK := T.finite_faces_geometricComplex
  obtain ⟨h₁, h₂⟩ := isSurface_boundaryTriangles (isThreeManifoldComplex_topFaces hK hX)
    (hasVertexLinks_topFaces hK hX)
  obtain ⟨F₀, hF₀, hb₀⟩ := he
  have heF := (Finset.mem_filter.1 hF₀).2
  have hedge : e.map unitVertex ∈ edges (boundaryTriangles (topFaces hK 3)) :=
    TriangleSurface.mem_edges.2 ⟨by simp [he₂], _, T.isBoundaryTriangle_iff.1 hb₀,
      Finset.map_subset_map.2 heF⟩
  rw [← degree_eq_two_of_closed h₁ h₂ hedge, degree]
  refine (Finset.card_map ⟨(·.map unitVertex), Finset.map_injective _⟩).symm.trans
    (congrArg Finset.card (Finset.ext fun u ↦ ?_))
  simp only [Finset.mem_map, Finset.mem_filter, Function.Embedding.coeFn_mk,
    TetraComplex.trianglesAt]
  constructor
  · rintro ⟨F, ⟨⟨hF, heF⟩, hF₁⟩, rfl⟩
    exact ⟨T.isBoundaryTriangle_iff.1 ⟨hF, hF₁⟩, Finset.map_subset_map.2 heF⟩
  · rintro ⟨hu, heu⟩
    obtain ⟨F, hF, rfl⟩ := T.exists_of_mem_boundaryTriangles hu
    exact ⟨F, ⟨⟨hF.1, Finset.map_subset_map.1 heu⟩, hF.2⟩, rfl⟩

end Triangulation

end Canon
