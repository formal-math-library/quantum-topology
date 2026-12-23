import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.BoundaryCycles
import Canon.Other.Proofs.Lemmas.Manifold.PL.Arrangement
import Canon.Other.Proofs.Lemmas.Manifold.PL.DoubleCover
import Canon.Other.Proofs.Lemmas.Manifold.PL.LinkEuler
import Canon.Other.Proofs.Lemmas.Manifold.PL.ThreeManifoldComplex

/-!
# The boundary triangles of a three-manifold complex and of its subdivisions

The triangles of a single tetrahedron of a three-manifold complex fill its boundary; they form a
closed surface, on which every cycle separates when every mod 2 edge cocycle is a coboundary. In a
subdivision each of them is filled by boundary triangles of the subdivision.
-/

open Set Topology
open Canon.TriangleSurface

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {K K' : Geometry.SimplicialComplex ℝ E} {s t u : Finset E} {x : E}

/-- A point of an open face is on the boundary exactly when the face is a boundary face. -/
theorem mem_plBoundary_iff_isBoundaryFace_topFaces (hK : K.faces.Finite)
    (hX : IsPLManifoldSet 3 K.space) (hs : s ∈ K.faces) (hx : x ∈ openFace s) :
    x ∈ plBoundary 3 K.space ↔ IsBoundaryFace (topFaces hK 3) s := by
  obtain ⟨U, f, hf, hxU⟩ := hX x (openFace_subset_space hs hx)
  exact mem_plBoundary_iff_isBoundaryFace hK hf hs hx hxU

omit [FiniteDimensional ℝ E] in
/-- The boundary triangles are the faces with three vertices that are boundary faces. -/
theorem mem_boundaryTriangles_topFaces (hK : K.faces.Finite) :
    u ∈ boundaryTriangles (topFaces hK 3) ↔
      u ∈ K.faces ∧ u.card = 3 ∧ IsBoundaryFace (topFaces hK 3) u := by
  rw [mem_boundaryTriangles]
  refine ⟨fun h ↦ ⟨?_, h.1, u, h.1, subset_rfl, h.2⟩, fun ⟨_, h3, v, hv, huv, hd⟩ ↦ ?_⟩
  · obtain ⟨q, hq⟩ := Finset.card_pos.1
      (show 0 < ((topFaces hK 3).filter (u ⊆ ·)).card by rw [← degree, h.2]; exact one_pos)
    obtain ⟨hq, huq⟩ := Finset.mem_filter.1 hq
    exact K.down_closed ((mem_topFaces hK).1 hq).1 huq (Finset.card_pos.1 (by omega))
  · obtain rfl := Finset.eq_of_subset_of_card_le huv (by rw [hv, h3])
    exact ⟨h3, hd⟩

/-- A face with a point of its open face on the boundary lies in a boundary triangle. -/
theorem exists_boundaryTriangle_superset (hK : K.faces.Finite) (hX : IsPLManifoldSet 3 K.space)
    (hs : s ∈ K.faces) (hx : x ∈ openFace s) (hxb : x ∈ plBoundary 3 K.space) :
    ∃ u ∈ boundaryTriangles (topFaces hK 3), s ⊆ u := by
  obtain ⟨u, hu, hsu, hd⟩ := (mem_plBoundary_iff_isBoundaryFace_topFaces hK hX hs hx).1 hxb
  exact ⟨u, mem_boundaryTriangles.2 ⟨hu, hd⟩, hsu⟩

/-- A boundary triangle lies in the boundary. -/
theorem convexHull_subset_plBoundary (hK : K.faces.Finite) (hX : IsPLManifoldSet 3 K.space)
    (ht : t ∈ boundaryTriangles (topFaces hK 3)) :
    convexHull ℝ (t : Set E) ⊆ plBoundary 3 K.space := by
  intro y hy
  obtain ⟨htK, -, u, hu, htu, hd⟩ := (mem_boundaryTriangles_topFaces hK).1 ht
  obtain ⟨r, hrt, hr, hyr⟩ := exists_mem_openFace hy
  exact (mem_plBoundary_iff_isBoundaryFace_topFaces hK hX (K.down_closed htK hrt hr) hyr).2
    ⟨u, hu, hrt.trans htu, hd⟩

/-- An edge in the boundary is an edge of the boundary triangles. -/
theorem mem_edges_boundaryTriangles (hK : K.faces.Finite) (hX : IsPLManifoldSet 3 K.space)
    (hs : s ∈ K.faces) (h2 : s.card = 2) (hsb : convexHull ℝ (s : Set E) ⊆ plBoundary 3 K.space) :
    s ∈ edges (boundaryTriangles (topFaces hK 3)) := by
  obtain ⟨y, hy⟩ := openFace_nonempty (K.nonempty_of_mem_faces hs)
  exact mem_edges.2 ⟨h2,
    exists_boundaryTriangle_superset hK hX hs hy (hsb (openFace_subset_convexHull s hy))⟩

/-- The vertices of a three-manifold complex have spheres or discs as links. -/
theorem hasVertexLinks_topFaces (hK : K.faces.Finite) (hX : IsPLManifoldSet 3 K.space) :
    HasVertexLinks (topFaces hK 3) := by
  intro v hv
  obtain ⟨q, hq, hvq⟩ := mem_vertices.1 hv
  have hvK : {v} ∈ K.faces := K.down_closed ((mem_topFaces hK).1 hq).1
    (Finset.singleton_subset_iff.2 hvq) (Finset.singleton_nonempty v)
  obtain ⟨U, f, hf, hvU⟩ := hX v (openFace_subset_space hvK (by rw [openFace_singleton]; rfl))
  obtain ⟨h1, h2⟩ := isSurface_linkTriangles hK hf hvK hvU
  refine ⟨h1, h2, ?_⟩
  have hb := boundary_linkTriangles_nonempty hK hf hvK hvU
  have hχ := eulerChar_linkTriangles hK hf hvK hvU
  simp only [linkTriangles] at hb hχ
  classical
  rw [hχ]
  simp only [hb]

/-- When every edge cocycle of a three-manifold complex is a coboundary, its boundary triangles
form a closed surface which every cycle separates. -/
theorem boundaryTriangles_topFaces_spec (hK : K.faces.Finite) (hX : IsPLManifoldSet 3 K.space)
    (hcob : ∀ c, IsEdgeCocycle K c → ∃ φ : E → ZMod 2,
      ∀ s ∈ K.faces, ∀ a ∈ s, ∀ b ∈ s, c a b = φ a + φ b) :
    IsSurface (boundaryTriangles (topFaces hK 3)) ∧
      boundary (boundaryTriangles (topFaces hK 3)) = ∅ ∧
      IsAcyclic (boundaryTriangles (topFaces hK 3)) := by
  have hQ := isThreeManifoldComplex_topFaces hK hX
  have hlink := hasVertexLinks_topFaces hK hX
  obtain ⟨h1, h2⟩ := isSurface_boundaryTriangles hQ hlink
  refine ⟨h1, h2, isAcyclic_boundaryTriangles hQ hlink fun c hc ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := hcob c fun s hs a ha b hb d hd ↦ by
    obtain ⟨q, hq, hsq⟩ := exists_topFace_superset hK hX hs
    exact hc q hq a (hsq ha) b (hsq hb) d (hsq hd)
  exact ⟨φ, fun q hq a ha b hb ↦ hφ q ((mem_topFaces hK).1 hq).1 a ha b hb⟩

omit [FiniteDimensional ℝ E] [DecidableEq E] in
/-- An open face inside another has at most as many vertices. -/
theorem card_le_of_openFace_subset (hs : AffineIndependent ℝ ((↑) : s → E))
    (h : openFace s ⊆ openFace t) : s.card ≤ t.card :=
  hs.card_le_card_of_subset_affineSpan ((subset_convexHull ℝ _).trans
    ((convexHull_subset_of_openFace_subset h).trans (convexHull_subset_affineSpan _)))

/-- A boundary triangle of a subdivision lies in the open face of one of the complex. -/
theorem IsSubdivision.exists_boundaryTriangle (hsub : IsSubdivision K' K) (hK' : K'.faces.Finite)
    (hK : K.faces.Finite) (hX : IsPLManifoldSet 3 K.space)
    (hu : u ∈ boundaryTriangles (topFaces hK' 3)) :
    ∃ t ∈ boundaryTriangles (topFaces hK 3), openFace u ⊆ openFace t := by
  have hX' : IsPLManifoldSet 3 K'.space := hsub.space_eq ▸ hX
  obtain ⟨huK, hu3, hub⟩ := (mem_boundaryTriangles_topFaces hK').1 hu
  obtain ⟨τ, hτ, hsubτ⟩ := hsub.exists_openFace_subset huK
  obtain ⟨y, hy⟩ := openFace_nonempty (K'.nonempty_of_mem_faces huK)
  have hyb := (mem_plBoundary_iff_isBoundaryFace_topFaces hK' hX' huK hy).2 hub
  rw [hsub.space_eq] at hyb
  obtain ⟨t, ht, hτt⟩ := exists_boundaryTriangle_superset hK hX hτ (hsubτ hy) hyb
  obtain rfl := Finset.eq_of_subset_of_card_le hτt (by
    rw [((mem_boundaryTriangles_topFaces hK).1 ht).2.1, ← hu3]
    exact card_le_of_openFace_subset (K'.indep huK) hsubτ)
  exact ⟨τ, ht, hsubτ⟩

/-- Each face of a subdivision with a point in a boundary triangle lies in a boundary triangle of
the subdivision inside that triangle. -/
theorem IsSubdivision.exists_boundaryTriangle_refining (hsub : IsSubdivision K' K)
    (hK' : K'.faces.Finite) (hK : K.faces.Finite) (hX : IsPLManifoldSet 3 K.space)
    (hs : s ∈ K'.faces) (hx : x ∈ openFace s) (ht : t ∈ boundaryTriangles (topFaces hK 3))
    (hxt : x ∈ convexHull ℝ (t : Set E)) :
    ∃ u ∈ boundaryTriangles (topFaces hK' 3), s ⊆ u ∧ openFace u ⊆ openFace t := by
  have hX' : IsPLManifoldSet 3 K'.space := hsub.space_eq ▸ hX
  obtain ⟨htK, ht3, -⟩ := (mem_boundaryTriangles_topFaces hK).1 ht
  obtain ⟨U, hU, hxU, hstar⟩ := exists_star_nhds hK' hs hx
  obtain ⟨y, hyt, hyU⟩ := exists_mem_openFace_inter hxt hU hxU
  obtain ⟨w, hw, hsw, hyw⟩ := hstar y ⟨hsub.space_eq ▸ openFace_subset_space htK hyt, hyU⟩
  have hyb := convexHull_subset_plBoundary hK hX ht (openFace_subset_convexHull t hyt)
  rw [← hsub.space_eq] at hyb
  obtain ⟨u, hu, hwu⟩ := exists_boundaryTriangle_superset hK' hX' hw hyw hyb
  obtain ⟨τ, hτ, huτ⟩ := hsub.exists_boundaryTriangle hK' hK hX hu
  obtain ⟨hτK, hτ3, -⟩ := (mem_boundaryTriangles_topFaces hK).1 hτ
  have hsubt : t ⊆ τ := face_subset_of_mem htK hτK hyt (convexHull_subset_of_openFace_subset huτ
    (convexHull_mono (Finset.coe_subset.2 hwu) (openFace_subset_convexHull w hyw)))
  obtain rfl := Finset.eq_of_subset_of_card_le hsubt (by rw [hτ3, ht3])
  exact ⟨u, hu, hsw.trans hwu, huτ⟩

end Canon
