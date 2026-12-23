import Canon.Other.Proofs.Lemmas.Manifold.PL.BoundaryTriangles
import Canon.Other.Proofs.Lemmas.Manifold.PL.LevelEuler

/-!
# Unions of cells of a complex

A part of the space of a finite complex which holds each closed face whose open face it meets is
the space of a subcomplex; its Euler characteristic is the alternating count of the faces in it,
which is additive. Such are the boundary of a polyhedral manifold, the open and closed pieces of
one of them, and those of a subdivision. Sliding along a level is not changed by passing to a
subcomplex.
-/

open Set Topology Geometry

namespace Canon

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {K L : SimplicialComplex ℝ E} {A B : Set E}

/-- A part of the space which holds each closed face whose open face it meets. -/
structure IsCellUnion (K : SimplicialComplex ℝ E) (A : Set E) : Prop where
  subset : A ⊆ K.space
  convexHull_subset : ∀ s ∈ K.faces, (openFace s ∩ A).Nonempty → convexHull ℝ (s : Set E) ⊆ A

open Classical in
/-- The alternating count of the faces which lie in a set. -/
noncomputable def cellEulerSum (hK : K.faces.Finite) (A : Set E) : ℤ :=
  ∑ s ∈ hK.toFinset.filter (fun s : Finset E ↦ convexHull ℝ (s : Set E) ⊆ A), (-1) ^ (s.card - 1)

namespace IsCellUnion

/-- An open face meeting a union of cells lies in it. -/
theorem openFace_subset (h : IsCellUnion K A) {s : Finset E} (hs : s ∈ K.faces) {y : E}
    (hy : y ∈ openFace s) (hyA : y ∈ A) : openFace s ⊆ A :=
  (openFace_subset_convexHull s).trans (h.convexHull_subset s hs ⟨y, hy, hyA⟩)

/-- A union of cells of a finite complex is compact. -/
theorem isCompact (h : IsCellUnion K A) (hK : K.faces.Finite) : IsCompact A := by
  obtain ⟨L, hL, rfl, -⟩ := exists_subcomplex_space hK h.subset h.convexHull_subset
  exact hL.isCompact_biUnion fun s _ ↦ s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)

/-- A union of cells has the count of its faces as Euler characteristic. -/
theorem hasPLEulerChar (h : IsCellUnion K A) (hK : K.faces.Finite) :
    HasPLEulerChar A (cellEulerSum hK A) := by
  classical
  obtain ⟨L, hL, hspace, hfaces⟩ := exists_subcomplex_space hK h.subset h.convexHull_subset
  refine ⟨L, hL, hspace, Finset.sum_congr ?_ fun _ _ ↦ rfl⟩
  ext s
  simp [hfaces]

/-- Unions of cells are closed under unions. -/
theorem union (hA : IsCellUnion K A) (hB : IsCellUnion K B) : IsCellUnion K (A ∪ B) :=
  ⟨union_subset hA.subset hB.subset, fun s hs ⟨y, hy, h⟩ ↦ h.elim
    (fun h ↦ (hA.convexHull_subset s hs ⟨y, hy, h⟩).trans subset_union_left)
    fun h ↦ (hB.convexHull_subset s hs ⟨y, hy, h⟩).trans subset_union_right⟩

/-- Unions of cells are closed under intersections. -/
theorem inter (hA : IsCellUnion K A) (hB : IsCellUnion K B) : IsCellUnion K (A ∩ B) :=
  ⟨inter_subset_left.trans hA.subset, fun s hs ⟨y, hy, hyA, hyB⟩ ↦ subset_inter
    (hA.convexHull_subset s hs ⟨y, hy, hyA⟩) (hB.convexHull_subset s hs ⟨y, hy, hyB⟩)⟩

/-- The count of the faces is additive. -/
theorem cellEulerSum_union_add_inter (hA : IsCellUnion K A) (hB : IsCellUnion K B)
    (hK : K.faces.Finite) :
    cellEulerSum hK (A ∪ B) + cellEulerSum hK (A ∩ B) = cellEulerSum hK A + cellEulerSum hK B := by
  classical
  simp only [cellEulerSum]
  rw [← Finset.sum_union_inter
    (s₁ := hK.toFinset.filter fun s : Finset E ↦ convexHull ℝ (s : Set E) ⊆ A)]
  congr 1 <;> refine Finset.sum_congr ?_ fun _ _ ↦ rfl <;> ext s <;>
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_inter, Set.Finite.mem_toFinset,
      subset_inter_iff]
  · refine ⟨fun ⟨hs, h⟩ ↦ ?_, fun h ↦ h.elim (fun h ↦ ⟨h.1, h.2.trans subset_union_left⟩)
      fun h ↦ ⟨h.1, h.2.trans subset_union_right⟩⟩
    obtain ⟨y, hy⟩ := openFace_nonempty (K.nonempty_of_mem_faces hs)
    exact (h (openFace_subset_convexHull s hy)).imp
      (fun hyA ↦ ⟨hs, hA.convexHull_subset s hs ⟨y, hy, hyA⟩⟩)
      fun hyB ↦ ⟨hs, hB.convexHull_subset s hs ⟨y, hy, hyB⟩⟩
  · tauto

/-- A preconnected part of a union of cells, closed and relatively open in it, holds its cells. -/
theorem of_clopen (hB : IsCellUnion K B) (hAB : A ⊆ B) (hA : IsClosed A)
    (hAo : ∃ U, IsOpen U ∧ A = U ∩ B) : IsCellUnion K A := by
  obtain ⟨U, hU, rfl⟩ := hAo
  refine ⟨inter_subset_right.trans hB.subset, fun s hs ⟨y, hy, hyA⟩ z hz ↦ ?_⟩
  have hsB := hB.convexHull_subset s hs ⟨y, hy, hyA.2⟩
  by_contra hn
  obtain ⟨w, hw, hwU, hwA⟩ := (convex_convexHull ℝ _).isPreconnected U (U ∩ B)ᶜ hU
    hA.isOpen_compl (fun w _ ↦ (em (w ∈ U ∩ B)).imp And.left id)
    ⟨y, openFace_subset_convexHull s hy, hyA.1⟩ ⟨z, hz, hn⟩
  exact hwA ⟨hwU, hsB hw⟩

/-- A component of a union of cells is one. -/
theorem connectedComponentIn (hB : IsCellUnion K B) (x : E) :
    IsCellUnion K (_root_.connectedComponentIn B x) := by
  refine ⟨(connectedComponentIn_subset _ _).trans hB.subset, fun s hs ⟨y, hy, hyC⟩ ↦ ?_⟩
  rw [connectedComponentIn_eq hyC]
  exact (convex_convexHull ℝ _).isPreconnected.subset_connectedComponentIn
    (openFace_subset_convexHull s hy)
    (hB.convexHull_subset s hs ⟨y, hy, connectedComponentIn_subset _ _ hyC⟩)

/-- A union of cells of a complex is one of each subdivision. -/
theorem of_isSubdivision (h : IsCellUnion K A) (hsub : IsSubdivision L K) : IsCellUnion L A := by
  refine ⟨hsub.space_eq ▸ h.subset, fun s hs ⟨y, hy, hyA⟩ ↦ ?_⟩
  obtain ⟨t, ht, hst⟩ := hsub.exists_openFace_subset hs
  exact (convexHull_subset_of_openFace_subset hst).trans
    (h.convexHull_subset t ht ⟨y, hst hy, hyA⟩)

end IsCellUnion

/-- The boundary of a polyhedral 3-manifold is the union of the faces lying in it. -/
theorem biUnion_faces_plBoundary [FiniteDimensional ℝ E] (hK : K.faces.Finite)
    (hX : IsPLManifoldSet 3 K.space) :
    ⋃ t ∈ {t ∈ K.faces | convexHull ℝ (t : Set E) ⊆ plBoundary 3 K.space},
      convexHull ℝ (t : Set E) = plBoundary 3 K.space := by
  classical
  refine subset_antisymm (iUnion₂_subset fun t ht ↦ ht.2) fun w hw ↦ ?_
  obtain ⟨s, hs, hws⟩ := exists_face_mem_openFace K hw.1
  obtain ⟨t, ht, hst⟩ := exists_boundaryTriangle_superset hK hX hs hws hw
  exact mem_biUnion (x := t) ⟨((mem_boundaryTriangles_topFaces hK).1 ht).1,
    convexHull_subset_plBoundary hK hX ht⟩
    (convexHull_mono (Finset.coe_subset.2 hst) (openFace_subset_convexHull s hws))

/-- The boundary of a polyhedral 3-manifold is a union of cells. -/
theorem isCellUnion_plBoundary [FiniteDimensional ℝ E] (hK : K.faces.Finite)
    (hX : IsPLManifoldSet 3 K.space) : IsCellUnion K (plBoundary 3 K.space) := by
  classical
  refine ⟨fun _ h ↦ h.1, fun s hs ⟨y, hy, hyb⟩ ↦ ?_⟩
  obtain ⟨t, ht, hst⟩ := exists_boundaryTriangle_superset hK hX hs hy hyb
  exact (convexHull_mono (Finset.coe_subset.2 hst)).trans (convexHull_subset_plBoundary hK hX ht)

variable {P : E → F} {x : E}

/-- A map affine on the faces restricts to a subcomplex. -/
theorem vertexMap_eq_of_subset (hLK : L.faces ⊆ K.faces) (hx : x ∈ L.space) :
    vertexMap L P x = vertexMap K P x := by
  obtain ⟨t, ht, hxt⟩ := SimplicialComplex.mem_space_iff.1 hx
  rw [vertexMap_eq_sum ht hxt, vertexMap_eq_sum (hLK ht) hxt]
  obtain ⟨w, hw, hw₁, rfl⟩ := Finset.mem_convexHull'.1 hxt
  exact Finset.sum_congr rfl fun v _ ↦ by rw [bary_eq ht hw hw₁, bary_eq (hLK ht) hw hw₁]

/-- Sliding along a level is the same in a subcomplex. -/
theorem levelFlow_eq_of_subset (hLK : L.faces ⊆ K.faces) (hx : x ∈ L.space) (P : E → ℝ) (t : ℝ) :
    levelFlow L P x t = levelFlow K P x t := by
  simp only [levelFlow, levelDirection, posWeight, posValue, posSum,
    vertexMap_eq_of_subset hLK hx]

end Canon
