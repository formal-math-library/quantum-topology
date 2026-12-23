/-
Polyhedral graphs.
-/
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.CutHeight

/-!
# Polyhedral graphs

A polyhedral graph is a compact polyhedron that finitely many segments cover. Piecewise-affine
images of polyhedral graphs are polyhedral graphs, and so are polyhedral subsets.

## Main definitions and results

* `Manifold3.IsPolyhedralGraph`.
* `Manifold3.IsPolyhedralGraph.image`, `Manifold3.IsPolyhedralGraph.union`.
* `Manifold3.IsPolyhedralGraph.card_le_two`.
* `Manifold3.isCompactPolyhedron_of_isClopen`.

This file contains an auxiliary definition and lemmas only.
-/

open Set Geometry Geometry.SimplicialComplex Canon

namespace Manifold3

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ E] {B C : Set E}

/-- A compact polyhedron covered by finitely many segments. -/
def IsPolyhedralGraph (B : Set E) : Prop :=
  IsCompactPolyhedron B ∧ ∃ 𝒯 : Set (Finset E), 𝒯.Finite ∧ (∀ t ∈ 𝒯, t.card ≤ 2) ∧
    B ⊆ ⋃ t ∈ 𝒯, convexHull ℝ (t : Set E)

/-- The empty set is a polyhedral graph. -/
theorem isPolyhedralGraph_empty : IsPolyhedralGraph (∅ : Set E) :=
  ⟨(by simpa using (GluingSpines.isCompactPolyhedron_biUnion_convexHull
      (S := (∅ : Set (Finset E))) finite_empty)), ∅, finite_empty, (by simp), empty_subset _⟩

/-- The union of two polyhedral graphs is one. -/
theorem IsPolyhedralGraph.union (hB : IsPolyhedralGraph B)
    (hC : IsPolyhedralGraph C) : IsPolyhedralGraph (B ∪ C) := by
  obtain ⟨hBp, 𝒯, h𝒯, h2, hsub⟩ := hB
  obtain ⟨hCp, 𝒰, h𝒰, h2', hsub'⟩ := hC
  exact ⟨GluingSpines.isCompactPolyhedron_union hBp hCp, 𝒯 ∪ 𝒰, h𝒯.union h𝒰,
    fun t ht => ht.elim (h2 t) (h2' t),
    union_subset (hsub.trans (biUnion_subset_biUnion_left subset_union_left))
      (hsub'.trans (biUnion_subset_biUnion_left subset_union_right))⟩

omit [FiniteDimensional ℝ E] in
/-- A polyhedron inside a polyhedral graph is one. -/
theorem IsPolyhedralGraph.mono (hB : IsPolyhedralGraph B) (hC : IsCompactPolyhedron C)
    (h : C ⊆ B) : IsPolyhedralGraph C := by
  obtain ⟨-, 𝒯, h𝒯, h2, hsub⟩ := hB
  exact ⟨hC, 𝒯, h𝒯, h2, h.trans hsub⟩

/-- Piecewise-affine images of polyhedral graphs are polyhedral graphs. -/
theorem IsPolyhedralGraph.image [FiniteDimensional ℝ F] {A : Set E}
    (hB : IsPolyhedralGraph B) (hA : IsCompactPolyhedron A) (hBA : B ⊆ A) {f : E → F}
    (hf : IsPiecewiseAffineOn f A) : IsPolyhedralGraph (f '' B) := by
  classical
  obtain ⟨hBp, 𝒯, h𝒯, h2, hsub⟩ := hB
  obtain ⟨K, hK, rfl⟩ := hA
  obtain ⟨K', hK', hsd, haff⟩ := exists_subdivision_affineOn hK hf
  choose g hg using fun s : K'.faces => haff s.1 s.2
  have : Finite K'.faces := hK'.to_subtype
  refine ⟨GluingSpines.isCompactPolyhedron_image hBp (hf.mono hBA),
    ⋃ s : K'.faces, (fun t : Finset E => t.image (g s)) '' 𝒯,
    finite_iUnion fun s => h𝒯.image _, fun u hu => ?_, ?_⟩
  · obtain ⟨s, t, ht, rfl⟩ := mem_iUnion.1 hu
    exact Finset.card_image_le.trans (h2 t ht)
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 (hsd.space_eq.symm ▸ hBA hx : x ∈ K'.space)
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 (hsub hx)
    refine mem_iUnion₂.2 ⟨_, mem_iUnion.2 ⟨⟨s, hs⟩, t, ht, rfl⟩, ?_⟩
    rw [Finset.coe_image, hg ⟨s, hs⟩ hxs]
    exact (g ⟨s, hs⟩ : E →ᵃ[ℝ] F).image_convexHull _ ▸ mem_image_of_mem _ hxt

omit [FiniteDimensional ℝ E] in
/-- A face with vertices in a full polyhedral graph is an edge or a vertex. -/
theorem IsPolyhedralGraph.card_le_two (hB : IsPolyhedralGraph B) {K : SimplicialComplex ℝ E}
    (hfull : IsFullIn K B) {s : Finset E} (hs : s ∈ K.faces) (hsB : ↑s ⊆ B) : s.card ≤ 2 := by
  obtain ⟨-, 𝒯, h𝒯, h2, hsub⟩ := hB
  exact card_le_two_of_subset_segments (K.indep hs) h𝒯 h2
    ((hfull.convexHull_subset hs hsB).trans hsub)

/-- An open and closed part of a compact polyhedron is one. -/
theorem isCompactPolyhedron_of_isClopen {A : Set E} (hA : IsCompactPolyhedron A) {U : Set A}
    (hU : IsClopen U) : IsCompactPolyhedron (Subtype.val '' U) := by
  obtain ⟨K, hK, rfl⟩ := hA
  have h : Subtype.val '' U =
      ⋃ s ∈ {s ∈ K.faces | convexHull ℝ (s : Set E) ⊆ Subtype.val '' U},
        convexHull ℝ (s : Set E) := by
    refine Subset.antisymm ?_ (iUnion₂_subset fun s hs => hs.2)
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 x.2
    refine mem_iUnion₂.2 ⟨s, ⟨hs, fun y hy => ?_⟩, hxs⟩
    have hpre : IsPreconnected (Subtype.val ⁻¹' convexHull ℝ (s : Set E) : Set K.space) := by
      refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
      rw [image_preimage_eq_inter_range, Subtype.range_coe,
        inter_eq_left.2 (K.convexHull_subset_space hs)]
      exact (convex_convexHull ℝ _).isPreconnected
    exact ⟨⟨y, K.convexHull_subset_space hs hy⟩,
      hpre.subset_isClopen hU ⟨x, hxs, hx⟩ hy, rfl⟩
  exact h ▸ GluingSpines.isCompactPolyhedron_biUnion_convexHull (hK.sep _)

end Manifold3
