/-
Paths in the faces of an ideal triangulation of a marked surface, read in the ideal triangle.
-/
import Canon.Lemmas.Links3.Proofs.Surface.IdealTriangulation
import Canon.Lemmas.Surface.IdealTriangulation
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.HitNeighbours
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Subsets of a marked surface and its ideal triangles

A `Canon.IdealTriangulation` of a marked surface gives one of the surface without its marked points,
`Published3.Links.idealTriangulation`.  A path in a face of the first is a path in a face of the
second, and a subset of the surface has the same points on the edges of both.
-/

open Set Surface Topology

namespace Published3.Links

variable {M : Canon.MarkedSurface} (T : Canon.IdealTriangulation M)

/-- The points in the interior of the triangle have positive coordinates. -/
theorem coord_pos {f : Fin T.numFaces} {x : stdSimplex ℝ (Fin 3)}
    (h : (parametrisation T f x : EuclideanSpace ℝ (Fin 2)) ∈ Canon.stdTriangleInterior)
    (j : Fin 3) : 0 < (x : Fin 3 → ℝ) j := by
  refine (x.2.1 j).lt_of_ne fun h0 => ?_
  obtain ⟨r, -, hr⟩ := parametrisation_mem T f (k := j + 1) (x := x)
    (by rw [show j + 1 + 2 = j by omega]; exact h0.symm)
  exact Canon.IdealTriangulation.sidePath_notMem_interior _ r (hr ▸ h)

/-- A path on the surface without its marked points that is the image of a path in the triangle is
the image of a path in the ideal triangle. -/
theorem exists_idealTriangle_lift (f : Fin T.numFaces) {A : Set ℝ}
    {δ : ℝ → EuclideanSpace ℝ (Fin 2)} (hδ : ContinuousOn δ A)
    (hT : MapsTo δ A Canon.stdTriangle) {c : ℝ → M.punctured}
    (hc : ∀ u ∈ A, T.face f (δ u) = c u) :
    ∃ y : ℝ → idealTriangle, ContinuousOn y A ∧ ∀ u ∈ A,
      (parametrisation T f (toSimplex (y u)) : EuclideanSpace ℝ (Fin 2)) = δ u ∧
        (idealTriangulation T).faceMap f (y u) = c u := by
  classical
  let z : A → stdSimplex ℝ (Fin 3) := fun u => (parametrisation T f).symm ⟨δ u, hT u.2⟩
  have hz : Continuous z := (parametrisation T f).symm.continuous.comp
    ((continuousOn_iff_continuous_domRestrict.1 hδ).subtype_mk _)
  have hv : ∀ u, ¬ ∃ i, (z u : Fin 3 → ℝ) i = 1 := fun u => by
    rw [← parametrisation_mem_range_vertex_iff T (f := f), Homeomorph.apply_symm_apply,
      ← T.face_mem_marked_iff (hT u.2), hc u u.2]
    exact (c u).2
  let y : A → idealTriangle := fun u => ofSimplex (z u) (hv u)
  have hy : Continuous y := isOpenEmbedding_toSimplex.continuous_iff.2 hz
  have hyf : ∀ u, (parametrisation T f (toSimplex (y u)) : EuclideanSpace ℝ (Fin 2)) = δ u :=
    fun u => congrArg Subtype.val ((parametrisation T f).apply_symm_apply _)
  obtain ⟨-, y₀, -⟩ := (idealTriangulation T).exists_faceMap_eq (c 0)
  refine ⟨fun u => if h : u ∈ A then y ⟨u, h⟩ else y₀, ?_, fun u hu => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact hy.congr fun u => by rw [domRestrict_apply, dif_pos u.2]
  · simp only [dif_pos hu, hyf, true_and]
    exact Subtype.ext ((coe_idealTriangulation_faceMap T f _).trans (by rw [hyf, hc u hu]))

/-- The points of a subset of the surface on the edges, counted edge by edge. -/
theorem encard_image_inter_skeleton (X : Set M.punctured) :
    (Subtype.val '' X ∩ T.skeleton).encard =
      ∑ e, (X ∩ (idealTriangulation T).edgeSet e).encard := by
  have h : Subtype.val '' X ∩ T.skeleton =
      Subtype.val '' ⋃ e, X ∩ (idealTriangulation T).edgeSet e := by
    ext x
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hm | hs⟩
      · exact absurd hm x.2
      · obtain ⟨e, he⟩ := mem_iUnion.1 hs
        rw [← coe_image_edgeSet] at he
        obtain ⟨y, hy, hyx⟩ := he
        exact ⟨x, mem_iUnion.2 ⟨e, hx, Subtype.ext hyx ▸ hy⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨e, hx, he⟩ := mem_iUnion.1 hx
      exact ⟨⟨x, hx, rfl⟩, .inr (mem_iUnion.2 ⟨e, coe_image_edgeSet T e ▸ ⟨x, he, rfl⟩⟩)⟩
  rw [h, Subtype.val_injective.encard_image, encard_iUnion_of_finite fun e e' hne =>
    ((idealTriangulation T).edgeSet_disjoint hne).mono inter_subset_right inter_subset_right,
    finsum_eq_sum_of_fintype]

end Published3.Links
