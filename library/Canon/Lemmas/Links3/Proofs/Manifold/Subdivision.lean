import Canon.Other.Proofs.Lemmas.Manifold.PL.Polyhedron
import Canon.Lemmas.PiecewiseLinear.WeakTopology
import Canon.Topology.PiecewiseLinear.LocallyFinite

/-!
# Subdivisions of simplicial complexes

The proofs on polyhedra use `Canon.IsSubdivision`, which asks for the same underlying space and for
every face to lie in a face.  The official notion also asks that every simplex be cut into finitely
many pieces.  The two agree when the finer complex is finite, as it is throughout those proofs, and
differ in general.
-/

open Geometry Geometry.SimplicialComplex

namespace Published3.Links

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K' K : SimplicialComplex ℝ E}

/-- The official subdivisions are those of the proofs that cut each simplex into finitely many
pieces. -/
theorem isSubdivisionOf_iff_isSubdivision :
    K'.IsSubdivisionOf K ↔ Canon.IsSubdivision K' K ∧ ∀ t ∈ K.faces,
      {s ∈ K'.faces | convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E)}.Finite := by
  have h (s t : Finset E) : convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E) ↔
      (s : Set E) ⊆ convexHull ℝ (t : Set E) := (convex_convexHull ℝ _).convexHull_subset_iff
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨⟨h₁, by simpa only [h] using h₂⟩, h₃⟩
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    exact ⟨h₁, by simpa only [h] using h₂, h₃⟩

/-- For a finite complex `K'`, being a subdivision of `K` means the same in the proofs and
officially. -/
theorem isSubdivision_iff_isSubdivisionOf (hK' : K'.faces.Finite) :
    Canon.IsSubdivision K' K ↔ K'.IsSubdivisionOf K := by
  rw [isSubdivisionOf_iff_isSubdivision, iff_self_and]
  exact fun _ _ _ => hK'.subset fun _ hs => hs.1

/-- Finiteness is needed: the complex of all points of the unit interval subdivides the interval in
the sense of the proofs, but not officially. -/
theorem exists_isSubdivision_not_isSubdivisionOf :
    ∃ K' K : SimplicialComplex ℝ ℝ, K.faces.Finite ∧ Canon.IsSubdivision K' K ∧
      ¬ K'.IsSubdivisionOf K := by
  refine ⟨realPoints (Set.Icc 0 1), realSegment 0 1 zero_lt_one, finite_faces_realSegment _,
    ⟨(space_realPoints _).trans (space_realSegment _).symm, ?_⟩, fun h => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨{0, 1}, pair_mem_faces_realSegment _, by
      simpa [segment_eq_Icc] using hx⟩
  · have := h.2.2 {0, 1} (pair_mem_faces_realSegment _)
    refine Set.Icc_infinite (zero_lt_one' ℝ) (Set.Finite.of_finite_image
      (f := fun x => ({x} : Finset ℝ)) (this.subset ?_) Finset.singleton_injective.injOn)
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, by simpa [segment_eq_Icc] using hx⟩

end Published3.Links
