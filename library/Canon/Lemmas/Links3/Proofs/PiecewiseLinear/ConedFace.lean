/-
The subdivision that cones a refinement of a part of a complex.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.ConedRefinement
import Canon.Published3.PiecewiseLinear.ConedSubdivision

/-!
# Coned subdivisions

The proofs describe a finite complex by the list of its simplices, and take the barycentre of the
vertices as the centre of a simplex.

## Main result

* `Published3.Links.ConedFace.isConedFace_iff`: with these centres the subdivision by coning is the
  same.
-/

open Set

namespace Published3.Links.ConedFace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The subdivision by coning.**  If `L` and `L'` list the simplices of the complexes `K` and `B`,
then the simplices of the proofs' extension of `B` into `K` are those of the subdivision of `K` by
coning from the barycentres of the vertices. -/
theorem isConedFace_iff {K B : Geometry.SimplicialComplex ℝ E} {L L' : Finset (Finset E)}
    (hK : ∀ s : Finset E, s.Nonempty → (s ∈ L ↔ s ∈ K.faces))
    (hB : ∀ s : Finset E, s.Nonempty → (s ∈ L' ↔ s ∈ B.faces)) {Z : Set E} {s : Finset E} :
    LowDimensionalTopology.Tower.IsConedFace L' L Z s ↔
      IsConedFace K B Z LowDimensionalTopology.Tower.vertexCentre s := by
  classical
  have hne {t u : Finset E} (h : u ⊂ t) : t.Nonempty :=
    Finset.nonempty_iff_ne_empty.2 fun e => Finset.not_ssubset_empty u (e ▸ h)
  constructor
  · intro h
    induction h with
    | @old s hs =>
      rcases s.eq_empty_or_nonempty with rfl | hs'
      exacts [.empty, .base ((hB s hs').1 hs)]
    | empty => exact .empty
    | @cone t u s ht hZ hu _ hsu ih =>
      exact .cone ((hK t (hne hu)).1 ht) hZ hu ih ((subset_convexHull ℝ _).trans hsu)
        (Finset.coe_insert _ _)
  · intro h
    induction h with
    | @base s hs => exact .old ((hB s (B.nonempty_of_mem_faces hs)).2 hs)
    | empty => exact .empty
    | @cone t u s s' ht hZ hu _ hsu hs' ih =>
      obtain rfl : s' = insert (LowDimensionalTopology.Tower.vertexCentre t) s :=
        Finset.coe_injective (hs'.trans (Finset.coe_insert _ _).symm)
      exact .cone ((hK t (hne hu)).2 ht) hZ hu ih (convexHull_min hsu (convex_convexHull ℝ _))

end Published3.Links.ConedFace
