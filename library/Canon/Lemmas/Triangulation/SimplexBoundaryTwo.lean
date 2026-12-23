import Canon.Lemmas.Triangulation.SimplexBoundary
import Canon.SimplicialComplex.Ordered
import Canon.Triangulation.Simplex
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The boundary of the tetrahedron and triangulations without simplices of one dimension

A triangulation without `d`-simplices has exactly one orientation of dimension `d`, the empty
family of signs.  The boundary of the tetrahedron, a triangulation of the 2-sphere, has four
vertices, six edges and four triangles, and its simplices have at most three vertices.

## Main definitions

* `TriangulationB.Orientation.ofIsEmptySimplex`: the orientation of dimension `d` of a
  triangulation without `d`-simplices.

## Main results

* `TriangulationB.isEmpty_simplex_of_card_le`: a triangulation whose simplices have at most
  `d` vertices has no `d`-simplex.
* `TriangulationB.simplexBoundaryB.card_le_three`,
  `TriangulationB.simplexBoundaryB.natCard_ordEdge_two`,
  `TriangulationB.simplexBoundaryB.natCard_ordTriangle_two`: the simplices of the boundary of
  the tetrahedron.
* `TriangulationB.simplexBoundaryB.card_le_two`,
  `TriangulationB.simplexBoundaryB.natCard_ordEdge_one`: those of the boundary of the triangle.
-/

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X]

/-- The orientation of dimension `d` of a triangulation without `d`-simplices: there is no
sign to choose. -/
def Orientation.ofIsEmptySimplex (T : TriangulationB X) (d : ℕ) [IsEmpty (T.Simplex d)] :
    T.Orientation d where
  sign s := isEmptyElim s
  boundary_eq_zero _ _ := finsum_of_isEmpty _

/-- A triangulation whose simplices have at most `d` vertices has no `d`-simplex. -/
theorem isEmpty_simplex_of_card_le {T : TriangulationB X} {d : ℕ}
    (hT : ∀ s ∈ T.faces, s.card ≤ d) : IsEmpty (T.Simplex d) :=
  ⟨fun s => absurd (hT s.1 s.2.1) (by rw [s.2.2]; omega)⟩

namespace simplexBoundaryB

open PreAbstractSimplicialComplex

/-- The simplices of the boundary of the tetrahedron have at most three vertices. -/
theorem card_le_three {s : Finset (Fin 4)} (hs : s ∈ (simplexBoundaryB 2).faces) :
    s.card ≤ 3 := by
  have h := Finset.card_lt_card (Finset.ssubset_univ_iff.2 hs.2)
  rw [Finset.card_univ, Fintype.card_fin] at h
  omega

/-- A set of at most three of the four vertices is not the set of all of them. -/
private theorem ne_univ {s : Finset (Fin 4)} (hs : s.card ≤ 3) : s ≠ Finset.univ := fun h => by
  rw [h, Finset.card_univ, Fintype.card_fin] at hs
  omega

/-- The boundary of the tetrahedron has six edges. -/
theorem natCard_ordEdge_two :
    Nat.card (simplexBoundaryB 2).complex.toPreAbstractSimplicialComplex.OrdEdge = 6 := by
  have e : (simplexBoundaryB 2).complex.toPreAbstractSimplicialComplex.OrdEdge ≃
      {p : Fin 4 × Fin 4 // p.1 < p.2} :=
    { toFun := fun e => ⟨e.1, e.2.1⟩
      invFun := fun p => ⟨p.1, p.2, Finset.insert_nonempty _ _,
        ne_univ (Finset.card_le_two.trans (by norm_num))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  decide

/-- The boundary of the tetrahedron has four triangles. -/
theorem natCard_ordTriangle_two :
    Nat.card (simplexBoundaryB 2).complex.toPreAbstractSimplicialComplex.OrdTriangle = 4 := by
  have e : (simplexBoundaryB 2).complex.toPreAbstractSimplicialComplex.OrdTriangle ≃
      {p : Fin 4 × Fin 4 × Fin 4 // p.1 < p.2.1 ∧ p.2.1 < p.2.2} :=
    { toFun := fun t => ⟨t.1, t.2.1, t.2.2.1⟩
      invFun := fun p => ⟨p.1, p.2.1, p.2.2, Finset.insert_nonempty _ _,
        ne_univ Finset.card_le_three⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  decide

/-- The simplices of the boundary of the triangle have at most two vertices. -/
theorem card_le_two {s : Finset (Fin 3)} (hs : s ∈ (simplexBoundaryB 1).faces) : s.card ≤ 2 := by
  have h := Finset.card_lt_card (Finset.ssubset_univ_iff.2 hs.2)
  rw [Finset.card_univ, Fintype.card_fin] at h
  omega

/-- The boundary of the triangle has three edges. -/
theorem natCard_ordEdge_one :
    Nat.card (simplexBoundaryB 1).complex.toPreAbstractSimplicialComplex.OrdEdge = 3 := by
  have e : (simplexBoundaryB 1).complex.toPreAbstractSimplicialComplex.OrdEdge ≃
      {p : Fin 3 × Fin 3 // p.1 < p.2} :=
    { toFun := fun e => ⟨e.1, e.2.1⟩
      invFun := fun p => ⟨p.1, p.2, Finset.insert_nonempty _ _, fun h => by
        have h2 : ({p.1.1, p.1.2} : Finset (Fin 3)).card ≤ 2 := Finset.card_le_two
        have h3 : (Finset.univ : Finset (Fin 3)).card ≤ 2 := le_of_eq_of_le
          (congrArg Finset.card h).symm h2
        exact absurd h3 (by decide)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  decide

end simplexBoundaryB

end TriangulationB
