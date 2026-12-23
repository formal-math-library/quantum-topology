/-
The doubled tetrahedron with its corners cut off, as an abstract complex.
-/
import Canon.Lemmas.Topology.SpineModels.Realisation
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/-!
# The truncated double of a tetrahedron

The twelve cells of the doubled tetrahedron of positive dimension are its six edges, four
triangles and two tetrahedra.  The label `(S, none)` is the barycentre of the cell `S`, and
`(S, some i)` a point near the corner `i` of `S` on the segment to that barycentre.  A set of
labels is a simplex when its cells form a chain, the corners agree, and no barycentre lies below
a point near a corner.  The complex on the barycentres is a collar's width from the boundary,
which carries the points near the corners.

This file contains lemmas and auxiliary definitions.
-/

noncomputable section

open Set Geometry

namespace SpineModels.TruncatedDouble

/-- The corners of a cell: `0` to `5` are the edges, `6` to `9` the triangles without the corner
`0` to `3`, and `10`, `11` the tetrahedra. -/
def corners : Fin 12 → Fin 4 → Bool :=
  ![![true, true, false, false], ![true, false, true, false], ![true, false, false, true],
    ![false, true, true, false], ![false, true, false, true], ![false, false, true, true],
    ![false, true, true, true], ![true, false, true, true], ![true, true, false, true],
    ![true, true, true, false], ![true, true, true, true], ![true, true, true, true]]

/-- The dimension of a cell, less one. -/
def rank : Fin 12 → Fin 3 :=
  ![0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2]

/-- A cell is a face of another. -/
def below (S T : Fin 12) : Bool :=
  decide (S = T) || (decide (rank S < rank T) && decide (∀ i, corners S i → corners T i))

/-- Two labels lie in a common simplex. -/
def compatible : Fin 12 × Option (Fin 4) → Fin 12 × Option (Fin 4) → Bool
  | (S, none), (T, none) => below S T || below T S
  | (S, some i), (T, none) => corners S i && below S T
  | (S, none), (T, some j) => corners T j && below T S
  | (S, some i), (T, some j) =>
      decide (i = j) && corners S i && corners T j && (below S T || below T S)

/-- The nonempty sets of labels of which any two are compatible and all satisfy `p`. -/
def cliques (p : Fin 12 × Option (Fin 4) → Prop) :
    PreAbstractSimplicialComplex (Fin 12 × Option (Fin 4)) where
  faces := {a | a.Nonempty ∧ (∀ v ∈ a, ∀ w ∈ a, compatible v w) ∧ ∀ v ∈ a, p v}
  isRelLowerSet_faces := fun _ ha => ⟨ha.1, fun _ hba hb =>
    ⟨hb, fun v hv w hw => ha.2.1 v (hba hv) w (hba hw), fun v hv => ha.2.2 v (hba hv)⟩⟩

/-- The truncated double. -/
def whole : PreAbstractSimplicialComplex (Fin 12 × Option (Fin 4)) := cliques fun _ => True

/-- The subcomplex on the barycentres. -/
def dual : PreAbstractSimplicialComplex (Fin 12 × Option (Fin 4)) :=
  cliques fun v => v.2.isNone

/-- The subcomplex on the points near the corners. -/
def cut : PreAbstractSimplicialComplex (Fin 12 × Option (Fin 4)) :=
  cliques fun v => v.2.isSome

set_option synthInstance.maxSize 4000 in
/-- A simplex with three labels and a barycentre has two extensions. -/
theorem exists_two_extensions :
    ∀ x : Fin 12, ∀ y, compatible (x, none) y → y ≠ (x, none) →
      ∀ z, compatible (x, none) z → compatible y z → z ≠ (x, none) → z ≠ y →
        compatible y y → compatible z z →
        ∃ v, compatible (x, none) v ∧ compatible y v ∧ compatible z v ∧ compatible v v ∧
          v ≠ (x, none) ∧ v ≠ y ∧ v ≠ z ∧
          ∃ w, w ≠ v ∧ compatible (x, none) w ∧ compatible y w ∧ compatible z w ∧
            compatible w w ∧ w ≠ (x, none) ∧ w ≠ y ∧ w ≠ z := by
  decide +kernel

set_option synthInstance.maxSize 4000 in
/-- A simplex of three points near a corner has one extension. -/
theorem unique_extension :
    ∀ (i : Fin 4) (S T U : Fin 12), corners S i → below S T → below T U → S ≠ T → T ≠ U →
      ∀ v, compatible (S, some i) v → compatible (T, some i) v → compatible (U, some i) v →
        v ≠ (S, some i) → v ≠ (T, some i) → v ≠ (U, some i) → v = (U, none) := by
  decide +kernel

/-- The barycentre of the largest cell extends a simplex of three points near a corner. -/
theorem extension_top :
    ∀ (i : Fin 4) (S T U : Fin 12), corners S i → below S T → below T U → S ≠ T → T ≠ U →
      compatible (S, some i) (U, none) ∧ compatible (T, some i) (U, none) ∧
        compatible (U, some i) (U, none) ∧ compatible (U, none) (U, none) := by
  decide +kernel

/-- Compatibility is symmetric. -/
theorem compatible_comm : ∀ v w, compatible v w = compatible w v := by
  decide +kernel

/-- Compatible points near corners are near one corner and their cells form a chain. -/
theorem compatible_some_iff : ∀ S T i j, compatible (S, some i) (T, some j) = true ↔
    i = j ∧ corners S i ∧ corners T i ∧ (below S T ∨ below T S) := by
  decide +kernel

/-- A chain of cells with a common corner lies in a chain of three. -/
theorem exists_chain :
    ∀ (i : Fin 4) (S T : Fin 12), corners S i → below S T →
      ∃ A, corners A i ∧ ∃ B, below A B ∧ A ≠ B ∧ ∃ C, below B C ∧ B ≠ C ∧
        (S = A ∨ S = B ∨ S = C) ∧ (T = A ∨ T = B ∨ T = C) := by
  decide +kernel

/-- Different cells of a chain have different ranks. -/
theorem rank_injective_of_below : ∀ S T, below S T ∨ below T S → rank S = rank T → S = T := by
  decide +kernel

/-- The relation between cells is transitive on corners and ranks. -/
theorem below_spec : ∀ S T, below S T → (∀ i, corners S i → corners T i) ∧ rank S ≤ rank T ∧
    (S ≠ T → rank S < rank T) := by
  decide +kernel

end SpineModels.TruncatedDouble

end
