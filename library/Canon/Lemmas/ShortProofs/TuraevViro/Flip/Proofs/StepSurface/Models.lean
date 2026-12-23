/-
The models of the parts exchanged by the elementary steps.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Flip.Proofs.StepSurface.PartClosure

/-!
# Models of the elementary steps

The square of the triangles `012` and `103`, the cone of `013`, `123`, `203` over the place `3`,
and one triangle.  The square has the rim of the square with the diagonals crossed, and the cone
that of the triangle.

## Main definitions

* `squareOrderings`, `coneOrderings`, `triangleOrderings`: the oriented triangles.
* `modelFaces`: the simplices of a model.
* `crossPerm`: the crossing of the diagonals.

## Main results

* `isModelSwap_cross`: the flip.
* `isModelSwap_cone`: the merge.
-/

namespace ShortProofs.TuraevViroExtended

/-- The simplices of the triangles of a model. -/
def modelFaces {m : ℕ} (L : List (Fin m × Fin m × Fin m)) : Finset (Finset (Fin m)) :=
  Finset.univ.filter fun u => u.Nonempty ∧ ∃ p ∈ L, u ⊆ {p.1, p.2.1, p.2.2}

/-- The oriented triangles of the square, in their three rotations. -/
def squareOrderings : List (Fin 4 × Fin 4 × Fin 4) :=
  [(0, 1, 2), (1, 2, 0), (2, 0, 1), (1, 0, 3), (0, 3, 1), (3, 1, 0)]

/-- The oriented triangles of the cone, in their three rotations. -/
def coneOrderings : List (Fin 4 × Fin 4 × Fin 4) :=
  [(0, 1, 3), (1, 3, 0), (3, 0, 1), (1, 2, 3), (2, 3, 1), (3, 1, 2),
    (2, 0, 3), (0, 3, 2), (3, 2, 0)]

/-- The oriented triangle alone, in its three rotations. -/
def triangleOrderings : List (Fin 3 × Fin 3 × Fin 3) :=
  [(0, 1, 2), (1, 2, 0), (2, 0, 1)]

/-- The diagonals crossed. -/
def crossPerm : Equiv.Perm (Fin 4) where
  toFun := ![2, 3, 1, 0]
  invFun := ![3, 2, 0, 1]
  left_inv := by decide
  right_inv := by decide

set_option synthInstance.maxSize 1024

/-- The square is a part model. -/
theorem isPartModel_square : IsPartModel (modelFaces squareOrderings) squareOrderings := by
  constructor <;> decide

/-- The cone is a part model. -/
theorem isPartModel_cone : IsPartModel (modelFaces coneOrderings) coneOrderings := by
  constructor <;> decide

/-- One triangle is a part model. -/
theorem isPartModel_triangle :
    IsPartModel (modelFaces triangleOrderings) triangleOrderings := by
  constructor <;> decide

/-- A flip exchanges the square with the crossed one. -/
theorem isModelSwap_cross : IsModelSwap (modelFaces squareOrderings) squareOrderings
    (modelFaces squareOrderings) squareOrderings crossPerm := by
  constructor <;> decide

/-- A merge exchanges the cone with the triangle on its rim. -/
theorem isModelSwap_cone : IsModelSwap (modelFaces coneOrderings) coneOrderings
    (modelFaces triangleOrderings) triangleOrderings Fin.castSucc := by
  constructor <;> decide

end ShortProofs.TuraevViroExtended
