import Canon.Lemmas.Port.Notions.Knot.Diagram.Basic
import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Data.Fintype.Sum
import Canon.Lemmas.Port.Knot.StateCircles
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Planar diagrams are checkerboard colourable

The cellular surface of a code has the crossings as vertices. Over `ZMod 2` the sum of all edges
is a cycle, as every vertex has degree four. Euler's formula says that the boundaries of faces
have the same dimension as the cycles, so this sum is the boundary of a set of faces: shade them.
-/

namespace Port.UnorientedDiagram

open Module

variable (D : UnorientedDiagram)

theorem turn_injective : Function.Injective D.turn := by
  rintro ⟨c, s⟩ ⟨c', s'⟩ h
  simp only [turn, Prod.mk.injEq, add_left_inj] at h
  rw [h.1, h.2]

/-- The partition of the slots by the faces they lie on. -/
abbrev faceSetoid : Setoid (Fin D.numCrossings × Fin 4) :=
  generatedSetoid (fun y => D.turn (D.edge y)) id

/-- The partition of the slots by the connected pieces they lie on. -/
abbrev pieceSetoid : Setoid (Fin D.numCrossings × Fin 4) :=
  generatedSetoid D.edge D.turn

/-- The boundary of a set of faces over `ZMod 2`: a slot gets the sum of the two faces at the
sides of its edge. -/
def faceBoundary :
    (Quotient D.faceSetoid → ZMod 2) →ₗ[ZMod 2] (Fin D.numCrossings × Fin 4 → ZMod 2) where
  toFun f x := f (Quotient.mk'' x) + f (Quotient.mk'' (D.turn x))
  map_add' f g := by ext x; simp; ring
  map_smul' c f := by ext x; simp [mul_add]

end Port.UnorientedDiagram
