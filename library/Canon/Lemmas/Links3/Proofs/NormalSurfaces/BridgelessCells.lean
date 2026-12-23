/-
The cells of a patterned complex as a combinatorial map.
-/
import Canon.Lemmas.CombinatorialMap.VertexInsertion
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.Curve
import Canon.Published3.CombinatorialMap.DualLoop

/-!
# Patterned complexes whose cells are bridgeless

The trivalent maps on the spheres of the cells of a patterned complex form one combinatorial map,
whose faces are the regions.  No edge has one region on both sides exactly when this map has no
dual loop.

## Main results

* `Published3.Links.BridgelessCells.cellMap`: the combinatorial map.
* `Published3.Links.BridgelessCells.isBridgeless_iff`
-/

open Equiv Perm NormalSurfaces.Knottedness

namespace Published3.Links.BridgelessCells

variable (C : PatternedComplex)

/-- The maps on the spheres of the cells of a patterned complex, as one combinatorial map.  Its
faces are the regions; they lie to the left of their darts for the rotation against the one of the
complex. -/
def cellMap : CombinatorialMapB (Fin C.size) (Quotient (SameCycle.setoid C.rot⁻¹))
    (Quotient (SameCycle.setoid C.flip)) (Quotient (SameCycle.setoid C.next)) where
  rot := C.rot⁻¹
  flip := C.flip
  vert := Quotient.mk _
  edge := Quotient.mk _
  face := Quotient.mk _
  flip_flip := C.flip_flip
  flip_ne := C.flip_ne
  vert_surjective := Quotient.mk_surjective
  edge_surjective := Quotient.mk_surjective
  face_surjective := Quotient.mk_surjective
  vert_eq_iff _ _ := Quotient.eq
  edge_eq_iff d d' :=
    Quotient.eq.trans (CombinatorialMapB.sameCycle_iff_eq_or_eq_apply C.flip_flip d d')
  face_eq_iff _ _ := Quotient.eq

/-- **No edge of a cell has one region on both sides** exactly when the combinatorial map of the
cells has no dual loop. -/
theorem isBridgeless_iff :
    C.IsBridgeless ↔ Published3.CombinatorialMap.HasNoDualLoop (cellMap C) :=
  forall_congr' fun _ => not_congr (Quotient.eq.trans ⟨SameCycle.symm, SameCycle.symm⟩).symm

end Published3.Links.BridgelessCells
