import Canon.Other.Proofs.Knot.Families.RationalTangle
import Mathlib.Logic.Relation

/-!
# Flypes

A flype carries a crossing from one side of a four-ended tangle to the other, turning the tangle
over on the way. The diagram around the crossing is cut into two tangles, so that it is the
numerator closure of their sum with a single crossing between them.
-/

namespace Canon

open UnorientedVirtualTangleDiagram

/-- The tangle turned over about the horizontal axis of its box: the picture is reflected in that
axis and every crossing is switched. The corners, counted anticlockwise from the lower left, go
from `i` to `3 - i`, and the slots at each crossing from `s` to `1 - s`.
-/
def UnorientedVirtualTangleDiagram.turnOver (T : UnorientedVirtualTangleDiagram 4) :
    UnorientedVirtualTangleDiagram 4 where
  numCrossings := T.numCrossings
  numFreeCircles := T.numFreeCircles
  edge := (Equiv.sumCongr (Equiv.prodCongr (Equiv.refl _) (Equiv.subLeft 1)) Fin.revPerm).trans
    (T.edge.trans
      (Equiv.sumCongr (Equiv.prodCongr (Equiv.refl _) (Equiv.subLeft 1)) Fin.revPerm).symm)
  edge_edge x := by
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply, T.edge_edge, Equiv.symm_apply_apply]
  edge_ne x h := by
    simp only [Equiv.trans_apply, Equiv.symm_apply_eq] at h
    exact T.edge_ne _ h

namespace UnorientedDiagram

/-- A flype: some circle in the sphere meets `D` at a crossing and two more points, so that `D`
closes up a tangle `T₁`, a crossing and a tangle `T₂` in a row; `D'` keeps `T₁`, has `T₂` turned
over, and has a crossing of the same slope on the other side of it.

-/
def IsFlype (D D' : UnorientedDiagram) : Prop :=
  ∃ (T₁ T₂ : UnorientedVirtualTangleDiagram 4) (positive : Bool),
    T₁.IsPlanar ∧ T₂.IsPlanar ∧
    D.IsIso ((T₁.sum (singleCrossing positive)).sum T₂).numeratorClosure ∧
    D'.IsIso ((T₁.sum T₂.turnOver).sum (singleCrossing positive)).numeratorClosure

/-- Flype-related diagrams: a sequence of flypes and of isotopies in the sphere leads from one to
the other.

-/
def FlypeEquiv : UnorientedDiagram → UnorientedDiagram → Prop :=
  Relation.EqvGen fun D D' => D.IsIso D' ∨ D.IsFlype D'

end UnorientedDiagram

end Canon
