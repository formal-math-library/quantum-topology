/-
The code of an oriented link diagram drawn with segments.
-/
import Canon.Diagram.Basic
import Canon.LinkPoly.FoamEvaluation.Resolution
import Mathlib.Logic.Relation
import Mathlib.Data.Set.Card

/-!
# Codes of drawn diagrams

A drawn diagram determines an oriented code up to the numbering of crossings and darts: at each
crossing the four ends counterclockwise, and for each end by which the link leaves a crossing the
end by which it arrives at the next one.

## Main definitions

* `GlFoam.DrawnDiagram.ArcTo`: an arc leads from one segment at a crossing to another.
* `GlFoam.DrawnDiagram.IsCodedBy`: an oriented code is read off a drawn diagram.
-/

namespace GlFoam

namespace DrawnDiagram

variable (D : DrawnDiagram)

/-- The segment `e'` starts where `e` ends. -/
def Follows (e e' : Fin D.numEdges) : Prop :=
  D.tail e' = D.head e

/-- The arc that leaves along the segment `e` reaches, after segments in no crossing, the segment
`e'`, which takes part in one. -/
def ArcTo (e e' : Fin D.numEdges) : Prop :=
  ¬ D.IsPlain e' ∧ ∃ e₁, D.Follows e e₁ ∧
    Relation.ReflTransGen (fun x y => D.IsPlain x ∧ D.Follows x y) e₁ e'

/-- The sets of segments of the components that pass through no crossing. -/
def plainComponents : Set (Set (Fin D.numEdges)) :=
  {S | ∃ e, S = {x | Relation.ReflTransGen D.Follows e x} ∧ ∀ x ∈ S, D.IsPlain x}

/-- The oriented code `(P, o)` is read off the drawn diagram: its crossings correspond to those
of the diagram, and at each crossing one dart `(c, k c)` is the lower left end, both strands
pointing up, so that the darts at `k c + 1`, `k c + 2`, `k c + 3` are the lower right, upper right
and upper left ends, counterclockwise.  The two lower darts come in and the two upper ones go out,
the strand through the lower left end passes over exactly at a positive crossing, each dart that
goes out is joined to the dart at which the link next comes in to a crossing, and the components
without crossings are as many as the loops of the code.

See more: hass-lagarias-pippenger-complexity p.8
Convention: colours are not recorded by codes, and the direction bit of a loop is not compared with the diagram, as with the library's codes of plane diagrams. -/
def IsCodedBy (P : Diagram.PD) (o : P.Orientation) : Prop :=
  ∃ (σ : P.Crossing ≃ Fin D.numCrossings) (k : P.Crossing → ZMod 4),
    (∀ c, o.out (c, k c) = false ∧ o.out (c, k c + 1) = false) ∧
    (∀ c, P.isOver (c, k c) = true ↔ D.IsPositive (σ c)) ∧
    (∀ c c' (l l' : Bool),
      D.ArcTo (bif l then D.leftStrand (σ c) else D.rightStrand (σ c))
          (bif l' then D.leftStrand (σ c') else D.rightStrand (σ c')) →
        P.edge (c, k c + bif l then 2 else 3) = (c', k c' + bif l' then 0 else 1)) ∧
    P.loops = D.plainComponents.ncard

end DrawnDiagram

end GlFoam
