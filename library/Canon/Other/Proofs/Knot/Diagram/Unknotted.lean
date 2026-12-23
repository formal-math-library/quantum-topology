import Canon.Other.Proofs.Knot.Diagram.Projection

/-!
# Diagrams of the trivial knot and of non-trivial knots

An unoriented diagram is unknotted when it is a knot diagram of the unknot.
It is knotted when it is a knot diagram of a non-trivial knot.
-/

namespace Canon

namespace UnorientedDiagram

variable (D : UnorientedDiagram)

/-- An unknotted diagram: a knot diagram such that some knot drawn by it is ambient
isotopic to the trivial knot.

-/
def IsUnknotted : Prop :=
  D.IsKnotDiagram ∧ ∃ L : Link, D.Represents L ∧ L.IsUnknot

/-- A knotted diagram: a knot diagram that represents a non-trivial knot.

-/
def IsKnotted : Prop :=
  D.IsKnotDiagram ∧ ∃ L : Link, D.Represents L ∧ ¬ L.IsUnknot

end UnorientedDiagram

end Canon
