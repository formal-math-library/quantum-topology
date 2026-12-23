import Canon.Other.Proofs.Complexity.Basic
import Canon.Other.Proofs.Complexity.DiagramEncoding
import Canon.Other.Proofs.Knot.Diagram.Unknotted

/-!
# Unknot recognition and knottedness as decision problems

Both problems take a diagram, written by its planar diagram code, and are read as the languages
of the codes of their positive instances.
-/

namespace Canon.Complexity

/-- The unknotting problem, also called unknot recognition: given a link diagram, is it a knot
diagram of the trivial knot?

-/
def unknottingLanguage : Language Bool :=
  problemLanguage UnorientedDiagram.code UnorientedDiagram.IsUnknotted

/-- The knottedness problem: does a given knot diagram represent a non-trivial knot?

-/
def knottednessLanguage : Language Bool :=
  problemLanguage UnorientedDiagram.code UnorientedDiagram.IsKnotted

end Canon.Complexity
