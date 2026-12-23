import Canon.Other.Proofs.FiniteType.JacobiDiagram

/-!
# Recolouring the legs of a Jacobi diagram

A map of colours acts on diagrams and on their isomorphisms.
-/

namespace Canon.FiniteType.JacobiDiagram

variable {X : Skeleton} {C C' : Type*}

/-- The same diagram with the colours of the legs changed by `f`. -/
def mapColour (f : C → C') (D : JacobiDiagram X C) : JacobiDiagram X C' where
  numVertices := D.numVertices
  numPoints := D.numPoints
  numLegs := D.numLegs
  colour := f ∘ D.colour
  mate := D.mate
  mate_involutive := D.mate_involutive
  mate_ne := D.mate_ne

/-- An isomorphism stays one when the colours are changed on both sides. -/
def Iso.mapColour {D D' : JacobiDiagram X C} (e : D.Iso D') (f : C → C') :
    (D.mapColour f).Iso (D'.mapColour f) where
  vertexEquiv := e.vertexEquiv
  rotation := e.rotation
  numPoints_eq := e.numPoints_eq
  pointPerm := e.pointPerm
  isRenumbering := e.isRenumbering
  legEquiv := e.legEquiv
  colour_comp j := congrArg f (e.colour_comp j)
  mate_comm := e.mate_comm

end Canon.FiniteType.JacobiDiagram
