import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Triangle gluings

The combinatorial data of an ideal triangulation of an oriented surface: which edge is each side of
each face, the sides being listed in the order of the boundary orientation of the face. From this
data come the signed count of corners that defines the Chekhov–Fock algebra and the diagonal
exchange of an edge that separates two different faces.
-/

namespace Port

/--
The gluing data of an ideal triangulation of an oriented punctured surface with edge set `E` and
face set `F`: `side f n` is the edge on the `n`-th side of the face `f`, the three sides being
listed anticlockwise, that is with the interior of the face to the left. Every edge is exactly one
side (an edge on the boundary) or exactly two sides (an interior edge), possibly of the same face.

-/
structure TriangleGluing (E F : Type*) where
  /-- The edge on a given side of a given face, sides numbered anticlockwise. -/
  side : F → Fin 3 → E
  /-- Each edge is one or two of the sides of the faces. -/
  ncard_incidences : ∀ e, {p : F × Fin 3 | side p.1 p.2 = e}.ncard = 1 ∨
    {p : F × Fin 3 | side p.1 p.2 = e}.ncard = 2

namespace TriangleGluing

variable {E F F' : Type*} (G : TriangleGluing E F)

/-- The sides of faces that lie on the edge `e`. -/
def incidences (e : E) : Set (F × Fin 3) := {p | G.side p.1 p.2 = e}

/--
A boundary edge of the triangulation: an edge that is a side of one face only, once.

-/
def IsBoundaryEdge (e : E) : Prop := (G.incidences e).ncard = 1

/--
An interior edge of the triangulation: an edge to which two sides of faces are glued.

-/
def IsInteriorEdge (e : E) : Prop := (G.incidences e).ncard = 2

end TriangleGluing

end Port
