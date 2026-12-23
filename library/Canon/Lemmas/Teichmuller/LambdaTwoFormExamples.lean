/-
The once-punctured torus and its flip, for tests of the two-form of an ideal triangulation.
-/
import Canon.Lemmas.Surface.IdealTriangulation
import Canon.Surface.IdealTriangulation.Flip

/-!
# Two triangulations of the once-punctured torus

The labelling of two triangles with sides `0, 1, 2` each, its diagonal exchange at the edge `0`,
and the ideal triangulations of the glued spaces that they give.

## Main definitions

* `Teichmuller.LambdaTwoFormExample.torus`: the torus triangulation.
* `Teichmuller.LambdaTwoFormExample.flipped`: the one of the exchanged labelling.
-/

namespace Teichmuller.LambdaTwoFormExample

/-- Two triangles with the same three edges. -/
def torusSide : Fin 2 → Fin 3 → Fin 3 := fun _ k => k

/-- The labelling after the diagonal exchange at the edge `0`. -/
def flippedSide : Fin 2 → Fin 3 → Fin 3 :=
  Surface.flipSide torusSide 0 0 1 0

/-- The once-punctured torus with two triangles. -/
def torus : Surface.IdealTriangulation (Surface.IdealRealization torusSide) (Fin 2) (Fin 3) :=
  Surface.IdealTriangulation.ofSide torusSide (by decide) (by unfold Surface.SideLeTwo; decide)

/-- The triangulation of the exchanged labelling. -/
def flipped : Surface.IdealTriangulation (Surface.IdealRealization flippedSide) (Fin 2) (Fin 3) :=
  Surface.IdealTriangulation.ofSide flippedSide (by decide) (by unfold Surface.SideLeTwo; decide)

end Teichmuller.LambdaTwoFormExample
