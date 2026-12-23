/-
Side patterns of small triangulations and two mirror-image triangles in the half-plane.
-/
import Canon.Lemmas.Surface.IdealRealization.Triangle
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Tactic

/-!
# Small side patterns and triangles

The labelled sides of a pentagon cut by two chords, of a disc cut into one self-folded
triangle and of a cut once-punctured digon, and an affine triangle in the closed half-plane with its mirror image.
-/

open Surface

noncomputable section

namespace MarkedSurface.TestTriangles

/-- The sides of the three triangles of a pentagon: two chords and five segments. -/
def pentagonSides : Fin 3 → Fin 3 → Fin 2 ⊕ Fin 5 :=
  ![![Sum.inr 0, Sum.inl 1, Sum.inr 1], ![Sum.inl 0, Sum.inr 2, Sum.inl 1],
    ![Sum.inr 3, Sum.inr 4, Sum.inl 0]]

/-- The sides of one self-folded triangle: the segment, then twice the inner side. -/
def foldedSides : Fin 1 → Fin 3 → Fin 1 ⊕ Fin 1 :=
  fun _ => ![Sum.inr 0, Sum.inl 0, Sum.inl 0]

/-- The sides of the two triangles of a once-punctured digon: a self-folded triangle, with the
loop `1` around the inner side `0`, and a triangle with two segments and the loop. -/
def digonSides : Fin 2 → Fin 3 → Fin 2 ⊕ Fin 2 :=
  ![![Sum.inl 1, Sum.inl 0, Sum.inl 0], ![Sum.inr 0, Sum.inr 1, Sum.inl 1]]

/-- The affine triangle with the vertices `(1, 0)`, `(2, 0)`, `(1, 1)`. -/
def shiftFace (x : idealTriangle) : EuclideanHalfSpace 2 :=
  ⟨!₂[x.1 1 + 1, x.1 2], by
    show 0 ≤ x.1 1 + 1
    linarith [x.2.1.1 1]⟩

/-- The same triangle with the vertices `1` and `2` exchanged: its mirror image. -/
def mirrorFace (x : idealTriangle) : EuclideanHalfSpace 2 :=
  ⟨!₂[x.1 2 + 1, x.1 1], by
    show 0 ≤ x.1 2 + 1
    linarith [x.2.1.1 2]⟩

end MarkedSurface.TestTriangles
