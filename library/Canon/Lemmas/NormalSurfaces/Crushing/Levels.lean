/-
The flat position of a normal surface.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.Basic
import Canon.Lemmas.NormalSurface.Gluing.CoordinateWeight

/-!
# Flat levels

Let the points of normal coordinates `x` on each edge be equally spaced.  Then in every
tetrahedron the triangles at the corner `a` lie in the planes on which
`NormalSurfaces.cornerLevel x t a` is a positive integer, and the squares of the type `k` in those
on which `NormalSurfaces.squareLevel x t k` is one: both functions are affine, and on a face they
depend only on the numbers of points on its edges.  So normal discs, the regions between parallel
ones and the central regions are convex.

## Main definitions

* `NormalSurfaces.edgeGaps`: the number of intervals on an edge.
* `NormalSurfaces.cornerLevel`, `NormalSurfaces.squareLevel`: the affine functions.
* `NormalSurfaces.flatPiece`, `NormalSurfaces.flatSurface`: the flat discs and their union.

This file contains lemmas and auxiliary definitions only.
-/

open NormalSurface TetrahedralGluing

namespace NormalSurfaces

variable {τ : Type} (x : τ × Fin 10 → ℕ) (t : τ)

/-- The number of intervals into which the points of `x` cut the edge `a b`. -/
def edgeGaps (a b : Fin 4) : ℕ :=
  if h : a = b then 0 else edgeCount x (⟨(t, a, b), h⟩ : OrientedEdge τ) + 1

/-- The affine function that vanishes at the corner `a` and takes the value `i` at the point
number `i` from `a` on each edge there. -/
def cornerLevel (a : Fin 4) (y : Fin 4 → ℝ) : ℝ :=
  ∑ b, y b * edgeGaps x t a b

/-- The corners on the side of the corner `0` of a square of the type `k`. -/
def IsNearSide (k : Fin 3) (b : Fin 4) : Prop := b = 0 ∨ b.val = k.val + 1

instance (k : Fin 3) (b : Fin 4) : Decidable (IsNearSide k b) := inferInstanceAs (Decidable (_ ∨ _))

/-- The affine function that takes the value `i` on the square number `i` of the type `k`,
counted from the side of the corner `0`. -/
def squareLevel (k : Fin 3) (y : Fin 4 → ℝ) : ℝ :=
  ∑ b, y b * if IsNearSide k b then -(x (t, b.castLE (by norm_num)) : ℝ)
    else x (t, b.castLE (by norm_num)) + x (t, ⟨k.val + 4, by omega⟩) + 1

/-- The flat disc number `j` of the type `k`. -/
def flatPiece (k : Fin 7) (j : ℕ) : Set (stdSimplex ℝ (Fin 4)) :=
  {y | if h : k.val < 4 then cornerLevel x t ⟨k.val, h⟩ y = j + 1
    else squareLevel x t ⟨k.val - 4, by omega⟩ y = j + 1}

/-- The surface made of the flat discs. -/
def flatSurface (g : TetrahedralGluing τ) : Set g.space :=
  ⋃ (t : τ) (k : Fin 7) (j : ℕ) (_ : j < x (t, k.castLE (by norm_num))),
    (fun y => Quot.mk g.Glued ⟨t, y⟩) '' flatPiece x t k j

end NormalSurfaces
