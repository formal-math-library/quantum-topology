/-
The diamond cut out of the plane by the two diagonals, and the rounded diamond.
-/
import Canon.Lemmas.Skein.Punctured.Basic

/-!
# The diamond of the two diagonals

The two diagonals `x + y = 1/2` and `y - x = 1/2` of the plane cover two curves of the
once-punctured torus which cross over the points `(1/2, 0)` and `(0, 1/2)`.  Modulo the lattice
the two diagonals are the boundary of the diamond `|x| + |y| ≤ 1/2` about the origin.

## Main definitions

* `Skein.Punctured.dia`: the boundary of the diamond.
* `Skein.Punctured.side`: a segment.
* `Skein.Punctured.roundSet`: the boundary of the diamond with its four corners replaced by
  arcs.
-/

open Set

noncomputable section

namespace Skein.Punctured

/-- The boundary of the diamond with corners `(± 1/2, 0)`, `(0, ± 1/2)`: a fundamental piece of
the two diagonals `x + y = 1/2`, `y - x = 1/2` modulo the lattice. -/
def dia : Set (ℝ × ℝ) := {z | |z.1| + |z.2| = 1 / 2}

/-- The segment `{X + r ν | a ≤ r ≤ b}`. -/
def side (X ν : ℝ × ℝ) (a b : ℝ) : Set (ℝ × ℝ) := (fun r : ℝ => X + r • ν) '' Icc a b

/-- The rounded diamond: the four sides of the diamond `dia`, trimmed at the corners, and four
arcs in the corners: `Y₂` at `(1/2, 0)`, `Y₁ - (1, 0)` at `(-1/2, 0)`, `Y₃` at `(0, 1/2)` and
`Y₄ - (0, 1)` at `(0, -1/2)`. -/
def roundSet (Y₁ Y₂ Y₃ Y₄ : Set (ℝ × ℝ)) (t₁ t₁' t₂ t₂' t₃ t₃' t₄ t₄' : ℝ) : Set (ℝ × ℝ) :=
  side (1 / 2, 0) (-1, 1) t₂ (1 / 2 - t₃) ∪ side (0, 1 / 2) (-1, -1) t₃' (1 / 2 - t₁') ∪
    side (-1 / 2, 0) (1, -1) t₁ (1 / 2 - t₄) ∪ side (0, -1 / 2) (1, 1) t₄' (1 / 2 - t₂') ∪
    Y₂ ∪ (fun z : ℝ × ℝ => z - (1, 0)) '' Y₁ ∪ Y₃ ∪ (fun z : ℝ × ℝ => z - (0, 1)) '' Y₄

end Skein.Punctured
