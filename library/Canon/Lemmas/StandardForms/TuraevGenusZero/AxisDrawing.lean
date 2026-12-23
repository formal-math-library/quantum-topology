/-
Drawings of a code with one side of a cut in a box and the two arcs of the cut on an axis.
-/
import Canon.Lemmas.Diagram.Realization.Drawing

/-!
# Drawings with a side in a box

For the half turn of space about the first axis that turns one side of a two-cut over, the code
is drawn with this side in a rectangle symmetric to the axis, the other side far from it, and the
arcs between the two leaving and entering the rectangle along the axis.

* `StandardForms.TuraevGenusZero.InRect`, `OutRect`: the rectangle and the region far from it.
* `StandardForms.TuraevGenusZero.IsAxisDrawing`: such a drawing.
-/

open Diagram Diagram.PD

namespace StandardForms.TuraevGenusZero

/-- The open rectangle of half width `K` and half height `R` about the origin. -/
def InRect (K R : ℝ) (v : ℝ × ℝ) : Prop := |v.1| < K ∧ |v.2| < R

/-- The points of the plane far from the rectangle `InRect K R`. -/
def OutRect (K R : ℝ) (v : ℝ × ℝ) : Prop := K + 1 < |v.1| ∨ 2 * R < |v.2|

/-- The paths `path` form a drawing of `D` by straight segments in which the crossings of `S` lie
in the rectangle, the others above it and far from it, and every segment of a path runs inside the
rectangle, or far from it, or on the first axis between two inner points of its path. -/
structure IsAxisDrawing (D : PD) (S : D.Crossing → Bool) (path : D.Dart → List (ℝ × ℝ))
    (K R : ℝ) : Prop where
  /-- The paths form a drawing. -/
  isDrawing : D.IsDrawing path
  /-- The rectangle is not empty. -/
  pos : 0 < K
  /-- The rectangle is higher than the lifted ends. -/
  one_lt : 1 < R
  /-- The crossings of `S` lie in the rectangle. -/
  inside : ∀ d : D.Dart, S d.1 = true → InRect K R (path d).headI
  /-- The other crossings lie above, far from the rectangle. -/
  outside : ∀ d : D.Dart, S d.1 = false → 2 * R < (path d).headI.2
  /-- Every point lies in the rectangle or far from it. -/
  point : ∀ (d : D.Dart) (r : ℕ) (hr : r < (path d).length),
    InRect K R (path d)[r] ∨ OutRect K R (path d)[r]
  /-- Every segment runs inside, far outside, or on the axis. -/
  segment : ∀ (d : D.Dart) (r : ℕ) (hr : r + 1 < (path d).length),
    (InRect K R (path d)[r] ∧ InRect K R (path d)[r + 1]) ∨
      (∀ t ∈ Set.Icc (0 : ℝ) 1, OutRect K R (segPoint (path d)[r] (path d)[r + 1] t)) ∨
      (0 < r ∧ r + 2 < (path d).length ∧ (path d)[r].2 = 0 ∧ (path d)[r + 1].2 = 0)

end StandardForms.TuraevGenusZero
