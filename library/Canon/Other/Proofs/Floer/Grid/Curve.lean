import Canon.Other.Proofs.Floer.Grid.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# The curves drawn by a grid diagram

The cell `(i, j)` of a planar grid diagram is drawn with its centre at `(i, j)`. A curve runs
up or down each column from `X` to `O`, above the plane, and along each row from `O` to `X`, below
the plane; it crosses the plane vertically over each marking.
-/

noncomputable section

open Real

namespace Canon.GridDiagram

variable {n : ℕ} (G : GridDiagram n)

/-- The column reached after `⌊s⌋` steps along the link from column `b`. -/
def columnAt (b : Fin n) (s : ℝ) : Fin n :=
  (G.componentPerm ^ ⌊s⌋) b

/-- The component through column `b`, run at one column per unit of time: during the first half
of each unit it follows the vertical segment of the column from `X` to `O` at positive height,
during the second half the horizontal segment from that `O` to the next `X` at negative height. -/
def strand (b : Fin n) (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let i := G.columnAt b s
  let v := smoothTransition (2 * Int.fract s)
  let h := smoothTransition (2 * Int.fract s - 1)
  !₂[(i : ℝ) + ((G.componentPerm i : ℝ) - i) * h,
    (G.X i : ℝ) + ((G.O i : ℝ) - G.X i) * v,
    sin (2 * π * s)]

/-- The closed curve of period one which traverses a component of the link of a grid diagram.
It starts from a representative column; another one would only shift the parameter. -/
def componentCurve (c : G.Component) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  G.strand (Quotient.out c) (Function.minimalPeriod G.componentPerm (Quotient.out c) * t)

end Canon.GridDiagram
