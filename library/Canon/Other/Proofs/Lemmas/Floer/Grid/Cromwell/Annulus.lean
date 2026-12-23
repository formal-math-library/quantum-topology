import Canon.Other.Proofs.Floer.Grid.Curve

/-!
# The annular curves of a grid diagram

The columns are wrapped round an annulus with the rows as circles, higher rows nearer the centre,
and every horizontal segment runs anticlockwise. The height stays the one of the grid link. A
small periodic tilt of the angle makes the curves turn anticlockwise everywhere.
-/

noncomputable section

open Real

namespace Canon.GridDiagram

variable {n : ℕ} (G : GridDiagram n)

/-- The tilt: its derivative `sin (2 π s) + cos (4 π s) / 2` is positive on `[0, 1 / 2]`. -/
def annularTilt (s : ℝ) : ℝ := -cos (2 * π * s) / (2 * π) + sin (4 * π * s) / (8 * π)

/-- A tilt of size `κ` keeps the angle increasing along a horizontal segment. -/
def IsSmallTilt (κ : ℝ) : Prop :=
  0 < κ ∧ κ ≤ 1 ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1,
    0 < deriv (fun u => smoothTransition (2 * u - 1) + κ * annularTilt u) s

/-- The point over the annulus with the column coordinate `x`, the row coordinate `y` and the
height `z`; the first column begins at the angle zero. -/
def annularPoint (n : ℕ) (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[((n : ℝ) + 1 - y) * cos (2 * π * (x + 1 / 2) / n),
    ((n : ℝ) + 1 - y) * sin (2 * π * (x + 1 / 2) / n), z]

/-- The annular curve through the column `b`, one column per unit of time. -/
def annularStrand (κ : ℝ) (b : Fin n) (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let i := G.columnAt b s
  let v := smoothTransition (2 * Int.fract s)
  let h := smoothTransition (2 * Int.fract s - 1)
  annularPoint n ((i : ℝ) + ((G.componentPerm i - i : Fin n) : ℕ) * h + κ * annularTilt s)
    ((G.X i : ℝ) + ((G.O i : ℝ) - G.X i) * v) (sin (2 * π * s))

/-- The annular curve of a component, of period one. -/
def annularCurve (κ : ℝ) (c : G.Component) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  G.annularStrand κ (Quotient.out c)
    (Function.minimalPeriod G.componentPerm (Quotient.out c) * t)

end Canon.GridDiagram
