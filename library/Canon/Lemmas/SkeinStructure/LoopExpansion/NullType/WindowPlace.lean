/-
Boxes at a node round the windowed arcs, and windows placed in space.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.WindowModel

/-!
# Boxes at a node and windows placed in space

A box round the arcs of a window is cut out by the depth, the height of the window and an oblique
abscissa, for which the three arcs stay apart from the other parts of the cores.  A window is
placed in space by the abscissa, the depth and the height in a scale of its own.

## Main definitions

* `SkeinStructure.NullType.windowSide`: the oblique abscissa.
* `SkeinStructure.NullType.innerBox`, `outerBox`: the boxes.
* `SkeinStructure.NullType.windowPlace`: the place of a point of a node.
-/

open Set

noncomputable section

namespace SkeinStructure.NullType

/-- The oblique abscissa of a point of the plane of a node. -/
def windowSide (z : ℂ) : ℝ := -(windowTurn z).im + 3 / 10 * (windowHeight z - 1 / 2)

/-- The closed box that holds the arcs of a window. -/
def innerBox : Set (ℝ × ℂ) :=
  {p | |p.1| ≤ 9 / 10 ∧ |windowSide p.2| ≤ 107 / 100 ∧
    windowHeight p.2 ∈ Icc (-(133 / 100) : ℝ) (233 / 100)}

/-- The closed box round it that meets nothing else of the cores. -/
def outerBox : Set (ℝ × ℂ) :=
  {p | |p.1| ≤ 24 / 25 ∧ |windowSide p.2| ≤ 11 / 10 ∧
    windowHeight p.2 ∈ Icc (-(134 / 100) : ℝ) (234 / 100)}

/-- The place of a point of a node: the abscissa, the depth and the height in the scale `σ`. -/
def windowPlace (σ : ℝ → ℝ) (p : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(windowCoord p).1, (windowCoord p).2.1, σ (windowCoord p).2.2]

end SkeinStructure.NullType

end
