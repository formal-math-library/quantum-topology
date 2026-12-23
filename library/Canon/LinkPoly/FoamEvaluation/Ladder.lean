/-
The ladder webs that replace a crossing of coloured strands.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Module.Prod

/-!
# Ladders

A crossing of two coloured strands is resolved by ladders: two uprights joined by a lower rung
from right to left and an upper rung from left to right.  With the strands pointing up, the
corners are `0` at the lower left, `1` at the lower right, `2` at the upper right and `3` at the
upper left; the ends `4`, `5`, `6` and `7` of the rungs lie halfway between these and their
centroid.

## Main definitions

* `GlFoam.ladderNode`: the eight points of a ladder.
* `GlFoam.ladderSource`, `GlFoam.ladderTarget`: the ends of its eight segments.
* `GlFoam.ladderLabel`: their thicknesses.
-/

namespace GlFoam

/-- The centroid of four points of the plane. -/
noncomputable def ladderCentre (BL BR TR TL : ℝ × ℝ) : ℝ × ℝ :=
  ((BL.1 + BR.1 + TR.1 + TL.1) / 4, (BL.2 + BR.2 + TR.2 + TL.2) / 4)

/-- The point halfway between `P` and `Q`. -/
noncomputable def halfway (P Q : ℝ × ℝ) : ℝ × ℝ :=
  ((P.1 + Q.1) / 2, (P.2 + Q.2) / 2)

/-- The points of a ladder in a quadrilateral with corners lower left, lower right, upper right
and upper left: the four corners, then the points halfway between them and their centroid. -/
noncomputable def ladderNode (BL BR TR TL : ℝ × ℝ) : Fin 8 → ℝ × ℝ :=
  ![BL, BR, TR, TL, halfway BL (ladderCentre BL BR TR TL),
    halfway BR (ladderCentre BL BR TR TL), halfway TR (ladderCentre BL BR TR TL),
    halfway TL (ladderCentre BL BR TR TL)]

/-- Where the segments of a ladder start: the two lower ends, the two uprights, the lower rung
from right to left, the upper rung from left to right, and the two upper ends. -/
def ladderSource : Fin 8 → Fin 8 :=
  ![0, 1, 4, 5, 5, 7, 6, 7]

/-- Where the segments of a ladder end, in the order of `ladderSource`. -/
def ladderTarget : Fin 8 → Fin 8 :=
  ![4, 5, 7, 6, 4, 6, 2, 3]

/-- The thicknesses of the segments of the ladder with lower rung `s` between a left strand of
colour `a` and a right strand of colour `b`, in the order of `ladderSource`: the left upright has
`a + s`, the right one `b - s`, the upper rung `a + s - b`, and the strands leave with the
colours exchanged.  A segment of thickness `0` is absent from the web. -/
def ladderLabel (a b s : ℕ) : Fin 8 → ℕ :=
  ![a, b, a + s, b - s, s, a + s - b, a, b]

end GlFoam
