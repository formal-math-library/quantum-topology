/-
Words of cups and caps drawn by framed tangles of the plane.
-/
import Canon.Lemmas.PlaneTangle.Invariance
import Canon.Lemmas.PlaneTangle.Movie

/-!
# Plane tangles that draw a word

A framed tangle of the plane whose turning points are maxima and minima at different heights,
scanned upwards, gives a word of cups and caps between strands.  A strand points up, in the sense of
these words, when its normal vector points to the right.

## Main definitions

* `PlaneTangle.Draws M ω`: scanned upwards, the framed tangle `M` gives the word `ω`.
-/

open Set ShadedPlanar FurtherTheorems FurtherTheorems.FramedCurves Autonomous.WordCat
  FurtherNotions.PlanarIsotopy

noncomputable section

namespace PlaneTangle

variable {a b : List Bool}

/-- The minimum of a cup and the maximum of a cap. -/
def slice (s : Slab strandSig) : Slice Empty :=
  match s.gen with
  | .cup _ => .min s.left.length
  | .cap _ => .max s.left.length

/-- The heights of the turning points of the set `S`. -/
def turns (S : Set ℂ) : Set ℝ :=
  {y | ∃ q ∈ S, q.im = y ∧ ¬IsRegularAt S q}

/-- Scanned upwards, the framed tangle `M` gives the word `ω`. -/
structure Draws (M : FramedCurves 0 a b) (ω : List (Slab strandSig)) : Prop where
  isPath : IsPath a ω b
  isDrawing : ∃ (X : Empty → Colour) (v : Empty → ℂ) (A B : Set ℝ),
    IsDrawing X v 0 1 (1 / 2) A (ω.map slice) B (pic M)
  /-- Between the turning points the strands of the word have the directions of the curves. -/
  direction (q) (hq : q ∈ pic M) (hy : q.im ∉ turns (pic M)) :
    (row a ω (turns (pic M) ∩ Iio q.im).ncard)[leftCount (pic M) q]? =
      some (decide (0 < (nor M q).re))

end PlaneTangle
