/-
Pictures of skein relations in a box: the vocabulary.
-/
import Canon.Tangle.Category
import Canon.Skein.Module

/-!
# Pictures of skein relations in a box

The map of the thickened strip of the bigon to a box carries the ball of a skein relation to the
image of a cube under a chart of the box, and the three members of a skein triple to framed
tangles in the box which, inside that image, are the images of the cores of the standard
pictures.  This file fixes the vocabulary on the side of the box:

* `FramedTangleB.pictureCube`: the cube `[-3, 3]³` of the coordinates of a picture;
* `FramedTangleB.crossingCore`, `FramedTangleB.aSmoothingCore`, `FramedTangleB.bSmoothingCore`:
  the cores of the ribbons of the standard crossing and of its two smoothings;
* `FramedTangleB.loopCore`: the core of the standard flat annulus, a circle.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

open scoped ContDiff
open Set

noncomputable section

namespace FramedTangleB

/-- The standard cube `[-3, 3]³` of the charts of the pictures, in the coordinates of the box. -/
def pictureCube : Set (ℝ × ℝ × ℝ) :=
  {p | |p.1| ≤ 3 ∧ |p.2.1| ≤ 3 ∧ |p.2.2| ≤ 3}

/-- The cores of the two ribbons of the standard crossing (`Skein.ribbonCrossing`). -/
def crossingCore : Set (ℝ × ℝ × ℝ) :=
  {p | p.2.1 = 0 ∧ p.2.2 = Skein.hill p.1} ∪ {p | p.1 = 0 ∧ p.2.2 = -Skein.hill p.2.1}

/-- The cores of the two ribbons of the standard `A`-smoothing (`Skein.ribbonASmoothing`). -/
def aSmoothingCore : Set (ℝ × ℝ × ℝ) :=
  {p | p.2.2 = 0 ∧ |p.2.1 - p.1| = Skein.smoothAbs (p.1 + p.2.1)}

/-- The cores of the two ribbons of the standard `B`-smoothing (`Skein.ribbonBSmoothing`). -/
def bSmoothingCore : Set (ℝ × ℝ × ℝ) :=
  {p | p.2.2 = 0 ∧ |p.1 + p.2.1| = Skein.smoothAbs (p.2.1 - p.1)}

/-- The core of the standard flat annulus (`Skein.standardAnnulus`): the circle of radius `3/2`
about the origin in the plane of the first two coordinates. -/
def loopCore : Set (ℝ × ℝ × ℝ) :=
  {p | p.2.2 = 0 ∧ p.1 * p.1 + p.2.1 * p.2.1 = 9 / 4}

end FramedTangleB

end
