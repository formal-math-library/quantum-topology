import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Shear
import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.StageMotion
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Realises
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.StageLoops

/-!
# The standard position of a tree with several slots

A tree of degree `n + 2` stands in standard position: the slots at `1, …, n + 2`, the leaf at the
axis west of them, crossed by bundles at the height `2` and with the side segment about the
origin. It realises the motion of the stage seen from the leaf: conjugated by a wide twist round
the leaf and by a narrow one round the side segment.

## Main definitions

* `Canon.Clasper.stageWord`, `Canon.Clasper.stageForm`, `Canon.Clasper.layerForm`
* `Canon.Clasper.IsStageLeaf`, `Canon.Clasper.IsStage`
-/

noncomputable section

open Set
open scoped ContDiff

namespace Canon.Clasper

open PlaneMotion (halfTurn stageMotion slots)

variable {f : Fin 3 → ℝ → ℝ}

/-- The motion of the stage as seen from the leaf. -/
def stageWord (pos : Bool) (n : ℕ) : PlaneMotion :=
  (stageMotion pos n).changeCoordinates (halfTurn (n + 3))

/-- `X` backwards beyond the wide twist, then forwards beyond the narrow one. -/
def stageForm (X : PlaneMotion) : PlaneMotion :=
  (X.symm.changeCoordinates wideTwist).trans (X.changeCoordinates narrowTwist)

/-- The shift by `1` along the first axis. -/
def stageShift : PlaneMotion := PlaneMotion.shearRe (fun _ => 1) contDiff_const

/-- The part of the plane in which the layers over the side segment move. -/
def sideStrip (m : ℕ) : Set ℂ :=
  {w | w.re ∈ Icc (-3 / 4 : ℝ) (m + 4 / 5) ∧ w.im ∈ Icc (-1 : ℝ) 1}

/-- What the first layer avoids: the segments from the side to the axis and along it. -/
def leafZone : Set ℂ := {w | w.re ∈ Icc (-1 / 8 : ℝ) (1 / 8) ∧ w.im ∈ Icc (0 : ℝ) 6}

/-- The room of the disc of a leaf in standard position. -/
def leafPlan : Set ℂ := {w | w.re ∈ Icc (-2 : ℝ) (1 / 8) ∧ w.im ∈ Icc (1 : ℝ) 6}

/-- The first layer shifted, then the second shifted and seen through the turn of the first slot
round the side segment and backwards round the leaf, all seen through the turn round the leaf. -/
def layerForm (G₁ G₂ : PlaneMotion) : PlaneMotion :=
  ((G₁.changeCoordinates stageShift).trans ((G₂.changeCoordinates stageShift).changeCoordinates
    (narrowTwist.trans wideTwist.symm))).changeCoordinates wideTwist

/-- The maps of an upright leaf in standard position. -/
structure IsStageLeaf (f : Fin 3 → ℝ → ℝ) : Prop where
  centre : f 0 0 = 0
  west_le : -2 ≤ f 0 (-5)
  bundle_lo : f 0 (-9 / 2) = -3 / 2
  bundle_hi : f 0 (-33 / 10) = -9 / 8
  axis_lo : -1 / 8 ≤ f 0 (-1 / 2)
  east_le : f 0 7 ≤ 1 / 8
  south_le : -6 ≤ f 1 (-4)
  side_lo : -1 / 16 ≤ f 1 (-3)
  side : f 1 (-11 / 4) = 0
  side_hi : f 1 (-5 / 2) ≤ 1 / 16
  rect_lo : 1 ≤ f 1 (-2)
  axis : f 1 0 = 2
  north_le : f 1 4 ≤ 6

/-- The window that holds the twists and `m` slots. -/
def stageWindow (m : ℕ) : Set ℂ :=
  {w | w.re ∈ Icc (-200 : ℝ) (m + 1) ∧ w.im ∈ Icc (-200 : ℝ) 200}

/-- A tree of degree `n + 2` in standard position that realises the motion of the stage. -/
structure IsStage (pos : Bool) (n : ℕ) (T : GraphClasper (standardOrientation 3))
    (v : Fin T.numConstituents) (f : Fin 3 → ℝ → ℝ) (C : Set ℂ) : Prop where
  realises : Realises T v f C (slots (n + 2)) (stageForm (stageWord pos n))
  leaf : IsStageLeaf f
  window : stageWindow (n + 2) ⊆ C
  degree : T.treeDegree = n + 2

end Canon.Clasper
