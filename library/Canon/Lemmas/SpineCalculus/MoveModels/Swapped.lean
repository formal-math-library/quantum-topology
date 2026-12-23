/-
The examples of a bubble and a lune move with the sheets of the double exchanged.
-/
import Canon.Lemmas.SpineCalculus.MoveModels.Twists

/-!
# The sheets exchanged

The gluings after a bubble or lune move on a double are symmetric in its two sheets, so the same
moves can be read with the two old tetrahedra exchanged. Only the place in the sphere tells the
readings apart, and a map homotopic to the identity does not.

## Main definitions

* `SpineCalculus.MoveModels.bubbleSwapped`, `SpineCalculus.MoveModels.openSwapped`: the moves on
  the gluings with the sheets exchanged.
-/

noncomputable section

open Equiv TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus.MoveModels

/-- The old tetrahedra with the sheets exchanged. -/
def keepOther : Bool ≃ {t : Bool × Bool // t ∉ Set.range pillows} :=
  (Function.Involutive.toPerm Bool.not Bool.not_not).trans keepSheet

/-- The bubble with the sheets exchanged. -/
@[reducible] def bubbleSwapped : BubbleMove doubleBH.tri bubbledH.tri where
  pillow := pillows
  pillow_injective := fun a b => by revert a b; decide
  keep := keepOther
  label := ![swap 0 1, swap 0 1]
  outerSide := (true, 3)
  outerMap := 1
  outerMap_apex := rfl
  glue_inner := by decide +kernel
  glue_first := by decide +kernel
  glue_second := by decide +kernel
  glue_keep := by decide +kernel
  ideal_keep _ _ := Iff.rfl
  ideal_centre := id

/-- The lune move with the sheets exchanged. -/
@[reducible] def openSwapped : ZeroTwoMove doubleL.tri opened.tri where
  pillow := pillows
  pillow_injective := fun a b => by revert a b; decide
  keep := keepOther
  label _ := 1
  outerSide := ![(true, 3), (true, 2)]
  outerMap _ := 1
  outerMap_apex := by decide
  faces_ne := by decide +kernel
  common_ends := rfl
  split := openMove.split
  glue_inner := by decide +kernel
  glue_first := by decide +kernel
  glue_second := by decide +kernel
  glue_keep := by decide +kernel
  ideal_keep _ _ := Iff.rfl

/-- The homotopy `wrapFamily` ends on a kept tetrahedron of the bubble at the other sheet of the
double. -/
theorem wrap_bubbled (c : Bool) (p p' : Tetra) (hp : (p' : Fin 4 → ℝ) = p) :
    wrapFamily (1, bubbled.point (false, !c) p') = doubleB.point c p := by
  refine wrap_point doubleB bubbled c _ p p' ?_ ?_
  · have h4 : push fourLabels (p' : Fin 4 → ℝ) 4 = 0 := push_eq_zero _ (by decide)
    cases c <;> simp [bubbledLab, h4, push_nonneg p'.2.1.1]
  · rw [show flipThree (bubbled.vec (false, !c) (push (bubbledLab (false, !c)) p')) =
      bubbled.vec (false, c) (push (bubbledLab (false, c)) p') by
        ext i
        fin_cases i <;> cases c <;> simp [flipThree, bubbledLab, sheetSign]]
    exact crush_vec_bubbled c p p' hp

end SpineCalculus.MoveModels

end
