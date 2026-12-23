/-
A bubble move, a 2–3 move and a lune move on H-triangulations of the 3-sphere.
-/
import Canon.Lemmas.SpineCalculus.MoveModels.States
import Canon.SpineCalculus.HMoves

/-!
# Examples of the three H-moves

The moves between the states of `MoveModels.States` are H-moves: the crushing ends the
deformation `crushFamily`.

## Main definitions

* `SpineCalculus.MoveModels.bubbleMove`, `SpineCalculus.MoveModels.exchangeMove`,
  `SpineCalculus.MoveModels.luneMove`: the three H-moves.
-/

noncomputable section

open Equiv TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus.MoveModels

/-- The bubble H-move on the double. -/
@[reducible] def bubbleMove : BubbleHMove doubleBH bubbledH where
  toBubbleMove := bubbleBase
  crushes := ⟨crushFamily, crushFamily_zero, isHomeomorph_crushFamily, fun c p p' hp =>
    crush_point doubleB bubbled c _ p p' (crush_vec_bubbled c p p' hp)⟩
  old_mem := bubble_old_mem
  link_iff := bubble_link_iff
  rerouted := bubble_rerouted

/-- The 2–3 H-move after the bubble. -/
@[reducible] def exchangeMove : TwoThreeHMove bubbledH exchangedH where
  toTwoThreeMove := exchangeBase
  map_keep := exchange_map_keep
  map_outer := exchange_map_outer
  link_iff := exchange_link_iff
  axis_notMem := exchange_axis

/-- The new tetrahedra of the lune move are crushed. -/
theorem crushes_open : CrushesTo opened.tri doubleL.tri fun c => (openMove.keep c).1 :=
  ⟨crushFamily, crushFamily_zero, isHomeomorph_crushFamily, fun c p p' hp =>
    crush_point doubleL opened c _ p p' (crush_vec_opened c p p' hp)⟩

/-- The lune H-move with the square, which passes through the split edge. -/
@[reducible] def luneMove : LuneHMove doubleLH openedH where
  toZeroTwoMove := openMove
  crushes := crushes_open
  link_iff := lune_link_iff
  new_notMem := lune_new_notMem

/-- The lune H-move with the crossed square. -/
@[reducible] def luneMoveCrossed : LuneHMove doubleLC openedC where
  toZeroTwoMove := openMove
  crushes := crushes_open
  link_iff := lune_link_iff_crossed
  new_notMem := lune_new_notMem_crossed

end SpineCalculus.MoveModels

end
