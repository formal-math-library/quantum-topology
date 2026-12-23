/-
The absorption system of linked triangulations.
-/
import Canon.Lemmas.SpineCalculus.Moves.AddOtherStep
import Canon.Lemmas.SpineCalculus.Moves.Addition.Joined
import Canon.Lemmas.SpineCalculus.Moves.GrowMove
import Canon.Lemmas.SpineCalculus.Moves.RedGrow

/-!
# The absorption system of linked triangulations

For a step relation that contains flips and bubbles, linked triangulations with growing, rerouting
and adding form an absorption system, once the three properties are given that need the sweep and
the identifications inside a star. So linked triangulations without free vertices that moves and
additions join are joined by moves alone.

## Main definitions

* `SpineCalculus.LinkedTriangulation.absorptionSystem`: the system.
-/

noncomputable section

open Relation

namespace SpineCalculus.LinkedTriangulation

variable {M : Type*} [TopologicalSpace M] [T2Space M] [PreconnectedSpace M]
  {R : LinkedTriangulation M → LinkedTriangulation M → Prop}

/-- The absorption system of linked triangulations for a step relation `R`. -/
def absorptionSystem (hR : IsStepRelation R) (hle : ∀ X Y : LinkedTriangulation M,
      IsStep X Y → R X Y)
    (red_red : ∀ {P : Marked M} {x y}, P.Red x → P.Red y →
      EqvGen (Move R) x y ∨ ∃ Q, P.Grow Q)
    (markedMove_step : ∀ {P P' : Marked M}, MarkedMove R P P' →
      (∃ x x', Reaches Marked.Grow Marked.Red P x ∧ Reaches Marked.Grow Marked.Red P' x' ∧
          EqvGen (Move R) x x') ∨
        ∃ Q Q', ReflTransGen Marked.Grow P Q ∧ ReflTransGen Marked.Grow P' Q' ∧
          MarkedMove R Q Q' ∧ Q.outside < P.outside)
    (exists_add : ∀ P : Marked M, ∃ x P', EqvGen (Marked.JoinStep R) P P' ∧ Add x P') :
    AbsorptionSystem where
  State := LinkedTriangulation M
  Pt := Marked M
  state := Marked.base
  level := level
  outside := Marked.outside
  Move := Move R
  Grow := Marked.Grow
  Red := Marked.Red
  MarkedMove := MarkedMove R
  Add := Add
  AddOther := AddOther Add
  level_move h := Move.level_eq hR h
  exists_pt h := exists_marked h
  outside_grow h := h.outside_lt
  grow_move h := Move.mono hle h.move
  markedMove_move h := h.move
  move_lift h := exists_markedMove hR h
  move_lift_back h := exists_markedMove_back hR h
  level_red h := h.level_eq
  level_add h := isAddition_add.level_eq h
  exists_grow h := Marked.exists_grow h
  red_grow h g := by
    obtain ⟨y, hy, t, ord, hC⟩ := h.exists_flip_of_grow g
    exact ⟨y, hy, .rel _ _ (Or.inr (hle _ _ (Or.inl ⟨_, t, ord, rfl, hC⟩)))⟩
  red_red := red_red
  grow_grow h g g' := Marked.grow_grow h g g'
  markedMove_step := markedMove_step
  add_red h := by
    obtain ⟨P', y, h1, h2, h3⟩ := h.exists_red
    refine ⟨P', y, h1.mono ?_, h2, h3.mono fun _ _ => Move.mono hle⟩
    exact fun _ _ h => h.imp (MarkedMove.mono hle) id
  exists_add := exists_add
  add_other h hb := isAddition_add.eq_or_exists_addOther h hb
  addOther_step h := h.step R

end SpineCalculus.LinkedTriangulation

end
