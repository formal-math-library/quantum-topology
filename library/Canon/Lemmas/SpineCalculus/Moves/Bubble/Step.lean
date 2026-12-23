/-
Bubbles as steps of linked triangulations.
-/
import Canon.Lemmas.SpineCalculus.Moves.Bubble.Linked
import Canon.Lemmas.SpineCalculus.Moves.MarkedMoves

/-!
# Bubble steps

A bubble step leads from a linked triangulation to the result of a bubble at one of its sites,
up to the numbering. It keeps the free vertices, and without free vertices it is a bubble H-move
followed by a renumbering, in either direction.

## Main definitions

* `SpineCalculus.LinkedTriangulation.IsBubbleStep X Y`: a bubble up to numbering.

## Main results

* `SpineCalculus.LinkedTriangulation.IsBubbleStep.reflTransGen_isHStep`: a bubble step as a chain
  of H-steps.
-/

noncomputable section

open Relation

namespace SpineCalculus.LinkedTriangulation

variable {M : Type*} [TopologicalSpace M] [T2Space M]

/-- `Y` is, up to numbering, the result of a bubble in `X` at an edge of the link. -/
def IsBubbleStep (X Y : LinkedTriangulation M) : Prop :=
  ∃ s : X.BubbleSite, Nonempty (Carrying (Homeomorph.refl M) s.result Y)

variable {X Y : LinkedTriangulation M}

/-- A bubble step keeps the free vertices. -/
theorem IsBubbleStep.isFree_iff (h : X.IsBubbleStep Y) (p : M) : Y.IsFree p ↔ X.IsFree p := by
  obtain ⟨s, ⟨C⟩⟩ := h
  exact (C.isFree_apply_iff p).trans s.isFree_result_iff

/-- A bubble step without free vertices is a chain of H-steps in both directions. -/
theorem IsBubbleStep.reflTransGen_isHStep (h : X.IsBubbleStep Y) (hX : X.level = 0)
    (hY : Y.level = 0) {L : Set M} (hL : Knot.AmbientIsotopic L X.carrier)
    (hXY : Knot.AmbientIsotopic X.carrier Y.carrier) :
    ReflTransGen (IsHStep L) ⟨_, X.toHTriangulation hX⟩ ⟨_, Y.toHTriangulation hY⟩ ∧
      ReflTransGen (IsHStep L) ⟨_, Y.toHTriangulation hY⟩ ⟨_, X.toHTriangulation hX⟩ := by
  obtain ⟨s, ⟨C⟩⟩ := h
  have hY' : Y.carrier = s.result.carrier :=
    C.image_carrier.symm.trans (Set.image_id _)
  have hLY := hL.trans hXY
  have hLs : Knot.AmbientIsotopic L s.result.carrier := hY' ▸ hLY
  have hs : s.result.level = 0 := s.level_result.trans hX
  have hi := IsIsotopicTo.of_carrying C
  exact ⟨.head (b := ⟨_, s.result.toHTriangulation hs⟩)
    ⟨⟨hL, hLs⟩, .inr (.inr (.inr (.inr (.inr (.inl ⟨s.hMove hX⟩)))))⟩
      (.single ⟨⟨hLs, hLY⟩, .inl (hi.isIsotopic hs hY)⟩),
    .head (b := ⟨_, s.result.toHTriangulation hs⟩) ⟨⟨hLY, hLs⟩, .inl (hi.symm.isIsotopic hY hs)⟩
      (.single ⟨⟨hLs, hL⟩, .inr (.inr (.inr (.inr (.inr (.inr ⟨s.hMove hX⟩)))))⟩)⟩

end SpineCalculus.LinkedTriangulation

end
