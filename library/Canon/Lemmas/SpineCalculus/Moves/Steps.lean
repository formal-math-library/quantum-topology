/-
Flips and bubbles as the steps of linked triangulations.
-/
import Canon.Lemmas.SpineCalculus.Moves.Bubble.Isotopy
import Canon.Lemmas.SpineCalculus.Moves.Bubble.Step
import Canon.Lemmas.SpineCalculus.Moves.Flip.Step

/-!
# Flips and bubbles

The steps of linked triangulations within one level are the 2–3 flips and the bubbles at edges of
the link. They keep the free vertices and the isotopy class of the link, and without free vertices
they are chains of H-steps.

## Main definitions

* `SpineCalculus.LinkedTriangulation.IsStep X Y`: a flip step or a bubble step.

## Main results

* `SpineCalculus.LinkedTriangulation.isStepRelation_isStep`: the properties of steps.
-/

noncomputable section

namespace SpineCalculus.LinkedTriangulation

variable {M : Type*} [TopologicalSpace M] [T2Space M]

/-- A 2–3 flip or a bubble at an edge of the link, up to numbering. -/
def IsStep (X Y : LinkedTriangulation M) : Prop :=
  X.IsFlipStep Y ∨ X.IsBubbleStep Y

/-- A bubble step keeps the isotopy class of the link. -/
theorem IsBubbleStep.ambientIsotopic {X Y : LinkedTriangulation M} (h : X.IsBubbleStep Y) :
    Knot.AmbientIsotopic X.carrier Y.carrier := by
  obtain ⟨s, ⟨C⟩⟩ := h
  rw [← C.image_carrier]
  exact s.ambientIsotopic_result.trans (by simpa using Knot.AmbientIsotopic.refl _)

/-- Flips and bubbles are steps as the induction asks. -/
theorem isStepRelation_isStep : IsStepRelation (M := M) IsStep where
  isFree_iff h p := h.elim (fun h => h.isFree_iff p) fun h => h.isFree_iff p
  ambientIsotopic h := h.elim IsFlipStep.ambientIsotopic IsBubbleStep.ambientIsotopic
  isHStep hX hY _ h hL :=
    h.elim (fun h => (h.reflTransGen_isHStep hX hY hL).1)
      fun h => (h.reflTransGen_isHStep hX hY hL h.ambientIsotopic).1
  isHStep_back hX hY _ h hL :=
    h.elim (fun h => (h.reflTransGen_isHStep hY hX (hL.trans h.ambientIsotopic.symm)).2)
      fun h => (h.reflTransGen_isHStep hY hX (hL.trans h.ambientIsotopic.symm) h.ambientIsotopic).2

end SpineCalculus.LinkedTriangulation

end
