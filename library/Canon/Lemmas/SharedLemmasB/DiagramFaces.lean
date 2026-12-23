import Canon.Lemmas.StateCircles.CableFaces
import Canon.Skein.Teichmuller.Fock.RibbonGraph

/-!
# Faces of a diagram recorded by darts are the faces of its combinatorial map

A link diagram recorded by darts has a quarter turn counterclockwise at its crossings and an
involution along its arcs, and so is a combinatorial map. `CombinatorialMap.facePerm` goes along a
dart and turns clockwise: it keeps a face on the left. `StateCircles.Cable.baseFacePerm` goes
along a dart and turns counterclockwise: it keeps a face on the right. Hence the second is the
first for the mirror image of the diagram, and on one and the same diagram the two run through the
same faces, in opposite directions and on opposite darts.
-/

namespace SharedLemmasB.DiagramFaces

open StateCircles.Cable

variable {H : Type} [Fintype H] [DecidableEq H] {α a b : H → H} {t : H → Bool}
  (h : IsBase α a b t)

/-- The combinatorial map of a diagram recorded by darts, with the quarter turn counterclockwise
at the crossings as its rotation. -/
def diagramMap : CombinatorialMap where
  H := H
  rot := baseRotPerm h
  opp := baseEdgePerm h
  opp_opp := h.α_α
  opp_ne := h.α_ne

/-- The combinatorial map of the mirror image, in which the rotation is the quarter turn
clockwise. -/
def mirrorMap : CombinatorialMap :=
  { diagramMap h with rot := (baseRotPerm h).symm }

/-- The face steps of a diagram are those of the combinatorial map of its mirror image. -/
theorem facePerm_mirrorMap : (mirrorMap h).facePerm = baseFacePerm h := rfl

/-- On one diagram the two face steps are inverse to each other, up to passing from a dart to the
opposite one. -/
theorem facePerm_diagramMap :
    (diagramMap h).facePerm = baseEdgePerm h * (baseFacePerm h)⁻¹ * (baseEdgePerm h)⁻¹ := by
  rw [baseFacePerm, mul_inv_rev, mul_assoc, mul_assoc, mul_inv_cancel_left]
  refine congrArg ((baseRotPerm h)⁻¹ * ·) (Equiv.ext fun d => ?_)
  exact (Equiv.symm_apply_eq _).2 (h.α_α d).symm |>.symm

/-- Two darts have the same face on their right exactly when the opposite darts have the same face
on their left. -/
theorem sameCycle_facePerm_iff (d e : H) :
    (diagramMap h).facePerm.SameCycle (α d) (α e) ↔ (baseFacePerm h).SameCycle d e := by
  have hα (x : H) : (baseEdgePerm h)⁻¹ (α x) = x := (baseEdgePerm h).symm_apply_apply x
  have key : (baseEdgePerm h * (baseFacePerm h)⁻¹ * (baseEdgePerm h)⁻¹).SameCycle (α d) (α e) ↔
      (baseFacePerm h).SameCycle d e := by
    rw [Equiv.Perm.sameCycle_conj, Equiv.Perm.sameCycle_inv, hα, hα]
  exact facePerm_diagramMap h ▸ key

end SharedLemmasB.DiagramFaces
