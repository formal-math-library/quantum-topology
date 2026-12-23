/-
Data of symplectic Khovanov cohomology for no strands.
-/
import Canon.Lemmas.SymplecticKhovanov.InvariantModels
import Canon.SymplecticKhovanov.Invariant.Data

/-!
# Data for no strands

The slice for no strands is a point, which is its own nested matching.

## Main definitions

* `SymplecticKhovanov.Models.emptyData m`: the data with the grading `m`.
-/

open Set EmbeddedKahler Braid

noncomputable section

namespace SymplecticKhovanov.Models

attribute [local instance] subsingleton_slice_zero

/-- Data for no strands, with the grading `m`. -/
def emptyData (m : ℤ) : InvariantData 0 (1 : BraidGroup 0) where
  points := fun k => k.elim0
  strictMono := fun a => a.elim0
  sum_eq_zero := by simp
  lagrangian := univ
  isNestedMatchingLagrangian := ⟨fun a => a.elim0, rfl⟩
  grading := fun _ => (m : ℝ)
  isGrading := ⟨continuousOn_const, fun y _ =>
    (hasSquaredPhase_exp_iff rfl (fibreVolume_zero y) _ _).2 ⟨m, rfl⟩⟩
  loop := fun _ k => k.elim0
  isBraidLoop := isBraidLoop_zero _ _ _
  radius := 1
  rescaling := 1
  transport := fun _ _ => 0
  isRescaledTransport :=
    isRescaledTransport_slice_zero _ (fun _ => by simp [fibre_zero]) one_pos one_pos
  norm_sq_le_radius := fun y _ => by simp [Subsingleton.elim y 0]
  transportedGrading := fun _ _ => (m : ℝ)
  continuousOn_transportedGrading := continuousOn_const
  transportedGrading_zero := fun _ _ => rfl
  hasSquaredPhase := fun _ _ _ _ =>
    (hasSquaredPhase_exp_iff rfl (fibreVolume_zero _) _ _).2 ⟨m, rfl⟩
  imageGrading := fun _ => (m : ℝ)
  imageGrading_eq := fun _ _ => rfl
  floer := pointFloer (by simp [fibre_zero]) fibreVolume_zero _ _ (fun _ => ⟨m, rfl⟩)
    fun _ => ⟨m, rfl⟩

end SymplecticKhovanov.Models
