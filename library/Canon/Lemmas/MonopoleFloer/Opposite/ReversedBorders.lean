/-
Borders of rigid trajectories of the blow-up which run backwards.
-/
import Canon.Lemmas.MonopoleFloer.Opposite.Datum
import Canon.Lemmas.MonopoleFloer.Signs.DecayingFramings
import Canon.Lemmas.MonopoleFloer.Signs.Velocity

/-!
# Borders of trajectories which run backwards

A border which orients a rigid trajectory of the blow-up orients the trajectory run backwards, too,
if its vectors decay at both ends.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.isRigidBorder_reverse`: these borders.
-/

open Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

/-- **Borders of rigid trajectories** can be run backwards. -/
theorem isRigidBorder_reverse {D : SliceDatum}
    (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
    {a b : MonopoleFloer.CriticalClass D.isLocalFrameOn D.field D.perturbation}
    {γ : ℝ → BlownUp D.Slice} (hγ : IsTrajectory D.isLocalFrameOn D.field D.perturbation a b γ)
    {x y : D.Point} (h₀ : TendsToPoint D.frame atBot γ x.1)
    (h₁ : TendsToPoint D.frame atTop γ y.1)
    {β : SingularInstanton.Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)}
    (hβ : IsRigidBorder D.isLocalFrameOn D.field D.perturbation γ β)
    (hψ : ∀ j, β.ψ j ∈ decayingPaths D.Slice) :
    IsRigidBorder D.opposite.isLocalFrameOn D.opposite.field D.opposite.perturbation
      (reversePath γ) (reverseBorder β) := by
  have h := D.areOpposite
  obtain ⟨h1, h2, h3⟩ := hβ
  refine ⟨(isFraming_decayingPaths_iff (D := D.opposite) (x := y.opposite) (y := x.opposite)
    (β := reverseBorder β)
    (h.isAdmissiblePerturbation D.isLocalFrameOn D.opposite.isLocalFrameOn hD)
    (h.isTrajectory D.isLocalFrameOn D.opposite.isLocalFrameOn hγ)
    (h.tendsToPoint tendsto_neg_atBot_atTop h₁) (h.tendsToPoint tendsto_neg_atTop_atBot h₀)
    fun j => reverseExtended_mem_decayingPaths (hψ j)).2 (isFraming_reverseBorder
      (h.pathOperator D.isLocalFrameOn D.opposite.isLocalFrameOn γ)
        ((isFraming_decayingPaths_iff hD hγ h₀ h₁ hψ).1 h1)), h2,
          fun i => (h3 i).trans_eq (congrFun ?_ i)⟩
  have h4 := h1.2.2.2.1 (-1) _ (velocity_mem_weightedPaths D.contMDiff_field D.field_ne_zero
    D.isTame hγ (hD.1 _ x.2) (hD.1 _ y.2) h₀ h₁)
  have h5 : reverseExtended (velocity (reversePath γ)) = (-1 : ℝ) • velocity γ := by
    rw [velocity_reversePath, ← neg_one_smul ℝ, isLinearMap_reverseExtended.map_smul,
      reverseExtended_reverseExtended]
  show β.Q (velocity γ) = -β.Q (reverseExtended (velocity (reversePath γ)))
  rw [h5, h4, neg_smul, one_smul, neg_neg]

end FurtherProofs.MonopoleKnot.SliceDatum
