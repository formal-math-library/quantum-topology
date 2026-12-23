/-
The normalised integral of a connected sum of knots, among open diagrams.
-/
import Canon.Kontsevich.LoopExpansion
import Canon.Lemmas.Kontsevich.FramedKnotInvariant
import Canon.Lemmas.Kontsevich.Nu
import Canon.Lemmas.Kontsevich.Sum.Final
import Canon.Lemmas.RingTheory.GradedCompletionLogExp
import Canon.Lemmas.SkeinStructure.LoopExpansion.WheeledLog
import Canon.Lemmas.SkeinStructure.Interface.OpenIntegral

/-!
# The normalised integral of a connected sum

The framed integral of a Morse knot with framing zero, divided by that of the hump, is
multiplicative under connected sum, so its logarithm among open diagrams is additive.

## Main results

* `SkeinStructure.LoopExpansion.normalized_mul_of_isConnectedSum`: multiplicativity.
* `SkeinStructure.LoopExpansion.completedWheeling_openLogIntegral`: the logarithm of `Z` under
  the Wheeling map.
* `SkeinStructure.LoopExpansion.openLogIntegral_add_of_isConnectedSum`: additivity.
-/

open scoped Manifold

noncomputable section

namespace SkeinStructure.LoopExpansion

open Kontsevich

variable {K K₁ K₂ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}

/-- The framed integral with framing zero, divided by that of the hump, is the lift of the unframed
integral multiplied by the integral of the hump. -/
theorem normalized_eq_toFramed (hK : K.IsMorse) :
    finalFramedIntegral K 0 * Ring.inverse (finalFramedIntegral hump 0) =
      framedIntegral.toFramed (integral hump * finalIntegral K) := by
  have h : ∀ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      L.IsMorse → finalFramedIntegral L 0 = framedIntegral.toFramed (finalIntegral L) := by
    intro L hL
    rw [finalFramedIntegral_eq_mul, framedIntegral_knot_zero, finalIntegral, finalIntegral.extend,
      if_pos hL, framedIntegral_knot_zero, ← framedIntegral.toFramed_ringInverse
        (isUnit_integral hump), ← framedIntegral.toFramed_pow, ← framedIntegral.toFramed_mul,
      mul_comm]
    rfl
  have hH : finalIntegral hump * integral hump = 1 := by
    rw [finalIntegral, finalIntegral.extend, if_pos Invariance.isMorse_hump]
    change Ring.inverse (integral hump) ^ (numCritical hump 0 / 2) * integral hump *
      integral hump = 1
    rw [Invariance.numCritical_hump, show (4 / 2 : ℕ) = 2 from rfl, pow_two, mul_assoc, mul_assoc,
      ← mul_assoc (Ring.inverse (integral hump)) (integral hump) (integral hump),
      Ring.inverse_mul_cancel _ (isUnit_integral hump), one_mul,
      Ring.inverse_mul_cancel _ (isUnit_integral hump)]
  have hu : IsUnit (framedIntegral.toFramed (finalIntegral hump)) :=
    IsUnit.of_mul_eq_one (framedIntegral.toFramed (integral hump)) <| by
      rw [← framedIntegral.toFramed_mul, hH, framedIntegral.toFramed_one]
  rw [h K hK, h hump Invariance.isMorse_hump,
    ← mul_one (Ring.inverse (framedIntegral.toFramed (finalIntegral hump))),
    ← framedIntegral.toFramed_one, ← hH, framedIntegral.toFramed_mul,
    Ring.inverse_mul_cancel_left _ _ hu, mul_comm, ← framedIntegral.toFramed_mul]

/-- **The normalised framed integral is multiplicative under connected sum.** -/
theorem normalized_mul_of_isConnectedSum (h₁ : K₁.IsMorse) (h₂ : K₂.IsMorse) (hK : K.IsMorse)
    (h : Knot.IsConnectedSum K₁ K₂ K) :
    finalFramedIntegral K 0 * Ring.inverse (finalFramedIntegral hump 0) =
      finalFramedIntegral K₁ 0 * Ring.inverse (finalFramedIntegral hump 0) *
        (finalFramedIntegral K₂ 0 * Ring.inverse (finalFramedIntegral hump 0)) := by
  rw [normalized_eq_toFramed hK, normalized_eq_toFramed h₁, normalized_eq_toFramed h₂,
    ← framedIntegral.toFramed_mul, finalIntegral_eq_of_isConnectedSum h₁ h₂ hK h]
  congr 1
  ring

variable (K) in
/-- For a Morse knot the Wheeling map takes `log Z` to the logarithm, for the connected sum, of the
normalised integral. -/
theorem completedWheeling_openLogIntegral (hK : K.IsMorse) :
    Jacobi.completedWheeling ℂ (openLogIntegral K) =
      GradedCompletion.log (Jacobi.ofCompletedChordSpace ℂ
        (finalFramedIntegral K 0 * Ring.inverse (finalFramedIntegral hump 0))) := by
  rw [openLogIntegral_eq, completedWheeling_log]
  congr 1
  change Jacobi.completedSymmetrization ℂ
    (Jacobi.wheelingEquiv ℂ ((Jacobi.wheelingEquiv ℂ).symm _)) = _
  rw [LinearEquiv.apply_symm_apply, normalizedOpenIntegral_eq K hK,
    completedSymmetrization_symmetrizationInverse]

variable (K) in
/-- For a Morse knot the logarithm is the inverse wheeling of the preimage, under the
symmetrization, of the logarithm for the connected sum. -/
theorem openLogIntegral_eq_wheelingEquiv_symm (hK : K.IsMorse) :
    openLogIntegral K = (Jacobi.wheelingEquiv ℂ).symm (symmetrizationInverse
      (GradedCompletion.log (Jacobi.ofCompletedChordSpace ℂ
        (finalFramedIntegral K 0 * Ring.inverse (finalFramedIntegral hump 0))))) :=
  completedWheeling_injective ℂ <| by
    rw [completedWheeling_openLogIntegral K hK]
    change _ = Jacobi.completedSymmetrization ℂ
      (Jacobi.wheelingEquiv ℂ ((Jacobi.wheelingEquiv ℂ).symm _))
    rw [LinearEquiv.apply_symm_apply]
    exact (LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective (Jacobi.completedSymmetrization ℂ)
      (Jacobi.completedSymmetrization_bijective ℂ)) _).symm

/-- **The logarithm among open diagrams is additive under connected sum.** -/
theorem openLogIntegral_add_of_isConnectedSum (h₁ : K₁.IsMorse) (h₂ : K₂.IsMorse)
    (hK : K.IsMorse) (h : Knot.IsConnectedSum K₁ K₂ K) :
    openLogIntegral K = openLogIntegral K₁ + openLogIntegral K₂ := by
  have h0 : ∀ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      GradedCompletion.component _ 0 (Jacobi.ofCompletedChordSpace ℂ
        (finalFramedIntegral L 0 * Ring.inverse (finalFramedIntegral hump 0))) = 1 := by
    intro L
    rw [Jacobi.component_ofCompletedChordSpace, ChordDiagram.Space.Completed.mul_apply_zero,
      finalFramedIntegral_apply_zero, ChordDiagram.Space.Completed.ringInverse_apply_zero
        (finalFramedIntegral_apply_zero hump 0), one_mul, Jacobi.ofChordSpace_one]
  refine completedWheeling_injective ℂ ?_
  rw [map_add, completedWheeling_openLogIntegral _ hK, completedWheeling_openLogIntegral _ h₁,
    completedWheeling_openLogIntegral _ h₂, normalized_mul_of_isConnectedSum h₁ h₂ hK h,
    Jacobi.ofCompletedChordSpace_mul, GradedCompletion.log_mul (h0 K₁) (h0 K₂) (mul_comm _ _)]

end SkeinStructure.LoopExpansion

end
