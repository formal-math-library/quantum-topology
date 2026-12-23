/-
The Kontsevich integral among open diagrams by its defining equations.
-/
import Canon.Kontsevich.LoopExpansion
import Canon.Lemmas.SkeinStructure.LoopExpansion.MorsePosition

/-!
# The integral among open diagrams by its defining equations

The three forms of the Kontsevich integral among open diagrams are read off through the equations
of this file.

## Main results

* `SkeinStructure.openIntegral_eq`, `SkeinStructure.normalizedOpenIntegral_eq`: the values on a
  Morse knot.
* `SkeinStructure.openLogIntegral_eq`: the defining equation of the logarithm.
* `SkeinStructure.completedSymmetrization_openIntegral`,
  `SkeinStructure.completedSymmetrization_symmetrizationInverse`: their symmetrizations.
-/

open scoped Manifold
open Kontsevich

noncomputable section

namespace SkeinStructure

variable (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)

/-- The inverse of the symmetrization is a right inverse. -/
theorem completedSymmetrization_symmetrizationInverse
    (x : GradedCompletion
      (Jacobi.TangleSpace.degreePart ℂ fun _ : Unit => Jacobi.SiteKind.circle)) :
    Jacobi.completedSymmetrization ℂ (symmetrizationInverse x) = x :=
  (LinearEquiv.ofBijective (Jacobi.completedSymmetrization ℂ)
    (Jacobi.completedSymmetrization_bijective ℂ)).apply_symm_apply x

/-- On a Morse knot the integral among open diagrams is `χ⁻¹` of the final framed integral with
framing zero. -/
theorem openIntegral_eq (hK : K.IsMorse) :
    openIntegral K =
      symmetrizationInverse (Jacobi.ofCompletedChordSpace ℂ (finalFramedIntegral K 0)) := by
  rw [openIntegral, LoopExpansion.framedLinkIntegral_mk_of_isMorse hK]

/-- On a Morse knot the normalised integral is `χ⁻¹` of the quotient by the value on the hump. -/
theorem normalizedOpenIntegral_eq (hK : K.IsMorse) :
    normalizedOpenIntegral K = symmetrizationInverse (Jacobi.ofCompletedChordSpace ℂ
      (finalFramedIntegral K 0 * Ring.inverse (finalFramedIntegral hump 0))) := by
  rw [normalizedOpenIntegral, LoopExpansion.framedLinkIntegral_mk_of_isMorse hK]

/-- The logarithm is taken after the inverse of the Wheeling isomorphism. -/
theorem openLogIntegral_eq :
    openLogIntegral K =
      GradedCompletion.log ((Jacobi.wheelingEquiv ℂ).symm (normalizedOpenIntegral K)) :=
  rfl

/-- For a Morse knot the integral among open diagrams symmetrizes to the final framed integral. -/
theorem completedSymmetrization_openIntegral (hK : K.IsMorse) :
    Jacobi.completedSymmetrization ℂ (openIntegral K) =
      Jacobi.ofCompletedChordSpace ℂ (finalFramedIntegral K 0) := by
  rw [openIntegral_eq K hK, completedSymmetrization_symmetrizationInverse]

end SkeinStructure

end
