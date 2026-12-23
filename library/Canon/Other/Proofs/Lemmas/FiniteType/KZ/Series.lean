import Canon.Other.Proofs.Lemmas.FiniteType.KZ.GroupLike
import Canon.Other.Proofs.Lemmas.FiniteType.KZ.WordRepresentation

/-!
# The coefficients of the associator of the KZ equation

The associator of two elements of a nilpotent space is the KZ series evaluated at them, and that
series is group-like.
-/

noncomputable section

namespace Canon.FiniteType

open Finset NilpotentODE

namespace KZ

theorem evaluatesPhi_phiCoeff : EvaluatesPhi phiCoeff :=
  fun _ _ _ _ _ _ _ _ h hA hB => phi_eq_sum_phiCoeff h hA hB

theorem phiCoeff_eq_coeff : phiCoeff = coeff :=
  funext (evaluatesPhi_phiCoeff.eq_coeff phiCoeff_singleton fun _ => phiCoeff_of_isConvergent)

/-- The associator of two elements of a nilpotent space is the sum of their products along words
with the coefficients of Le and Murakami. -/
theorem phi_eq_sum {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]
    {I : Submodule ℂ 𝔸} {n : ℕ} {A B : 𝔸} (h : IsNilpotentSpace I n) (hA : A ∈ I) (hB : B ∈ I) :
    phi A B = ∑ k ∈ range n, ∑ f : Fin k → Fin 2,
      coeff (List.ofFn f) • (List.ofFn fun i => ![A, B] (f i)).prod := by
  rw [← phiCoeff_eq_coeff]
  exact phi_eq_sum_phiCoeff h hA hB

end KZ

/-- The KZ series is group-like. -/
theorem isGroupLike_kzSeries : FreeSeries.IsGroupLike kzSeries :=
  KZ.evaluatesPhi_phiCoeff.isGroupLike_coeff KZ.phiCoeff_singleton
    (fun _ => KZ.phiCoeff_of_isConvergent) KZ.phiCoeff_nil

end Canon.FiniteType
