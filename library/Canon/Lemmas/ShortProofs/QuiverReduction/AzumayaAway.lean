/-
Azumaya points on an open part of the spectrum.
-/
import Canon.Lemmas.ShortProofs.QuiverSheaf.AzumayaLocal
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Azumaya points on an open part of the spectrum

Let `Z' = Z[δ⁻¹]` and let `D` be a `Z'`-algebra.  Then `D` is Azumaya over a point of `Spec Z'` if
and only if it is so over that point of `Spec Z`.

* `ShortProofs.QuiverReduction.isAzumaya_atPrime_of_away`: the passage to `Spec Z`.
-/

noncomputable section

open scoped TensorProduct

namespace ShortProofs.QuiverReduction

/-- An algebra over `Z' = Z[δ⁻¹]` that is Azumaya over a point of `Spec Z'` is so over that point of
`Spec Z`. -/
theorem isAzumaya_atPrime_of_away {Z Z' D : Type*} [CommRing Z] [CommRing Z'] [Ring D]
    [Algebra Z Z'] [Algebra Z' D] [Algebra Z D] [IsScalarTower Z Z' D] (δ : Z)
    [IsLocalization.Away δ Z'] (p : Ideal Z') [p.IsPrime]
    (h : IsAzumaya (Localization.AtPrime p) (Localization.AtPrime p ⊗[Z'] D)) :
    IsAzumaya (Localization.AtPrime (p.comap (algebraMap Z Z')))
      (Localization.AtPrime (p.comap (algebraMap Z Z')) ⊗[Z] D) := by
  have := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization (Submonoid.powers δ)
    (Localization.AtPrime p) p
  let τ : Localization.AtPrime p ≃ₐ[Z] Localization.AtPrime (p.comap (algebraMap Z Z')) :=
    IsLocalization.algEquiv (p.comap (algebraMap Z Z')).primeCompl _ _
  let e₁ := IsLocalization.algebraTensorEquiv (Submonoid.powers δ) Z' (Localization.AtPrime p) D
  let e₂ := Algebra.TensorProduct.congr τ (AlgEquiv.refl : D ≃ₐ[Z] D)
  refine (QuiverSheaf.finite_and_isAzumaya_of_ringEquiv τ.toRingEquiv
    (e₁.toRingEquiv.trans e₂.toRingEquiv) fun r => ?_).2 h
  rfl

end ShortProofs.QuiverReduction

end
