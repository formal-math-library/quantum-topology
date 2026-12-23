import Canon.Lemmas.MainEquivalence.Groups.IsogenyLie
import Canon.Lemmas.MainEquivalence.Isogeny.ConstantComplement

/-!
# Relative determinants of runs along an isogeny

The differential of an isogeny in characteristic zero is bijective.  So the relative determinants of
the runs of a chain of modifications are those of the induced chain.

## Main definitions

* `MainEquivalence.LieRetraction.ofBijective`: the inverse of a bijective differential.
* `MainEquivalence.IsIsogeny.detTransfer`: isogenies keep relative determinants.
-/

noncomputable section

universe u w

open HopfAlgebra LanglandsStatement

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}

/-- The inverse of a bijective differential is a retraction of it. -/
def LieRetraction.ofBijective (hφ : Function.Bijective (PointDerivation.map φ)) :
    LieRetraction φ where
  map := (lieEquiv hφ).toLinearMap
  map_lieMap := (LinearEquiv.ofBijective (lieMap φ) hφ).symm_apply_apply
  coact_ker v hv := by
    obtain rfl : v = 0 := (lieEquiv hφ).map_eq_zero_iff.1 hv
    rw [map_zero, map_zero, TensorProduct.zero_tmul]

/-- **Isogenies keep relative determinants.** -/
def IsIsogeny.detTransfer [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H₁)]
    [ConnectedSpace (PrimeSpectrum H₂)] {Λ₁ Λ₂ : Type u} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁]
    [Module.Finite ℤ Λ₁] [AddCommGroup Λ₂] [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂]
    {P₁ : Pinning k H₁ Λ₁} {P₂ : Pinning k H₂ Λ₂} {f : Λ₂ →+ Λ₁} (h : IsIsogeny P₁ P₂ φ f)
    (h₁ : IsReductive k H₁) (h₂ : IsReductive k H₂) : DetTransfer.{u, w} φ :=
  (LieRetraction.ofBijective (h.bijective_map h₁ h₂)).detTransfer h₁ h₂

end MainEquivalence

end
