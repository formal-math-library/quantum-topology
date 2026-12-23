import Canon.Lemmas.MainEquivalence.Groups.IsogenyLie

/-!
# Groups isogenous to semisimple ones

## Main results

* `MainEquivalence.IsIsogeny.isKilling`
-/

noncomputable section

open HopfAlgebra

universe u

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H₁ H₂ : Type u} [CommRing H₁]
  [HopfAlgebra k H₁] [ConnectedSpace (PrimeSpectrum H₁)] [CommRing H₂] [HopfAlgebra k H₂]
  [ConnectedSpace (PrimeSpectrum H₂)] {X₁ X₂ : Type u} [AddCommGroup X₁] [Module.Free ℤ X₁]
  [Module.Finite ℤ X₁] [AddCommGroup X₂] [Module.Free ℤ X₂] [Module.Finite ℤ X₂]
  {P₁ : Pinning k H₁ X₁} {P₂ : Pinning k H₂ X₂} {φ : H₂ →ₐc[k] H₁} {f : X₂ →+ X₁}

/-- **A reductive group isogenous to a semisimple one is semisimple.** -/
theorem IsIsogeny.isKilling (h : IsIsogeny P₁ P₂ φ f) (h₁ : IsReductive k H₁)
    (h₂ : IsReductive k H₂) [LieAlgebra.IsKilling k (PointDerivation k H₂)] :
    LieAlgebra.IsKilling k (PointDerivation k H₁) :=
  LieAlgebra.isKilling_of_equiv (LieEquiv.ofBijective _ (h.bijective_map h₁ h₂)).symm

end MainEquivalence

end
