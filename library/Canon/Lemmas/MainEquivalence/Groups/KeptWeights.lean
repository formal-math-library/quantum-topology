import Canon.Lemmas.MainEquivalence.Groups.ProductWeights

/-!
# Maps of groups that keep highest weights

Along an isogeny of connected reductive groups, or the projection of a product to a factor, the
irreducible representations restrict to irreducible ones.

## Main definitions and results

* `MainEquivalence.KeepsHighestWeights`: such maps of groups.
* `MainEquivalence.IsIsogeny.keepsHighestWeights`,
  `MainEquivalence.IsProduct.keepsHighestWeights_left`,
  `MainEquivalence.IsProduct.keepsHighestWeights_right`
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra
open FDComod (includeLeftBialgHom includeRightBialgHom)
open scoped TensorProduct

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] {X₁ X₂ : Type u} [AddCommGroup X₁] [Module.Free ℤ X₁] [Module.Finite ℤ X₁]
  [AddCommGroup X₂] [Module.Free ℤ X₂] [Module.Finite ℤ X₂]

/-- The irreducible representations of the second group restrict to irreducible ones of the first,
with the images under `f` of the highest weights. -/
def KeepsHighestWeights (P₁ : Pinning k H₁ X₁) (P₂ : Pinning k H₂ X₂) (φ : H₂ →ₐc[k] H₁)
    (f : X₂ →+ X₁) : Prop :=
  ∀ ⦃V : FDComod.{u, u} k H₂⦄, Simple V → ∀ ⦃μ : X₂⦄, P₂.toBorelTorus.IsHighestWeight V μ →
    Simple ((FDComod.corestrict φ.toCoalgHom).obj V) ∧ P₁.toBorelTorus.IsHighestWeight
      ((FDComod.corestrict φ.toCoalgHom).obj V) (f μ)

theorem IsIsogeny.keepsHighestWeights [CharZero k] [ConnectedSpace (PrimeSpectrum H₁)]
    [ConnectedSpace (PrimeSpectrum H₂)] {P₁ : Pinning k H₁ X₁} {P₂ : Pinning k H₂ X₂}
    {φ : H₂ →ₐc[k] H₁} {f : X₂ →+ X₁} (h : IsIsogeny P₁ P₂ φ f) (h₂ : IsReductive k H₂)
    (h₁ : IsReductive k H₁) : KeepsHighestWeights P₁ P₂ φ f :=
  fun _ hV _ hμ => simple_corestrict_of_isIsogeny h h₂ h₁ hV hμ

variable {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P₁ : Pinning k H₁ X₁}
  {P₂ : Pinning k H₂ X₂} {P : Pinning k (H₁ ⊗[k] H₂) X} {j₁ : X₁ →+ X} {j₂ : X₂ →+ X}

theorem IsProduct.keepsHighestWeights_left (h : IsProduct P₁ P₂ P j₁ j₂) :
    KeepsHighestWeights P P₁ (includeLeftBialgHom k H₁ H₂) j₁ :=
  fun _ hV _ hμ => h.simple_corestrict_left hV hμ

theorem IsProduct.keepsHighestWeights_right (h : IsProduct P₁ P₂ P j₁ j₂) :
    KeepsHighestWeights P P₂ (includeRightBialgHom k H₁ H₂) j₂ :=
  fun _ hV _ hμ => h.simple_corestrict_right hV hμ

end MainEquivalence

end
