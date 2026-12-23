/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.FixedModuleCone
import Canon.Lemmas.OblomkovRozansky.PushLocusForms
import Canon.Lemmas.OblomkovRozansky.RelativeAugmentation

/-!
# The augmentation on the forms fixed by the torus of a forgotten copy

Along a projection that forgets a copy of the Borel subgroup, an operator of the weight of `t` on
the forms on an invariant subset restricts to the forms that the torus of that copy fixes, a
module over the invariant forms downstairs. So does the augmentation of a relative Koszul model,
and the cone of its restriction is acyclic from every free factorisation downstairs.

## Main definitions

* `MatrixFactorization.BorelSpace.Projection.fixedEnd`: the restricted operator.
* `MatrixFactorization.RelativeAugmentation.fixedAugmentation`: the restricted augmentation.

## Main results

* `MatrixFactorization.RelativeAugmentation.isModuleHom_fixedAugmentation`.
* `MatrixFactorization.RelativeAugmentation.isTotallyAcyclicFrom_fixedAugmentation`.
-/

noncomputable section

open OblomkovRozansky TensorProduct

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}
  {S' : BorelSpace G R₀ n (ℓ + 1)} {S : BorelSpace G R₀ n ℓ}

namespace BorelSpace.Projection

variable (π : Projection S' S) {Z : SubMulAction (EquivGroup G n (ℓ + 1)) S'.Point} {W : Type*}
  [AddCommGroup W] [Module ℂ W] {ρ : ScaledTorus n (ℓ + 1) × ℤˣ →* Module.End ℂ W}
  {D : Module.End ℂ (S'.LocusForms Z W)}
  (hD : IntertwinesUpTo (S'.locusAction Z ρ) (S'.locusAction Z ρ) (degreeCharacter n (ℓ + 1) 1) D)

/-- An operator of the weight of `t` on the fixed forms. -/
def fixedEnd : Module.End ℂ (π.locusInvariants Z ρ) :=
  (π.isFixedPart_locusInvariants Z ρ).restrictEnd D
    ((π.isFixedPart_locusInvariants Z ρ).fixed_of_intertwinesUpTo
      (fun c => degreeCharacter_copyTorusHom π.copy 1 c) hD)

/-- The operator on the fixed forms is the operator. -/
theorem coe_fixedEnd (x : π.locusInvariants Z ρ) :
    (π.fixedEnd hD x : S'.LocusForms Z W) = D x :=
  (π.isFixedPart_locusInvariants Z ρ).map_restrictEnd D
    ((π.isFixedPart_locusInvariants Z ρ).fixed_of_intertwinesUpTo
      (fun c => degreeCharacter_copyTorusHom π.copy 1 c) hD) x

/-- It has the weight of `t`. -/
theorem intertwinesUpTo_fixedEnd :
    IntertwinesUpTo (π.locusInvariantsAction Z ρ) (π.locusInvariantsAction Z ρ)
      (degreeCharacter n ℓ 1) (π.fixedEnd hD) :=
  (π.isFixedPart_locusInvariants Z ρ).intertwinesUpTo
    (fun x => degreeCharacter_extendTorus π.copy 1 x) hD (π.coe_fixedEnd hD)

/-- It is semilinear over the invariant forms downstairs. -/
theorem isSemilinearFactor_fixedEnd {P₀ : S.InvariantForms}
    (hN : IsSemilinearFactor ScalarForms.parity S'.invariantCe (π.toMorphism.invariantComap P₀)
      D) :
    IsSemilinearFactor ScalarForms.parity S.invariantCe P₀ (π.fixedEnd hD) :=
  (π.isFixedPart_locusInvariants Z ρ).isSemilinearFactor π.toMorphism.invariantComap_parity
    π.toMorphism.invariantComap_invariantCe rfl hN (π.coe_fixedEnd hD)

end BorelSpace.Projection

namespace RelativeAugmentation

open BorelSpace

variable (π : Projection S' S) {Z Z₂ : SubMulAction (EquivGroup G n (ℓ + 1)) S'.Point} {ι : Type}
  [Fintype ι] [LinearOrder ι] {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
  [Module ℂ W] {P₀ : S.InvariantForms} {D : Module.End ℂ (S'.LocusForms Z W)}
  {ρ : ScaledTorus n (ℓ + 1) × ℤˣ →* Module.End ℂ W} {Φ : W ≃ₗ[ℂ] (Finset ι → V)}
  {row : ι → S'.leftInvariants}
  (hM : IsRelativeKoszulModel (π.toMorphism.invariantComap P₀) D ρ Φ row)
  (hP : IsRelativePresentation S' Z Z₂ row)

/-- The augmentation on the fixed forms. -/
def fixedAugmentation : π.locusInvariants Z ρ →ₗ[ℂ] π.locusInvariants Z₂ (bottomAction hM) :=
  (π.isFixedPart_locusInvariants Z₂ (bottomAction hM)).restrictModuleHom
    (π.isFixedPart_locusInvariants Z ρ) (intertwinesUpTo_augmentation hM hP)

/-- The fixed augmentation is the augmentation. -/
theorem coe_fixedAugmentation (x : π.locusInvariants Z ρ) :
    (fixedAugmentation π hM hP x : S'.LocusForms Z₂ V) = augmentation Φ hP x :=
  (π.isFixedPart_locusInvariants Z₂ (bottomAction hM)).map_restrictModuleHom
    (π.isFixedPart_locusInvariants Z ρ) (intertwinesUpTo_augmentation hM hP) x

/-- The fixed augmentation is a map of modules over the invariant forms downstairs. -/
theorem isModuleHom_fixedAugmentation :
    IsModuleHom (Ω := S.InvariantForms) (π.locusInvariantsAction Z ρ)
      (π.locusInvariantsAction Z₂ (bottomAction hM)) (π.fixedEnd hM.weight)
      (π.fixedEnd (intertwinesUpTo_bottomTotal hM hP)) (fixedAugmentation π hM hP) :=
  (π.isFixedPart_locusInvariants Z₂ (bottomAction hM)).isModuleHom_restrictModuleHom
    (π.isFixedPart_locusInvariants Z ρ) (π.coe_fixedEnd hM.weight)
    (π.coe_fixedEnd (intertwinesUpTo_bottomTotal hM hP)) (isModuleHom_augmentation hM hP)

/-- The cone of the fixed augmentation is acyclic from every free factorisation downstairs. -/
theorem isTotallyAcyclicFrom_fixedAugmentation {Q : Type*} [AddCommGroup Q] [Module ℂ Q]
    {ρQ : ScaledTorus n ℓ × ℤˣ →* Module.End ℂ Q}
    {DQ : Module.End ℂ (S.InvariantForms ⊗[ℂ] Q)} (hpar : ScalarForms.parity P₀ = P₀)
    (hρQ : ⨆ χ, weightVectors ρQ χ = ⊤)
    (hwQ : IntertwinesUpTo (tensorAction S.invariantAction ρQ)
      (tensorAction S.invariantAction ρQ) (degreeCharacter n ℓ 1) DQ)
    (hQ : IsSemilinearFactor ScalarForms.parity S.invariantCe P₀ DQ) :
    IsTotallyAcyclicFrom ScalarForms.parity (degreeCharacter n ℓ 1) ρQ DQ
      (moduleConeAction (ScalarForms.parity (I := Root n ℓ) (R := S.leftInvariants))
        (degreeCharacter n ℓ 1) (π.locusInvariantsAction Z₂ (bottomAction hM))
        (π.locusInvariantsAction Z ρ))
      (moduleConeOperator ScalarForms.parity (π.fixedEnd (intertwinesUpTo_bottomTotal hM hP))
        (π.fixedEnd hM.weight) (fixedAugmentation π hM hP)) :=
  (π.isFixedPart_locusInvariants Z₂ (bottomAction hM)).isTotallyAcyclicFrom_restrictModuleHom
    (π.isFixedPart_locusInvariants Z ρ) π.toMorphism.invariantComap_parity
    π.toMorphism.invariantComap_invariantCe rfl π.invariantComap_invariantAction
    (fun x => degreeCharacter_extendTorus π.copy 1 x)
    (fun c => degreeCharacter_copyTorusHom π.copy 1 c) ScalarForms.parity_parity parity_invariantCe
    (by rw [← π.toMorphism.invariantComap_parity, hpar]) parity_invariantAction
    (locusAction_smul _) (locusAction_smul _) (iSup_weightVectors_locusAction_bottom hM)
    (iSup_weightVectors_locusAction hM.diagonalisable) (intertwinesUpTo_bottomTotal hM hP)
    hM.weight (isSemilinearFactor_bottomTotal hM hP) hM.semilinear
    (isModuleHom_augmentation hM hP) (π.coe_fixedEnd (intertwinesUpTo_bottomTotal hM hP))
    (π.coe_fixedEnd hM.weight) iSup_weightVectors_invariantAction invariantAction_one hρQ hwQ
    ScalarForms.parity_parity parity_invariantCe hpar parity_invariantAction hQ
    (coneGrading Z Z₂ Φ) coneGrading_smul_const
    (fun i s x => coneAction_coneGrading hM _ i s x)
    (fun ω i j hij y => by rw [coneGrading_smul, (coneGrading Z Z₂ Φ).π_of_ne hij.ne, smul_zero])
    (fun i j hij x => coneOperator_low hM hP i j (by omega) x)
    (fun i x hx hx' => by
      simpa [sub_neg_eq_add] using
        coneOperator_exact hM hP i x hx (by simpa [← sub_eq_add_neg] using hx'))

end RelativeAugmentation

end MatrixFactorization
