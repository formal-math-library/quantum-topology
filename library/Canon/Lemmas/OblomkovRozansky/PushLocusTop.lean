/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.FixedAugmentation
import Canon.Lemmas.OblomkovRozansky.FreeLocus

/-!
# A pushed factorisation as fixed forms on the whole space

The free module of a factorisation pushed along a projection is carried bijectively onto the
forms on the whole space upstairs that the torus of the forgotten copy fixes. This starts every
chain of augmentations out of a convolution.

## Main definitions

* `MatrixFactorization.BorelSpace.Projection.pushLocusTop`.

## Main results

* `MatrixFactorization.BorelSpace.Projection.isModuleHom_pushLocusTop`.
* `MatrixFactorization.BorelSpace.Projection.isTotallyAcyclicFrom_pushLocusTop`.
-/

noncomputable section

open OblomkovRozansky TensorProduct

namespace MatrixFactorization.BorelSpace.Projection

open EquivariantFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}
  {S' : BorelSpace G R₀ n (ℓ + 1)} {S : BorelSpace G R₀ n ℓ} (π : Projection S' S)
  {F : S.Point → ℂ} {X : MixedFactorization S' fun z => F (π.toMorphism.toFun z)}
  {Y : MixedFactorization S F} (e : Y ≅ π.pushObj X) (hY : Y.LeftTrivial)
  (hX : X.LeftTrivial) (hF : (fun z => F (π.toMorphism.toFun z)) ∈ S'.leftInvariants)

/-- The free module of the pushed factorisation in the fixed forms on the whole space. -/
def pushLocusTop : S.InvariantForms ⊗[ℂ] Y.carrier →ₗ[ℂ] π.locusInvariants ⊤ X.generatorAction :=
  (π.isFixedPart_locusInvariants ⊤ X.generatorAction).restrictModuleHom
    (π.isFixedPart_pushFree e hY hX) (isModuleHom_toLocus hX hF ⊤).intertwines

/-- It is the inclusion followed by the class. -/
theorem coe_pushLocusTop (x : S.InvariantForms ⊗[ℂ] Y.carrier) :
    (π.pushLocusTop e hY hX hF x : S'.LocusForms ⊤ X.carrier) =
      S'.toLocus ⊤ X.carrier (π.pushFree e hY hX x) :=
  (π.isFixedPart_locusInvariants ⊤ X.generatorAction).map_restrictModuleHom
    (π.isFixedPart_pushFree e hY hX) (isModuleHom_toLocus hX hF ⊤).intertwines x

/-- It is a map of modules over the invariant forms downstairs. -/
theorem isModuleHom_pushLocusTop :
    IsModuleHom (Ω := S.InvariantForms) Y.freeAction
      (π.locusInvariantsAction ⊤ X.generatorAction) (freeTotal hY)
      (π.fixedEnd (intertwinesUpTo_locusTotal hX hF ⊤)) (π.pushLocusTop e hY hX hF) :=
  (π.isFixedPart_locusInvariants ⊤ X.generatorAction).isModuleHom_restrictModuleHom
    (π.isFixedPart_pushFree e hY hX) (π.pushFree_freeTotal e hY hX)
    (π.coe_fixedEnd (intertwinesUpTo_locusTotal hX hF ⊤)) (isModuleHom_toLocus hX hF ⊤)

/-- It is bijective. -/
theorem pushLocusTop_bijective : Function.Bijective (π.pushLocusTop e hY hX hF) := by
  have hinj : Function.Injective (S'.toLocus ⊤ X.carrier) := (injective_iff_map_eq_zero _).2
    fun x hx => tensorToForms_injective ((funext fun T => funext fun z =>
      toLocus_eq_zero_iff.1 hx T z trivial).trans (map_zero _).symm)
  refine ⟨fun x x' h => (π.isFixedPart_pushFree e hY hX).injective (hinj ?_), fun y => ?_⟩
  · rw [← coe_pushLocusTop π e hY hX hF, ← coe_pushLocusTop π e hY hX hF, h]
  obtain ⟨x', hx'⟩ := (S'.vanishingForms ⊤ X.carrier).mkQ_surjective y.1
  obtain ⟨x, rfl⟩ := (π.isFixedPart_pushFree e hY hX).mem_range_of_fixed (y := x') fun c => hinj <| by
    rw [← locusAction_toLocus, hx']
    exact (π.isFixedPart_locusInvariants ⊤ X.generatorAction).fixed y c
  exact ⟨x, Subtype.ext ((coe_pushLocusTop π e hY hX hF x).trans hx')⟩

/-- Its cone is acyclic. -/
theorem isTotallyAcyclicFrom_pushLocusTop {Q : Type*} [AddCommGroup Q] [Module ℂ Q]
    {ρQ : ScaledTorus n ℓ × ℤˣ →* Module.End ℂ Q}
    {DQ : Module.End ℂ (S.InvariantForms ⊗[ℂ] Q)} :
    IsTotallyAcyclicFrom ScalarForms.parity (degreeCharacter n ℓ 1) ρQ DQ
      (moduleConeAction (ScalarForms.parity (I := Root n ℓ) (R := S.leftInvariants))
        (degreeCharacter n ℓ 1) (π.locusInvariantsAction ⊤ X.generatorAction) Y.freeAction)
      (moduleConeOperator ScalarForms.parity (π.fixedEnd (intertwinesUpTo_locusTotal hX hF ⊤))
        (freeTotal hY) (π.pushLocusTop e hY hX hF)) :=
  isTotallyAcyclicFrom_of_bijective ScalarForms.parity_parity
    (π.isModuleHom_pushLocusTop e hY hX hF) (π.pushLocusTop_bijective e hY hX hF)

end MatrixFactorization.BorelSpace.Projection
