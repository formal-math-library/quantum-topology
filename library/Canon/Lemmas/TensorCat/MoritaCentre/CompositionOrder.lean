/-
The order of composition in a dual category matters for the Drinfeld centre.
-/
import Canon.Lemmas.Agreement.Morita.DoubleDualReversed
import Canon.Lemmas.TensorCat.IndecomposableModule
import Canon.Lemmas.TensorCat.StrongFrobenius.Regular

/-!
# The dual category with the other order of composition

The Drinfeld centre of a fusion category `C` is that of its dual categories when their tensor
product is the opposite composition `F ⊗ G = G ∘ F`. For `F ⊗ G = F ∘ G` this fails, and so does
its converse. The examples are graded vector spaces of the group with three elements, twisted by
the carry cocycle, and the same category with the opposite tensor product.

* `TensorCat.MoritaCentre.exists_moduleEnd_not_isBraidedEquivalent`: a dual category in this order
  whose centre is another one.
* `TensorCat.MoritaCentre.exists_forall_not_isTensorEquivalent_moduleEnd`: a fusion category that
  is none of its own dual categories in this order.
-/

universe u v

namespace TensorCat.MoritaCentre

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalOpposite groupCohomology
open RefAgreement

/-- **Morita invariance of the centre needs the opposite composition.** Over the complex numbers
there are fusion categories `C` and `D` such that `D` is tensor equivalent to the module
endofunctors of the indecomposable module category `C` over itself, with the tensor product
`F ⊗ G = F ∘ G`, and the Drinfeld centres of `C` and `D` are not braided equivalent. -/
theorem exists_moduleEnd_not_isBraidedEquivalent :
    ∃ ω ω' : mulCocycles₃ (Multiplicative (ZMod 3)) ℂˣ,
      IsFusion ℂ (VecG ℂ ω) ∧ IsFusion ℂ (VecG ℂ ω') ∧
      IsIndecomposableModuleCategory (VecG ℂ ω) (VecG ℂ ω) ∧
      IsTensorEquivalent ℂ (VecG ℂ ω') (ModuleEnd ℂ (VecG ℂ ω) (VecG ℂ ω)) ∧
      ¬ ∃ (_ : Preadditive (DrinfeldCenter (VecG ℂ ω))) (_ : Linear ℂ (DrinfeldCenter (VecG ℂ ω)))
        (_ : Preadditive (DrinfeldCenter (VecG ℂ ω')))
        (_ : Linear ℂ (DrinfeldCenter (VecG ℂ ω'))),
        DrinfeldCenter.IsInherited ℂ (VecG ℂ ω) ∧ DrinfeldCenter.IsInherited ℂ (VecG ℂ ω') ∧
          IsBraidedEquivalent ℂ (DrinfeldCenter (VecG ℂ ω)) (DrinfeldCenter (VecG ℂ ω')) := by
  let ω := mulCocycles₃.ofCircle carryCocycleB isMulCocycle₃_carryCocycle
  let ω' : mulCocycles₃ (Multiplicative (ZMod 3)) ℂˣ :=
    ⟨fun x y z => (ω.1 z y x)⁻¹, (mem_mulCocycles₃.1 ω.2).inv_reverse⟩
  have : IsFusion ℂ (VecG ℂ ω) := VecG.isFusion
  have : IsFusion ℂ (VecG ℂ ω') := VecG.isFusion
  let _ : RigidCategory (VecG ℂ ω) := IsMultitensor.rigidCategory ℂ _
  have : ∀ Z : VecG ℂ ω, PreservesFiniteColimits (tensorRight Z) :=
    fun Z => TensorCat.preservesFiniteColimits_tensorRight Z
  have := IsLocallyFinite.hasFiniteBiproducts ℂ (VecG ℂ ω)
  have := hasBinaryBiproducts_of_finite_biproducts (VecG ℂ ω)
  refine ⟨ω, ω', inferInstance, inferInstance,
    (isIndecomposableModuleCategory_iff_isIndecomposableAction ℂ).2
      (isIndecomposableAction_regular ℂ _),
    isTensorEquivalent_moduleEnd_self_of_reverse fun _ _ _ => rfl, ?_⟩
  rintro ⟨_, _, _, _, hC, hD, h⟩
  obtain rfl := hC.preadditive_eq
  obtain rfl := hD.preadditive_eq
  obtain rfl := hC.linear_eq
  obtain rfl := hD.linear_eq
  exact not_isBraidedEquivalent_drinfeldCenter_carry_reverse (ω' := ω') (fun _ _ _ => rfl) h

/-- **The converse needs the opposite composition.** Over the complex numbers there is a fusion
category `C` that is not tensor equivalent to the module endofunctors of any semisimple module
category over `C`, with the tensor product `F ⊗ G = F ∘ G`. So a fusion category with the same
Drinfeld centre as `C`, such as `C` itself, need not be a dual category of `C` in this order. -/
theorem exists_forall_not_isTensorEquivalent_moduleEnd :
    ∃ ω : mulCocycles₃ (Multiplicative (ZMod 3)) ℂˣ, IsFusion ℂ (VecG ℂ ω) ∧
      ∀ (M : Type u) [Category.{v} M] [Preadditive M] [Linear ℂ M]
        [MonoidalLeftAction (VecG ℂ ω) M] [IsModuleCategory ℂ (VecG ℂ ω) M] [IsSemisimple M],
        ¬ IsTensorEquivalent ℂ (VecG ℂ ω) (ModuleEnd ℂ (VecG ℂ ω) M) := by
  let ω := mulCocycles₃.ofCircle carryCocycleB isMulCocycle₃_carryCocycle
  let ω' : mulCocycles₃ (Multiplicative (ZMod 3)) ℂˣ :=
    ⟨fun x y z => (ω.1 z y x)⁻¹, (mem_mulCocycles₃.1 ω.2).inv_reverse⟩
  have : IsFusion ℂ (VecG ℂ ω) := VecG.isFusion
  have : IsFusion ℂ (VecG ℂ ω') := VecG.isFusion
  refine ⟨ω, inferInstance, fun M _ _ _ _ _ _ ⟨F, hM, hF, hE⟩ => ?_⟩
  let _ := VecG.reverseMonoidal (ω := ω) (ω' := ω') fun _ _ _ => rfl
  have : (mopFunctor (VecG ℂ ω)).IsEquivalence :=
    (MonoidalOpposite.mopEquiv (VecG ℂ ω)).isEquivalence_functor
  have : (VecG.reverse ω ω').IsEquivalence := by
    unfold VecG.reverse
    infer_instance
  have := hF.additive
  have := hF.linear
  let R : VecG ℂ ω' ⥤ (ModuleEnd ℂ (VecG ℂ ω) M)ᴹᵒᵖ := VecG.reverse ω ω' ⋙ F.mopLift
  have : R.Additive := ⟨fun {X Y f g} => Quiver.Hom.unmop_inj (F.map_add (f := f) (g := g))⟩
  have : R.Linear ℂ := ⟨fun {X Y} f r => Quiver.Hom.unmop_inj (F.map_smul r f)⟩
  have := isExactModuleCategory_of_isSemisimple ℂ (VecG ℂ ω) M
  exact not_isMoritaEquivalent_carry_reverse (ω' := ω') (fun _ _ _ => rfl)
    (IsMoritaEquivalent.of_isExactModuleCategory_of_isFusion inferInstance M
      ⟨R, inferInstance, IsTensorFunctor.of_isEquivalence _, inferInstance⟩)

end TensorCat.MoritaCentre
