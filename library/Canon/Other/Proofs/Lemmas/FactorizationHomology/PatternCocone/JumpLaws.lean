import Canon.Other.Proofs.Lemmas.Category.Pattern.JumpTwoPoints
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.JumpPair

/-!
# The jump at all objects is multiplicative

The jump of a product and of the unit, known at objects with duals, is what it is there at all
objects, because maps out of a free module on a product are detected on compact objects.

## Main results

* `Canon.CoendAlgebra.isMultiplicativeJump_jumpIso`, `Canon.CoendAlgebra.jumpIso_unit`
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.CoendAlgebra

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [IsLocallyFinitelyPresentable.{v} C] [∀ X : C,
      Limits.PreservesColimitsOfSize.{v, v} (tensorLeft X)]
  {F : CoendAlgebra C} {a : Mon C} (g : F.toMon ⟶ a)
  (hd : ∀ x : C, IsFinitelyPresentable.{v} x → Nonempty (HasLeftDual x))

/-- The jump of a product is the jump of the first object and then that of the second. -/
theorem isMultiplicativeJump_jumpIso : ListedMove.IsMultiplicativeJump (jumpIso g hd) :=
  fun x y => by
    refine freeModule_tensor_hom_ext fun x' y' f f' hx hy => ?_
    obtain ⟨dx⟩ := hd x' hx
    obtain ⟨dy⟩ := hd y' hy
    let _ : ExactPairing ((ᘁy') ⊗ (ᘁx')) (x' ⊗ y') := ExactPairing.tensor
    simp only [freeModuleWhiskerAbove]
    rw [(jumpIso g hd).hom.naturality, jumpIso_app g hd ((ᘁy') ⊗ (ᘁx')) (x' ⊗ y'), freeJump_tensor',
      reassoc_of% freeModuleTensorMap_app_natural (jumpIso g hd).hom f f',
      ← Functor.map_comp_assoc, BraidedCategory.braiding_naturality, Functor.map_comp_assoc,
      reassoc_of% freeModuleTensorMap_app_natural (jumpIso g hd).hom f' f, ← Functor.map_comp,
      BraidedCategory.braiding_inv_naturality, Functor.map_comp,
      jumpIso_app g hd (ᘁx') x', jumpIso_app g hd (ᘁy') y', freeModuleWhiskerAbove]
    simp only [Category.assoc]

omit [∀ X : C, Limits.PreservesColimitsOfSize.{v, v} (tensorLeft X)] in
/-- The unit object does not jump. -/
theorem jumpIso_unit : (jumpIso g hd).hom.app (𝟙_ C) = 𝟙 _ :=
  (@jumpIso_app C _ _ _ _ F a g hd (𝟙_ C) (𝟙_ C) exactPairingUnit).trans (freeJump_unit g)

end Canon.CoendAlgebra

end
