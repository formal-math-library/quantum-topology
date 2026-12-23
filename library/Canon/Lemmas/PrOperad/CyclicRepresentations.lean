/-
Representations of the cyclic group of order three, with the action of a generator as twist.
-/
import Canon.PrTensor.OperadPairs
import Canon.TensorCat.Ribbon
import Canon.Lemmas.PrOperad.ModuleCat
import Mathlib.CategoryTheory.Action.Monoidal
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic

/-!
# A balanced symmetric category with a nontrivial twist

The representations over the field with seven elements of the cyclic group of order three form
a locally presentable linear symmetric monoidal category with cocontinuous tensor product, and
the action of a generator is a twist: an automorphism of the identity functor that is monoidal.

* `PrTensor.CyclicRep.category`: the category.
* `PrTensor.CyclicRep.isCocontinuousMultilinear_tensor`: its tensor product is cocontinuous and
  linear in each variable.
* `PrTensor.CyclicRep.twist`, `PrTensor.CyclicRep.isTwist_twist`: the action of the generator.
* `PrTensor.CyclicRep.twist_app_seven`: on the field, the generator acting as `2`, the twist is
  the multiplication by `2`, so it differs from the identity and from its inverse.
-/

namespace PrTensor.CyclicRep

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrOp.Fam

noncomputable section

/-- The cyclic group of order three. -/
abbrev C₃ : Type := Multiplicative (ZMod 3)

/-- The representations of `C₃` over the field with seven elements. -/
abbrev Obj : Type 1 := Action (ModuleCat.{0} (ZMod 7)) C₃

theorem isLocallyPresentable_obj : IsLocallyPresentable.{0} Obj := by
  have := isLocallyPresentable_moduleCat.{0} (ZMod 7)
  have : IsLocallyPresentable.{0} (((SingleObj C₃)ᵒᵖ)ᵒᵖ ⥤ ModuleCat.{0} (ZMod 7)) :=
    inferInstance
  exact ((opOpEquivalence (SingleObj C₃)).congrLeft.trans
    (Action.functorCategoryEquivalence (ModuleCat.{0} (ZMod 7)) C₃).symm).isLocallyPresentable

/-- The representations of `C₃`, as a locally presentable linear category. -/
abbrev category : Pr.{0, 0, 1} (ZMod 7) where
  carrier := Obj
  isLocallyPresentable := isLocallyPresentable_obj

theorem curriedTensor_obj (a : Obj) :
    ((curriedTensor Obj).obj a).Additive ∧ ((curriedTensor Obj).obj a).Linear (ZMod 7) ∧
      PreservesColimitsOfSize.{0, 0} ((curriedTensor Obj).obj a) := by
  refine ⟨(inferInstance : (tensorLeft a).Additive),
    (inferInstance : (tensorLeft a).Linear (ZMod 7)), ?_⟩
  have : PreservesColimitsOfSize.{0, 0} (tensorLeft a.V) :=
    (ihom.adjunction a.V).leftAdjoint_preservesColimits
  have : PreservesColimitsOfSize.{0, 0}
      (tensorLeft a ⋙ Action.forget (ModuleCat.{0} (ZMod 7)) C₃) :=
    preservesColimits_of_natIso
      (NatIso.ofComponents (fun b => Iso.refl _) (fun f => by rfl) :
        Action.forget (ModuleCat.{0} (ZMod 7)) C₃ ⋙ tensorLeft a.V ≅
          tensorLeft a ⋙ Action.forget (ModuleCat.{0} (ZMod 7)) C₃)
  exact preservesColimits_of_reflects_of_preserves _ (Action.forget (ModuleCat.{0} (ZMod 7)) C₃)

theorem curriedTensor_flip_obj (b : Obj) :
    ((curriedTensor Obj).flip.obj b).Additive ∧
      ((curriedTensor Obj).flip.obj b).Linear (ZMod 7) ∧
        PreservesColimitsOfSize.{0, 0} ((curriedTensor Obj).flip.obj b) := by
  have := (curriedTensor_obj b).2.2
  exact ⟨(inferInstance : (tensorRight b).Additive),
    (inferInstance : (tensorRight b).Linear (ZMod 7)),
    preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight b)⟩

/-- The tensor product of representations is cocontinuous and linear in each variable. -/
theorem isCocontinuousMultilinear_tensor :
    IsCocontinuousMultilinear (ZMod 7) (uncurry₂ (curriedTensor category.carrier)) :=
  isCocontinuousMultilinear_uncurry₂ _ curriedTensor_flip_obj curriedTensor_obj

/-- The action of the generator on a representation, as an automorphism: the group is
commutative. -/
def generatorAct (X : Obj) : X ≅ X :=
  Action.mkIso ⟨X.ρ (Multiplicative.ofAdd 1), X.ρ (Multiplicative.ofAdd (-1)),
    (map_mul X.ρ _ _).symm.trans (by simp),
    (map_mul X.ρ _ _).symm.trans (by simp)⟩
    (fun g => (map_mul X.ρ _ _).symm.trans
      ((congrArg X.ρ (mul_comm _ _)).trans (map_mul X.ρ _ _)))

/-- The action of the generator, as an automorphism of the identity functor. -/
def twist : 𝟭 category.carrier ≅ 𝟭 category.carrier :=
  NatIso.ofComponents generatorAct fun f => Action.hom_ext _ _ (f.comm _).symm

/-- The action of the generator is a twist: it acts diagonally on a tensor product, and the
braiding is symmetric. -/
theorem isTwist_twist : TensorCat.IsTwist twist := fun X Y => by
  rw [SymmetricCategory.symmetry_assoc]
  exact Action.hom_ext _ _ rfl

/-- The field, on which the class `a` modulo three acts as the multiplication by `2 ^ a`. -/
def seven : Obj where
  V := ModuleCat.of (ZMod 7) (ZMod 7)
  ρ :=
    { toFun := fun a => ModuleCat.ofHom
        (LinearMap.mulLeft (ZMod 7) ((2 : ZMod 7) ^ (Multiplicative.toAdd a).val))
      map_one' := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact one_mul x
      map_mul' := fun a b => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        change (2 : ZMod 7) ^ (Multiplicative.toAdd (a * b)).val * x =
          2 ^ (Multiplicative.toAdd a).val * (2 ^ (Multiplicative.toAdd b).val * x)
        rw [← mul_assoc, ← pow_add]
        refine congrArg (· * (x : ZMod 7)) ?_
        revert a b
        change ∀ a b : ZMod 3, (2 : ZMod 7) ^ (a + b).val = 2 ^ (a.val + b.val)
        decide }

theorem twist_app_seven (x : ZMod 7) : (twist.hom.app seven).hom.hom x = 2 * x := by
  change (2 : ZMod 7) ^ (1 : ZMod 3).val * x = 2 * x
  revert x
  decide

theorem twist_ne_refl : twist ≠ Iso.refl _ := fun h => by
  have h1 := (twist_app_seven 1).symm.trans
    (congrArg (fun e => (e.hom.app seven).hom.hom (1 : ZMod 7)) h)
  change (2 : ZMod 7) * 1 = 1 at h1
  exact absurd h1 (by decide)

theorem twist_ne_symm : twist ≠ twist.symm := fun h => by
  have h1 := (twist_app_seven 1).symm.trans
    (congrArg (fun e => (e.hom.app seven).hom.hom (1 : ZMod 7)) h)
  change (2 : ZMod 7) * 1 = (2 : ZMod 7) ^ (-1 : ZMod 3).val * 1 at h1
  exact absurd h1 (by decide)

end

end PrTensor.CyclicRep
