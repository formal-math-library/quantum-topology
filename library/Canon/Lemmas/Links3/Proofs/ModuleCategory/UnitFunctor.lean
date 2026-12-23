import Canon.Lemmas.Links3.Proofs.ModuleCategory.CocontinuousFunctor
import Canon.Lemmas.Links3.Proofs.TensorMorita.Bimodule
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Unit

/-!
# The right action as module endofunctors

For a bimodule category, the proofs and the official version have the same functor from the
category that acts on the right to the cocontinuous module endofunctors.

## Main definitions

* `Published3.Links.CocontinuousFunctor.unitFunctorIso`: the isomorphism of the two functors.
-/

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

namespace Published3.Links.CocontinuousFunctor

universe u

variable {k : Type u} [Field k]
  {C : Type (u + 1)} [Category.{u} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type (u + 1)} [Category.{u} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M]

/-- The structure isomorphisms of the action of an object from the right. -/
theorem δₗ_action_idObj [Canon.BimoduleCategory k C D M]
    [∀ d : D, PreservesColimitsOfSize.{u, u} (MonoidalRightAction.actionRight M d)]
    (c : C) (m : M) (d : D) :
    δₗ (d ⊙ₗ Canon.CocontinuousModuleFunctor.idObj k C M).obj.functor c m =
      (Canon.BimoduleCategory.middle k c m d).hom :=
  (cancel_epi (μₗ (d ⊙ₗ Canon.CocontinuousModuleFunctor.idObj k C M).obj.functor c m)).1
    ((μₗ_comp_δₗ _ c m).trans ((congrArg (· ≫ (Canon.BimoduleCategory.middle k c m d).hom)
      (Canon.CocontinuousModuleFunctor.μₗ_action_idObj d c m)).trans (Iso.inv_hom_id _)).symm)

/-- **The right action.**  The functor of the proofs that sends `d` to the action of `d` is that of
the official version. -/
noncomputable def unitFunctorIso [B : Canon.BimoduleCategory k C D M]
    [∀ d : D, PreservesColimitsOfSize.{u, u} (MonoidalRightAction.actionRight M d)]
    [LocallySmall.{u} (Canon.CocontinuousModuleFunctor k C M M)]
    (hM : ∀ d : D, PrTensor.IsCocontinuousLinear k (MonoidalRightAction.actionRight M d)) :
    letI := (bimoduleCategoryEquiv B).1
    Canon.CocontinuousModuleFunctor.unitFunctor k C D M ⋙ ShrinkHoms.inverse _ ⋙
        (equivalence k C M M).functor ≅
      Published3.CocontinuousModuleFunctor.rightActionFunctor (C := C) hM :=
  letI := (bimoduleCategoryEquiv B).1
  NatIso.ofComponents
    (fun d => ObjectProperty.isoMk _ (ModuleFunctor.isoMk
      (Iso.refl (MonoidalRightAction.actionRight M d)) fun c m =>
        (Category.id_comp _).trans ((δₗ_action_idObj c m d).symm.trans
          ((congrArg (_ ≫ ·) (actionHomRight_id c (m ⊙ᵣ d))).trans (Category.comp_id _)).symm)))
    fun {d d'} f => by
      ext m
      exact (Category.comp_id _).trans
        ((Canon.CocontinuousModuleFunctor.app_unitFunctor_map f m).trans (Category.id_comp _).symm)

end Published3.Links.CocontinuousFunctor
