/-
The two actions on cocontinuous module functors between bimodule categories.
-/
import Canon.Lemmas.Agreement.Morita.LeftLinearExt
import Canon.Lemmas.Links3.Proofs.ModuleCategory.CocontinuousFunctor
import Canon.Lemmas.Links3.Proofs.TensorMorita.Bimodule
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Actions

/-!
# Actions on cocontinuous module functors

Let `M` be a `(C, D)`-bimodule category and `L` a `(C, E)`-bimodule category.  The proofs on the
Morita theory of tensor categories make `F (- ⊙ᵣ d)` and `F - ⊙ᵣ e` cocontinuous module functors
for every cocontinuous module functor `F` from `M` to `L`.  These are the two actions of the
official bimodule category of cocontinuous module functors.

## Main results

* `Published3.Links.CocontinuousActions.obj_precomp`: the action of `D`.
* `Published3.Links.CocontinuousActions.obj_postcomp`: the action of `E`.
* `Published3.Links.CocontinuousActions.middleIso_app`: the isomorphism by which they commute.
-/

namespace Published3.Links.CocontinuousActions

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear CocontinuousFunctor

universe u

variable {k : Type u} [Field k] {C D E M L : Type (u + 1)} [Category.{u} C] [MonoidalCategory C]
  [Category.{u} D] [MonoidalCategory D] [Category.{u} E] [MonoidalCategory E]
  [Category.{u} M] [MonoidalLeftAction C M] [MonoidalRightAction D M]
  [Category.{u} L] [MonoidalLeftAction C L] [MonoidalRightAction E L]

/-- Two module functors with the same underlying functor and the same structure morphisms are
equal. -/
theorem moduleFunctor_ext {F : M ⥤ L} (a b : F.LeftLinear C)
    (h : ∀ c m, a.toOplaxLeftLinear.δₗ c m = b.toOplaxLeftLinear.δₗ c m) :
    ModuleFunctor.mk F (leftLinear := a) = ModuleFunctor.mk F (leftLinear := b) :=
  congrArg (fun i => ModuleFunctor.mk F (leftLinear := i))
    (RefAgreement.leftLinear_ext_of_δₗ a b h)

variable [Preadditive C] [Linear k C] [Preadditive M] [Linear k M] [Preadditive L] [Linear k L]
  (hM : ∀ d : D, PrTensor.IsCocontinuousLinear k (MonoidalRightAction.actionRight M d))
  (hL : ∀ e : E, PrTensor.IsCocontinuousLinear k (MonoidalRightAction.actionRight L e))

section Precomp

variable [Preadditive D] [Linear k D] [B : Canon.BimoduleCategory k C D M]
  [∀ d : D, PreservesColimitsOfSize.{u, u} (MonoidalRightAction.actionRight M d)]

/-- **The action before module functors.**  The module functor `F (- ⊙ᵣ d)` of the proofs is
`d ⊙ₗ F` for the official action. -/
theorem obj_precomp [TensorCat.BimoduleCategory C E L] (d : D)
    (F : Canon.CocontinuousModuleFunctor k C M L) :
    letI := (bimoduleCategoryEquiv B).1
    letI := (CocontinuousModuleFunctor.bimoduleStructure (C := C) hM hL).leftAction
    (equivalence k C M L).functor.obj (Canon.CocontinuousModuleFunctor.precomp d F) =
      d ⊙ₗ (equivalence k C M L).functor.obj F := by
  refine ObjectProperty.FullSubcategory.ext (moduleFunctor_ext _ _ fun c m => ?_)
  change inv (μₗ F.obj.functor c (m ⊙ᵣ d) ≫
      F.obj.functor.map (Canon.BimoduleCategory.middle k c m d).inv) =
    F.obj.functor.map (Canon.BimoduleCategory.middle k c m d).hom ≫ δₗ F.obj.functor c (m ⊙ᵣ d)
  simp

end Precomp

section Postcomp

variable [Preadditive E] [Linear k E] [B : Canon.BimoduleCategory k C E L]
  [∀ e : E, PreservesColimitsOfSize.{u, u} (MonoidalRightAction.actionRight L e)]

/-- **The action after module functors.**  The module functor `F - ⊙ᵣ e` of the proofs is
`F ⊙ᵣ e` for the official action. -/
theorem obj_postcomp [TensorCat.BimoduleCategory C D M]
    (F : Canon.CocontinuousModuleFunctor k C M L) (e : E) :
    letI := (bimoduleCategoryEquiv B).1
    letI := (CocontinuousModuleFunctor.bimoduleStructure (C := C) hM hL).rightAction
    (equivalence k C M L).functor.obj (Canon.CocontinuousModuleFunctor.postcomp F e) =
      (equivalence k C M L).functor.obj F ⊙ᵣ e := by
  refine ObjectProperty.FullSubcategory.ext (moduleFunctor_ext _ _ fun c m => ?_)
  change inv ((Canon.BimoduleCategory.middle k c (F.obj.functor.obj m) e).inv ≫
      μₗ F.obj.functor c m ⊵ᵣ e) =
    δₗ F.obj.functor c m ⊵ᵣ e ≫ (Canon.BimoduleCategory.middle k c (F.obj.functor.obj m) e).hom
  simp

variable [Preadditive D] [Linear k D] [B' : Canon.BimoduleCategory k C D M]
  [∀ d : D, PreservesColimitsOfSize.{u, u} (MonoidalRightAction.actionRight M d)]

/-- **The two actions commute** by the same isomorphism: the components agree. -/
theorem middleIso_app (d : D) (F : Canon.CocontinuousModuleFunctor k C M L) (e : E) (m : M) :
    letI := (bimoduleCategoryEquiv B).1
    letI := (bimoduleCategoryEquiv B').1
    Canon.CocontinuousModuleFunctor.app (Canon.CocontinuousModuleFunctor.middleIso d F e).hom m =
      ((CocontinuousModuleFunctor.bimoduleStructure (C := C) hM hL).middle d
        ((equivalence k C M L).functor.obj F) e).hom.hom.natTrans.app m :=
  rfl

end Postcomp

end Published3.Links.CocontinuousActions
