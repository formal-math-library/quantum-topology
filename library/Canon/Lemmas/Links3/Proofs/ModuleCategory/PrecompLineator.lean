/-
The action of a monoidal category on cocontinuous module functors out of a bimodule category.
-/
import Canon.Lemmas.Links3.Proofs.ModuleCategory.ObjectModuleFunctor
import Canon.Lemmas.Links3.Proofs.TensorMorita.Bimodule
import Canon.Published3.ModuleCategory.CocontinuousModuleFunctor

/-!
# Module functors after the right action

Let `M` be a `(C, D)`-bimodule category. The proofs on the Morita theory of tensor categories make
`F (- ⊙ᵣ d)` a module functor by hand, for a cocontinuous module functor `F` out of `M`. Its
structure morphisms are those of the official action of `D` on cocontinuous module functors.

## Main result

* `Published3.Links.PrecompLineator.precompμ_eq`
-/

open CategoryTheory MonoidalCategory

namespace Published3.Links.PrecompLineator

open Canon.CocontinuousModuleFunctor Functor.LaxLeftLinear

universe u

variable {k : Type u} [Field k]
  {C : Type (u + 1)} [Category.{u} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type (u + 1)} [Category.{u} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {E : Type (u + 1)} [Category.{u} E] [MonoidalCategory E]
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L] [MonoidalLeftAction C L]
  [MonoidalRightAction D M] [B : Canon.BimoduleCategory k C D M]
  [MonoidalRightAction E L] [TensorCat.BimoduleCategory C E L]

/-- **The structure morphisms of `F (- ⊙ᵣ d)`** are those of the official module functor
`d ⊙ₗ F`. -/
theorem precompμ_eq
    (hM : ∀ d : D, PrTensor.IsCocontinuousLinear k (MonoidalRightAction.actionRight M d))
    (hL : ∀ e : E, PrTensor.IsCocontinuousLinear k (MonoidalRightAction.actionRight L e))
    (d : D) (F : Canon.CocontinuousModuleFunctor k C M L)
    (hF : PrTensor.IsCocontinuousLinear k F.obj.functor) (c : C) (m : M) :
    letI := (bimoduleCategoryEquiv B).1
    letI := (CocontinuousModuleFunctor.bimoduleStructure (C := C) hM hL).leftAction
    precompμ d F c m = μₗ (MonoidalLeftAction.actionObj d
      (⟨(ObjectModuleFunctor.inclusion k C M L).obj F, hF⟩ :
        CocontinuousModuleFunctor k C M L)).obj.toFunctor c m :=
  rfl

end Published3.Links.PrecompLineator
