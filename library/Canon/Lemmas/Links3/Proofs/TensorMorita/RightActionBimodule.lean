import Canon.Lemmas.Links3.Proofs.TensorMorita.BimoduleBalancedFunctor
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.RightUnit
import Canon.Published3.TensorCat.ActionFunctor

/-!
# The right action of a bimodule category as a balanced functor

In the proofs on the Morita theory of tensor categories the right action `M × D ⥤ M` of a bimodule
category is a balanced functor of bimodule categories.  It is the official one.

## Main result

* `Published3.Links.BimoduleBalanced.equiv_rightAction`
-/

universe w v u

namespace Published3.Links.BimoduleBalanced

open CategoryTheory Limits MonoidalCategory

variable {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u} [Category.{v} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  [MonoidalPreadditive D] [MonoidalLinear k D] [∀ X : D, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : D, PreservesFiniteColimits (tensorRight X)]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BM : Canon.BimoduleCategory k C D M]

attribute [local instance] Canon.BimoduleCategory.regular

/-- **The right action functor** of a bimodule category in the proofs, with its balancing and its
isomorphisms for the outer actions, is the official one. -/
theorem equiv_rightAction :
    letI := (bimoduleCategoryEquiv BM).1
    equiv (Canon.rightActionBimoduleBalanced k C D M) =
      bimoduleBalancedRightAction k D C M (bimoduleCategoryEquiv BM).2.2 :=
  rfl

end Published3.Links.BimoduleBalanced
