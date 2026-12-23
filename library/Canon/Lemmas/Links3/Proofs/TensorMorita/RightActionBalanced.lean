/-
The right action of a bimodule category as a balanced functor, in the proofs on the Morita theory of
tensor categories.
-/
import Canon.Bridge.Proofs.TensorCat.TC.Composite
import Canon.Lemmas.Links3.Proofs.TensorMorita.Bimodule
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.RightAction
import Canon.Published3.TensorCat.ActionFunctor

/-!
# The right action as a balanced functor

## Main results

* `Published3.Links.ofOther_rightActionBalanced`: over a field and for categories in the same
  universes, the right action of a bimodule category in the proofs, as a balanced functor, is the
  official one.
-/

universe w v u

namespace Published3.Links

open CategoryTheory MonoidalCategory

variable {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u} [Category.{v} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M]

/-- **The right action** `M × D ⥤ M` of a bimodule category in the proofs, as a balanced functor, is
the official one. -/
theorem ofOther_rightActionBalanced (B : Canon.BimoduleCategory k C D M) :
    TensorCat.BalancedFunctor.ofOther (Canon.rightActionBalanced k C D M) =
      balancedRightAction k D M (bimoduleCategoryEquiv B).2.2 :=
  rfl

end Published3.Links
