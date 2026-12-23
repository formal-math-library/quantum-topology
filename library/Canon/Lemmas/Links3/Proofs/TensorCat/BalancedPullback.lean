import Canon.Bridge.Proofs.TensorCat.TC.Composite
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.BalancedPullback
import Canon.Published3.TensorCat.BalancedPullback

/-!
# The pullback of a balanced functor

## Main results

* `Published3.Links.ofOther_pullback`: for linear categories over a field, the pullback of a
  balanced functor in the proofs is the official one.
-/

universe w v u

namespace Published3.Links

open CategoryTheory MonoidalCategory TensorCat

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {M M' : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  [Category.{v} M'] [Preadditive M'] [Linear k M'] [MonoidalRightAction C M']
  {N N' : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  [Category.{v} N'] [Preadditive N'] [Linear k N'] [MonoidalLeftAction C N']
  {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]

/-- **The pullback of a balanced functor** along module functors in its two variables is the
official one. -/
theorem ofOther_pullback (B : Canon.BalancedFunctor k C M' N' L) (F : M ⥤ M') [F.RightLinear C]
    (hF : Canon.IsRightExactLinear k F) (G : N ⥤ N') [G.LeftLinear C]
    (hG : Canon.IsRightExactLinear k G) :
    BalancedFunctor.ofOther (B.pullback F G hF hG) =
      balancedPullback (BalancedFunctor.ofOther B) F (isRightExactLinear_iff_other.2 hF) G
        (isRightExactLinear_iff_other.2 hG) :=
  rfl

end Published3.Links
