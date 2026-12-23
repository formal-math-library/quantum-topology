/-
The functors and transformations under balanced functors over vector spaces.
-/
import Canon.Lemmas.Links3.Proofs.TensorMorita.RelativeTensor
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.OfBalanced

/-!
# Balanced functors over vector spaces

Vector spaces act on linear categories with small coproducts by copowers.  For balanced functors
over vector spaces that are cocontinuous in each variable the proofs have a functor that forgets the
balancing, and they make every transformation of the functors balanced.  The functor that remains is
the one under the official balanced functor, and the balanced transformation is the only official
one over the given transformation.

## Main results

In the namespace `Published3.Links.ForgetBalance`:

* `forgetBalance_obj`, `forgetBalance_map`: forgetting the balancing.
* `eq_balancedTransformation_iff`: the balanced transformation over a transformation.
-/

universe v

open CategoryTheory Limits
open Canon.Copower TensorCat

namespace Published3.Links.ForgetBalance

attribute [local instance] leftAction rightAction

variable {k : Type v} [Field k]
  {M : Type (v + 1)} [Category.{v} M] [Preadditive M] [Linear k M] [HasCoproducts.{v} M]
  {N : Type (v + 1)} [Category.{v} N] [Preadditive N] [Linear k N] [HasCoproducts.{v} N]
  {L : Type (v + 1)} [Category.{v} L] [Preadditive L] [Linear k L]

/-- **Forgetting the balancing** leaves the functor of two variables under the official balanced
functor. -/
theorem forgetBalance_obj (B : Canon.CocontinuousBalancedFunctor k (ModuleCat.{v} k) M N L) :
    ((forgetBalance L).obj B).obj = (BalancedFunctor.ofOther B.obj).functor :=
  rfl

/-- Forgetting the balancing leaves the natural transformation under the official balanced
transformation. -/
theorem forgetBalance_map {B B' : Canon.CocontinuousBalancedFunctor k (ModuleCat.{v} k) M N L}
    (η : B ⟶ B') : ((forgetBalance L).map η).hom =
      (balancedTransformationEquivHom B.obj B'.obj η.hom).natTrans :=
  rfl

/-- **The balanced transformation of the proofs** over a natural transformation is the only official
balanced transformation over it. -/
theorem eq_balancedTransformation_iff
    {B B' : Canon.BalancedFunctor k (ModuleCat.{v} k) M N L}
    (hB : Canon.IsCocontinuousBilinear k B.toFunctor) (η : B.toFunctor ⟶ B'.toFunctor)
    (θ : BalancedFunctor.Hom (.ofOther B) (.ofOther B')) :
    θ = balancedTransformationEquivHom B B' (balancedTransformation hB η) ↔ θ.natTrans = η :=
  BalancedFunctor.Hom.ext_iff

end Published3.Links.ForgetBalance
