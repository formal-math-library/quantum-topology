/-
Balanced functors that are cocontinuous in each variable.
-/
import Canon.BraidedDualizability.Base.Proofs.Universal
import Canon.Bridge.Proofs.TensorCat.TC.Composite

/-!
# Cocontinuous balanced functors

The balanced Deligne–Kelly product is universal among the balanced functors that are linear and
cocontinuous in each variable.  The proofs name this property of a balanced functor; it is the
official property `PrTensor.IsCocontinuousBilinear` of the underlying functor of two variables.

## Main results

* `Published3.Links.CocontinuousBalanced.cocontinuousBalancedFunctors_iff`: for the balanced
  functors of the proofs.
* `Published3.Links.CocontinuousBalanced.cocontinuousBalancedFunctors_toOther_iff`: for the official
  balanced functors.
-/

universe u u₁

namespace Published3.Links.CocontinuousBalanced

open CategoryTheory MonoidalCategory

variable {k : Type u} [Field k] {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]

/-- **Cocontinuous balanced functors**: a balanced functor of the proofs is cocontinuous if and only
if its functor of two variables is. -/
theorem cocontinuousBalancedFunctors_iff {C : Type u₁} [Category.{u} C] [MonoidalCategory C]
    [MonoidalRightAction C M] [MonoidalLeftAction C N] (F : Canon.BalancedFunctor k C M N L) :
    Canon.cocontinuousBalancedFunctors k C M N L F ↔
      PrTensor.IsCocontinuousBilinear k F.toFunctor :=
  BraidedDualizability.isCocontinuousBilinear_iff.symm

/-- An official balanced functor is cocontinuous if and only if it is so in the proofs. -/
theorem cocontinuousBalancedFunctors_toOther_iff {C : Type (u + 1)} [Category.{u} C]
    [MonoidalCategory C] [MonoidalRightAction C M] [MonoidalLeftAction C N]
    (F : TensorCat.BalancedFunctor k C M N L) :
    Canon.cocontinuousBalancedFunctors k C M N L F.toOther ↔
      PrTensor.IsCocontinuousBilinear k F.functor :=
  cocontinuousBalancedFunctors_iff F.toOther

end Published3.Links.CocontinuousBalanced
