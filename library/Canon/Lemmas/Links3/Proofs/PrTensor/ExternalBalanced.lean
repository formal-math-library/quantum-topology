/-
The balanced functor of an external product of bimodule categories.
-/
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Loops.ProductHComposite
import Canon.Published3.TensorCat.VectBalanced

/-!
# The balanced functor of an external product

A functor of two variables that is linear and cocontinuous in each of them has exactly one balancing
over the vector spaces.  So the proofs and the official definition have the same balanced functor,
in particular for an external product of two bimodule categories between loops of the vector spaces.

The actions of the vector spaces through central functors are matched only up to unfolding, and so
the last statement sets `backward.isDefEq.respectTransparency` to false.

## Main results

In the namespace `Published3.Links.ExternalBalanced`:

* `vectBalanced_eq`: the balanced functor of any functor of two variables.
* `externalBalanced_eq`: that of an external product.
-/

open CategoryTheory MonoidalCategory PrTensor BraidedDualizability.AdjointOne

universe u

namespace Published3.Links.ExternalBalanced

variable {k : Type u} [Field k]

section Functor

variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  [MonoidalRightAction (BrTensCat.vect k).carrier M]
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction (BrTensCat.vect k).carrier N]
  {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L] {F : M ⥤ N ⥤ L}

/-- The balanced functor of a functor that is linear and cocontinuous in each variable. -/
theorem vectBalanced_eq
    (hM : ∀ x : M, IsCocontinuousLinear k
      ((MonoidalRightAction.curriedAction (BrTensCat.vect k).carrier M).flip.obj x))
    (hN : ∀ y : N, IsCocontinuousLinear k
      ((MonoidalLeftAction.curriedAction (BrTensCat.vect k).carrier N).flip.obj y))
    (hF : IsCocontinuousBilinear k F) :
    letI : MonoidalRightAction (ModuleCat.{u} k) M :=
      ‹MonoidalRightAction (BrTensCat.vect k).carrier M›
    letI : MonoidalLeftAction (ModuleCat.{u} k) N :=
      ‹MonoidalLeftAction (BrTensCat.vect k).carrier N›
    vectBalanced hM hN hF = TensorCat.vectBalanced (k := k) hM hN F hF :=
  letI : MonoidalRightAction (ModuleCat.{u} k) M :=
    ‹MonoidalRightAction (BrTensCat.vect k).carrier M›
  letI : MonoidalLeftAction (ModuleCat.{u} k) N :=
    ‹MonoidalLeftAction (BrTensCat.vect k).carrier N›
  TensorCat.eq_of_functor_eq (k := k) hM hF rfl

end Functor

variable {C₁ C₂ CC D₁ D₂ DD : CentralAlg (BrTensCat.vect k) (BrTensCat.vect k)}
  {M : BimodCatB C₁.toTensCat D₁.toTensCat} {N : BimodCatB C₂.toTensCat D₂.toTensCat}
  {Q : BimodCatB CC.toTensCat DD.toTensCat}
  {TA : TensCat.Product C₁.toTensCat C₂.toTensCat CC.toTensCat}
  {TB : TensCat.Product D₁.toTensCat D₂.toTensCat DD.toTensCat}

set_option backward.isDefEq.respectTransparency false in
/-- **The balanced functor of an external product** `e` is the official one of its functor. -/
theorem externalBalanced_eq (e : BimodCatB.ExternalProduct M N TA TB Q) :
    letI : MonoidalRightAction (ModuleCat.{u} k) M.carrier := (centre M).rightAction
    letI : MonoidalLeftAction (ModuleCat.{u} k) N.carrier := (centre N).leftAction
    externalBalanced e =
      TensorCat.vectBalanced (k := k) (M := M.carrier) (N := N.carrier) (L := Q.carrier)
        isCocontinuousLinear_fstAction isCocontinuousLinear_sndAction e.functor
        e.isDeligneKellyProduct.isCocontinuousBilinear :=
  letI := (centre M).rightAction
  letI := (centre N).leftAction
  vectBalanced_eq (M := (centre M).carrier) (N := (centre N).carrier) _ _ _

end Published3.Links.ExternalBalanced
