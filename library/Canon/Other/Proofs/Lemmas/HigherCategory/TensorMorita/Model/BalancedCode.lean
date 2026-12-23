import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.BalancedPullback
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.BalancedRestriction
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.BimoduleCode
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.PostcompBimoduleBalanced

/-!
# Balanced functors on codes

A balanced functor of finite bimodule categories, compatible with the outer actions, gives one of
their codes.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace Canon

universe w u

variable {k : Type w} [Field k] {C D E : FiniteTensorCat.{w, w, u} k}
  {M : FiniteBimoduleCat.{w, w, u} k C.carrier D.carrier}
  {N : FiniteBimoduleCat.{w, w, u} k D.carrier E.carrier}
  {R : FiniteBimoduleCat.{w, w, u} k C.carrier E.carrier}

/-- A balanced functor of finite bimodule categories as one over the codes of the tensor
categories. -/
def BimoduleBalancedFunctor.decoded
    (B : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M.carrier N.carrier R.carrier) :
    BimoduleBalancedFunctor k C.code.Obj D.code.Obj E.code.Obj M.carrier N.carrier R.carrier :=
  B.restrict C.decode D.decode E.decode C.isRightExactLinear_decode D.isRightExactLinear_decode
    E.isRightExactLinear_decode

/-- A balanced functor of finite bimodule categories on their codes. -/
def BimoduleBalancedFunctor.coded
    (B : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M.carrier N.carrier R.carrier) :
    BimoduleBalancedFunctor k C.code.Obj D.code.Obj E.code.Obj M.code.Obj N.code.Obj R.code.Obj :=
  (B.decoded.pullback M.decode N.decode).postcomp R.encode

end Canon

end
