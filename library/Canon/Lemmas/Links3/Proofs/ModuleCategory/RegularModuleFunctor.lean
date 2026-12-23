import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.ThreeCells.UnitComponent
import Canon.Published3.ModuleCategory.RegularModuleFunctor

/-!
# Values of a bimodule functor on a regular bimodule category

The proofs on centered bimodule categories write a value of a functor `F` out of the regular
bimodule category, with left action restricted to a product, as the value at the unit acted on from
the right.  For the right actions alone this is the official isomorphism.

## Main results

* `Published3.Links.RegularModuleFunctor.regularModuleFunctorIso_app`
-/

namespace Published3.Links.RegularModuleFunctor

universe u

open CategoryTheory MonoidalCategory PrTensor BraidedDualizability FFT TwoCells

variable {k : Type u} [Field k] {X Y W : BrTensCat k} {π : BrTensCat.Product X Y.bop W}
  {D : CentralAlg X Y} {e : PairExtension π D.functor} {N : CenteredBimod (productAlg π) D}
  (F : restrictLeft e (CenteredBimod.regular D) ⟶ N)

/-- The right actions make the functor a module functor on the tensor category. -/
noncomputable instance : (regFunctor F).RightLinear D.carrier :=
  inferInstanceAs ((underFunctor F).RightLinear D.carrier)

/-- **Values and the value at the unit.** The isomorphism of the proofs is the component of the
official one. -/
theorem regularModuleFunctorIso_app (d : D.carrier) :
    (regularModuleFunctorIso (regFunctor F)).1.app d = valueIso F d :=
  rfl

end Published3.Links.RegularModuleFunctor
