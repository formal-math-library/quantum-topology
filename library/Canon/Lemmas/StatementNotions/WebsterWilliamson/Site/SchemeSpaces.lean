import Canon.StatementNotions.WebsterWilliamson.LisseEtale
import Mathlib.Topology.Category.TopCat.Basic

/-!
# The spaces of the schemes over a quotient stack

## Main definitions

* `WebsterWilliamson.QuotientStack.LisseEtale.toTop S F`: the functor that takes a scheme over a
  quotient stack to its space.
* `WebsterWilliamson.QuotientStack.LisseEtale.etale S F`: the class of the étale morphisms.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson.QuotientStack.LisseEtale

variable {k : Type} [Field k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
  [Algebra.IsSeparable k F]

/-- The functor that takes a scheme over a quotient stack to its space. -/
def toTop : LisseEtale S F ⥤ TopCat.{0} where
  obj p := .of (PrimeSpectrum p.ring)
  map f := TopCat.ofHom ⟨_, PrimeSpectrum.continuous_comap f.algHom.toRingHom⟩

/-- The étale morphisms between schemes over a quotient stack. -/
def etale : MorphismProperty (LisseEtale S F) := fun _ _ f ↦ IsEtale f

end WebsterWilliamson.QuotientStack.LisseEtale
