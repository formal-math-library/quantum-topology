/-
The filtration by which the proofs measure the growth of a discrete function.
-/
import Canon.Lemmas.Links3.Proofs.QHolonomic.GrowthFiltration
import Canon.Published3.Algebra.GrowthFiltration

/-!
# The growth of a discrete function

The functions on `ℤ ^ r` are a module over their linear endomorphisms.  The spaces of functions by
which the proofs measure the growth of a function `f` are the steps of the growth filtration of this
module, for the span of `f` and that of the small monomials of the quantum Weyl algebra.

## Main result

* `Published3.Links.QHolonomic.growthSpace_eq_growthFiltration`
-/

open Submodule Canon.QHolonomicity

namespace Published3.Links.QHolonomic

variable {K : Type*} [Field K] (t : Kˣ) {ι : Type*} [Fintype ι]

/-- The functions made from `f` by the operators of degree at most `m` are the step `m` of the
**growth filtration**. -/
theorem growthSpace_eq_growthFiltration (f : (ι → ℤ) → K) (m : ℕ) :
    growthSpace t f m = growthFiltration (smallMonomials t ι) (span K {f}) m :=
  growthSpace_eq_pow_smul f m

end Published3.Links.QHolonomic
