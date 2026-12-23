import Canon.Lemmas.Links3.Proofs.TensorMorita.RightActionBimodule
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.RightUnit

/-!
# The right unit for the composition of centred bimodules

In the proofs on the Morita theory of braided tensor categories the right action of the algebra on a
centred bimodule is a balanced functor of bimodule categories.  It is the official one.

## Main result

* `Published3.Links.BimoduleBalanced.equiv_rightUnitBalanced`
-/

universe w v u

namespace Published3.Links.BimoduleBalanced

variable {k : Type w} [Field k] {A B : Canon.BraidedTensorCat.{w, v, u} k}
  {C D : Canon.CentralAlgebra A B}

/-- **The right action on a centred bimodule** in the proofs, as a balanced functor of bimodule
categories, is the official one. -/
theorem equiv_rightUnitBalanced (M : Canon.CenteredBimodule C D) :
    letI := (bimoduleCategoryEquiv M.bimodule).1
    equiv M.rightUnitBalanced = bimoduleBalancedRightAction k D.carrier C.carrier M.carrier
      (bimoduleCategoryEquiv M.bimodule).2.2 :=
  equiv_rightAction

end Published3.Links.BimoduleBalanced
