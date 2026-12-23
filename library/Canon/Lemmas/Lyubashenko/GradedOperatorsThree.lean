import Canon.Lemmas.Lyubashenko.GradedOperators
import Canon.Lemmas.TensorCat.CoendRightDual
import Canon.Lemmas.TensorCat.DualCoendMul
import Canon.Lemmas.TensorCat.VecG.CoendTranspose
import Canon.Lemmas.TensorCat.VecG.CyclicThree
import Canon.Lemmas.TensorCat.VecG.ModularIntegral
import Canon.TensorCat.CoendComul
import Canon.TensorCat.CoendHopfPairing

/-!
# The coend of the modular category of `ℤ/3`

For graded vector spaces of `ℤ/3` over `ℤ/7` with braiding `2 ^ (x y)`: the coend, and the
triviality of the associator, for the tests that use this category.
-/

noncomputable section

open CategoryTheory MonoidalCategory groupCohomology
open groupCohomology.mulAbelianCocycles₃ (toCocycle)

namespace Lyubashenko.Graded

open TensorCat TensorCat.VecG

attribute [local instance] Pointed.fact_prime_seven

/-- The coend of the category of `ℤ/3`. -/
abbrev threeCoend : VecG (ZMod 7) (toCocycle cyclicThree) :=
  coendObj (ZMod 7) (toCocycle cyclicThree)

/-- The associator is trivial. -/
theorem cyclicThree_assoc :
    ∀ a b c : Multiplicative (ZMod 3), (toCocycle cyclicThree).1 a b c = 1 := by
  decide

end Lyubashenko.Graded
