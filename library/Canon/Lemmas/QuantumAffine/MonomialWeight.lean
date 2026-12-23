import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Pi.Lemmas

/-!
# The weights of monomials

The weight of a monomial in the variables `Y_{i,a}^{±1}`, in the basis of fundamental weights.
-/

namespace QuantumAffine

/-- The monomials' weights: the sum of the exponents at each node. -/
noncomputable def monomialWeight {I K : Type*} [DecidableEq I] : (I × K →₀ ℤ) →+ (I → ℤ) :=
  Finsupp.liftAddHom fun x => zmultiplesHom (I → ℤ) (Pi.single x.1 1)

/-- The weight of one variable. -/
theorem monomialWeight_single {I K : Type*} [DecidableEq I] (x : I × K) (n : ℤ) :
    monomialWeight (Finsupp.single x n) = Pi.single x.1 n := by
  rw [monomialWeight, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply]
  funext j
  rcases eq_or_ne j x.1 with rfl | hj
  · simp
  · simp [Pi.single_eq_of_ne hj]

end QuantumAffine
