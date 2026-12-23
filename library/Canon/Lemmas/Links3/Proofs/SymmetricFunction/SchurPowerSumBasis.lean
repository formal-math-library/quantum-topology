import Canon.Lemmas.SymmetricFunction.PowerSumBasis
import Canon.Published3.SymmetricFunction.PowerSumRing

/-!
# The expansions of the Schur functions in power sums

The isomorphism `SymmetricFunction.powerSumEquiv`, which expands a symmetric function in the power
sums, is the inverse of the isomorphism `Published3.powerSumEquiv`, which sends the variables to the
power sums. So both carry the Schur functions to the same basis of `ℚ[p₁, p₂, …]`.
-/

namespace Published3.Links.SchurPowerSumBasis

/-- **The expansion in power sums is inverse to the evaluation at the power sums.** -/
theorem powerSumEquiv_eq_symm : SymmetricFunction.powerSumEquiv = (powerSumEquiv ℚ).symm :=
  AlgEquiv.ext fun _ => rfl

/-- **The two bases of Schur functions among the polynomials in the power sums are equal.** -/
theorem powerSumBasis_eq : SymmetricFunction.powerSumBasis = schurPowerSumBasis ℚ := by
  rw [SymmetricFunction.powerSumBasis, schurPowerSumBasis, powerSumEquiv_eq_symm]

end Published3.Links.SchurPowerSumBasis
