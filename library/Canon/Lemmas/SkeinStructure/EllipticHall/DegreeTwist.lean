/-
Rescaling symmetric functions by their degree.
-/
import Canon.Lemmas.SkeinStructure.EllipticHall.RayMap
import Canon.Lemmas.SymmetricFunction.PowerSumBasis
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# The degree twist

For a scalar `c` the endomorphism `p_k ↦ c^k p_k` of the symmetric functions multiplies a function
of degree `d` by `c^d`.

## Main definitions

* `SkeinStructure.degreeTwist c`: the endomorphism.

## Main results

* `SkeinStructure.isWeightedHomogeneous_powerSum`: `p_k` has the degree `k`.
* `SkeinStructure.degreeTwist_powerSum`: the value on a power sum.
* `SkeinStructure.degreeTwist_of_isWeightedHomogeneous`: the value on a homogeneous function.
-/

noncomputable section

namespace SkeinStructure

open MvPolynomial SymmetricFunction

variable {K : Type*} [CommRing K]

variable (K) in
/-- The complete function `h_j` has the degree `j`. -/
theorem isWeightedHomogeneous_complete (j : ℕ) :
    IsWeightedHomogeneous partWeight (complete K (j : ℤ)) j := by
  cases j with
  | zero =>
    rw [SymmetricFunction.complete_zero]
    exact isWeightedHomogeneous_one K _
  | succ j =>
    rw [SymmetricFunction.complete_succ]
    exact isWeightedHomogeneous_X K partWeight j

variable (K) in
/-- The power sum `p_k` has the degree `k`. -/
theorem isWeightedHomogeneous_powerSum (k : ℕ) :
    IsWeightedHomogeneous partWeight (powerSum K k) k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero =>
      rw [powerSum]
      exact isWeightedHomogeneous_zero K _ _
    | succ k =>
      rw [powerSum, ← map_natCast (C : K →+* MvPolynomial ℕ K)]
      refine (weightedHomogeneousSubmodule K partWeight (k + 1)).sub_mem ?_ ?_
      · refine IsWeightedHomogeneous.C_mul ?_ _
        have h := isWeightedHomogeneous_complete K (k + 1)
        rwa [Nat.cast_succ] at h
      · refine Submodule.sum_mem _ fun i _ => ?_
        have h := (ih ((i : ℕ) + 1) (by omega)).mul (isWeightedHomogeneous_complete K (k - i))
        rwa [Nat.cast_sub i.2.le, show (i : ℕ) + 1 + (k - i) = k + 1 by omega] at h

/-- The endomorphism `p_k ↦ c^k p_k`. -/
def degreeTwist (c : K) : MvPolynomial ℕ K →ₐ[K] MvPolynomial ℕ K :=
  aeval fun m => c ^ (m + 1) • X m

/-- The twist multiplies a function of degree `d` by `c^d`. -/
theorem degreeTwist_of_isWeightedHomogeneous (c : K) {f : MvPolynomial ℕ K} {d : ℕ}
    (hf : IsWeightedHomogeneous partWeight f d) : degreeTwist c f = c ^ d • f := by
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum, Finset.smul_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [degreeTwist, aeval_monomial, ← hf (mem_support_iff.1 he), Finsupp.weight_apply, Finsupp.prod,
    Finsupp.sum]
  simp only [smul_pow, partWeight, smul_eq_mul, ← pow_mul, MvPolynomial.algebraMap_eq]
  rw [Finset.prod_smul, Finset.prod_pow_eq_pow_sum, mul_smul_comm, monomial_eq, Finsupp.prod]
  simp only [mul_comm]

/-- The twist on a power sum. -/
theorem degreeTwist_powerSum (c : K) (k : ℕ) :
    degreeTwist c (powerSum K k) = c ^ k • powerSum K k :=
  degreeTwist_of_isWeightedHomogeneous c (isWeightedHomogeneous_powerSum K k)

end SkeinStructure

end
