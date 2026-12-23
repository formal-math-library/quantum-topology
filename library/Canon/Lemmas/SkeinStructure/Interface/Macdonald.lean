/-
The defining properties of Macdonald functions and of the principal specialisation.
-/
import Canon.Lemmas.SymmetricFunction.PowerSumBasis
import Canon.SymmetricFunction.Macdonald
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Macdonald functions by their coefficients

The pairing, the specialisation and the predicate of a Macdonald function are read off and built
through the lemmas of this file alone.

## Main results

* `SkeinStructure.schurPairing_eq`: the pairing as a sum over cycle types.
* `SkeinStructure.exists_coeff_of_isMacdonaldFunction`,
  `SkeinStructure.isMacdonaldFunction_of_coeff`: its coefficients on the Schur functions.
* `SkeinStructure.isWeightedHomogeneous_of_isMacdonaldFunction`: its degree.
* `SkeinStructure.principalSpecialization_X`: the specialisation of a complete function.
-/

noncomputable section

namespace SkeinStructure

open MvPolynomial SymmetricFunction

variable {K : Type*} [Field K] {q t : K} {μ : YoungDiagram} {P : MvPolynomial ℕ K}

variable (q t) in
/-- The scalar product of two Schur functions through their expansions in power sums. -/
theorem schurPairing_eq [CharZero K] (A B : YoungDiagram) :
    schurPairing q t A B = ∑ α ∈ (powerSumExpansion A).support,
      (((powerSumExpansion A).coeff α * (powerSumExpansion B).coeff α * cycleTypeCentralizer α :
          ℚ) : K) *
        α.prod fun m e => ((1 - q ^ (m + 1)) / (1 - t ^ (m + 1))) ^ e :=
  rfl

/-- The coefficients of a Macdonald function on the Schur functions. -/
theorem exists_coeff_of_isMacdonaldFunction [CharZero K] (h : IsMacdonaldFunction q t μ P) :
    ∃ c : YoungDiagram →₀ K, c μ = 1 ∧ (∀ ν ∈ c.support, DominanceLE ν μ) ∧
      P = c.sum (fun ν a => a • schur K ν) ∧
      ∀ ν, DominanceLE ν μ → ν ≠ μ → c.sum (fun A a => a * schurPairing q t A ν) = 0 := by
  obtain ⟨_, -, c, ⟨h1, h2, h3⟩, hP, -⟩ := h
  exact ⟨c, h1, h2, hP, h3⟩

/-- The second parameter of a Macdonald function is no root of unity. -/
theorem pow_ne_one_of_isMacdonaldFunction (h : IsMacdonaldFunction q t μ P) (k : ℕ) :
    t ^ (k + 1) ≠ 1 :=
  h.2.1 k

/-- A triangular combination orthogonal to the Schur functions below is a Macdonald function,
when the second parameter is no root of unity and no other combination is of that kind. -/
theorem isMacdonaldFunction_of_coeff [CharZero K] (ht : ∀ k : ℕ, t ^ (k + 1) ≠ 1)
    (c : YoungDiagram →₀ K) (hc : IsOrthogonalTriangular q t μ c)
    (hP : P = c.sum fun ν a => a • schur K ν)
    (huniq : ∀ c', IsOrthogonalTriangular q t μ c' → c' = c) :
    IsMacdonaldFunction q t μ P :=
  ⟨‹_›, ht, c, hc, hP, huniq⟩

/-- A Macdonald function has the degree of its diagram. -/
theorem isWeightedHomogeneous_of_isMacdonaldFunction (h : IsMacdonaldFunction q t μ P) :
    IsWeightedHomogeneous partWeight P μ.cells.card := by
  have := h.1
  obtain ⟨c, -, hle, rfl, -⟩ := exists_coeff_of_isMacdonaldFunction h
  refine IsWeightedHomogeneous.sum _ _ _ fun ν hν => ?_
  show _ ∈ weightedHomogeneousSubmodule K partWeight _
  refine Submodule.smul_mem _ _ ?_
  rw [← (hle ν hν).1]
  exact isWeightedHomogeneous_schur K ν

/-- The principal specialisation of the complete function of degree `m + 1`. -/
theorem principalSpecialization_X {R : Type*} [CommRing R] [Algebra K R] (t : K) (a : R) (m : ℕ) :
    principalSpecialization t a (X m) = ∏ i ∈ Finset.range (m + 1),
      (1 - a * algebraMap K R (t ^ i)) * algebraMap K R (1 - t ^ (i + 1))⁻¹ :=
  aeval_X _ _

end SkeinStructure

end
