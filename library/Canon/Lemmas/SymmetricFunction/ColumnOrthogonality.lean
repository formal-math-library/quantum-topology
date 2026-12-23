/-
The columns of the character table of the symmetric groups.
-/
import Canon.Lemmas.TopologicalVertex.Continuation.Amplitude
import Canon.Lemmas.TopologicalVertex.Gluing.CharacterGluing
import Canon.Lemmas.Young.Covers

/-!
# Orthogonality of the columns

The characters at two partitions of `n` are orthogonal for the sum over the diagrams with `n`
boxes.  So a function on the partitions of `n` is recovered from its sums against the characters,
and a gluing of two functions with the weight `1 / z_μ` is the sum over the diagrams of the products
of these sums.

## Main definitions

* `SymmetricFunction.characterSum`: the sum `∑ χ_A(μ) / z_μ Y(μ)`.

## Main results

* `SymmetricFunction.sum_symmetricCharacter_mul`: the orthogonality of the columns.
* `SymmetricFunction.sum_symmetricCharacter_smul_characterSum`: the inversion.
* `SymmetricFunction.sum_inv_centralizer_smul_mul`: gluing two functions of a partition.
-/

noncomputable section

open Finset MvPolynomial TopologicalVertex.Continuation

namespace SymmetricFunction

/-- A character vanishes at the partitions of other numbers. -/
theorem symmetricCharacter_eq_zero {A : YoungDiagram} {μ : ℕ →₀ ℕ}
    (h : Finsupp.weight partWeight μ ≠ A.card) : symmetricCharacter A μ = 0 := by
  rw [symmetricCharacter, not_imp_comm.1 weight_eq_card_of_coeff_ne_zero h, mul_zero]

/-- **Orthogonality of the columns** of the character table. -/
theorem sum_symmetricCharacter_mul {n : ℕ} {μ : ℕ →₀ ℕ} (hμ : μ ∈ cycleTypes n) (ν : ℕ →₀ ℕ)
    [Decidable (μ = ν)] :
    ∑ A ∈ YoungDiagram.ofCard n, symmetricCharacter A μ * symmetricCharacter A ν =
      if μ = ν then (cycleTypeCentralizer μ : ℚ) else 0 := by
  have hs : (schurPowerBasis.repr (monomial μ (1 : ℚ))).support ⊆ YoungDiagram.ofCard n :=
    fun A hA => by
      rw [YoungDiagram.mem_ofCard, ← mem_cycleTypes.1 hμ]
      by_contra hne
      refine Finsupp.mem_support_iff.1 hA ?_
      rw [repr_monomial_one, symmetricCharacter_eq_zero (Ne.symm hne), map_zero]
  have h := congrArg (coeff ν) (schurPowerBasis.linearCombination_repr (monomial μ (1 : ℚ)))
  rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ hs
    (fun A c => c • schurPowerBasis A) fun A _ => zero_smul _ _, coeff_sum, coeff_monomial] at h
  have hν : ∀ A : YoungDiagram, symmetricCharacter A μ * symmetricCharacter A ν =
      (cycleTypeCentralizer ν : ℚ) *
        coeff ν (schurPowerBasis.repr (monomial μ (1 : ℚ)) A • schurPowerBasis A) := fun A => by
    rw [coeff_smul, repr_monomial_one, schurPowerBasis_apply, schurPower_eq_map, coeff_map,
      smul_eq_mul, symmetricCharacter.eq_def A ν, Algebra.algebraMap_self, RingHom.id_apply,
      RingHom.id_apply]
    ring
  rw [sum_congr rfl fun A _ => hν A, ← mul_sum, h, mul_ite, mul_one, mul_zero]
  split_ifs with hμν
  · rw [hμν]
  · rfl

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The sum `∑ χ_A(μ) / z_μ Y(μ)` over the partitions `μ` of `|A|`. -/
def characterSum (Y : (ℕ →₀ ℕ) → R) (A : YoungDiagram) : R :=
  ∑ μ ∈ cycleTypes A.card, (symmetricCharacter A μ / cycleTypeCentralizer μ) • Y μ

/-- A function on the partitions of `n` from its sums against the characters. -/
theorem sum_symmetricCharacter_smul_characterSum (Y : (ℕ →₀ ℕ) → R) {n : ℕ} {μ : ℕ →₀ ℕ}
    (hμ : μ ∈ cycleTypes n) :
    ∑ A ∈ YoungDiagram.ofCard n, symmetricCharacter A μ • characterSum Y A = Y μ := by
  classical
  have h : ∀ A ∈ YoungDiagram.ofCard n, symmetricCharacter A μ • characterSum Y A =
      ∑ ν ∈ cycleTypes n, (symmetricCharacter A μ * symmetricCharacter A ν) •
        (cycleTypeCentralizer ν : ℚ)⁻¹ • Y ν := fun A hA => by
    rw [characterSum, YoungDiagram.mem_ofCard.1 hA, smul_sum]
    exact sum_congr rfl fun ν _ => by rw [smul_smul, smul_smul, div_eq_mul_inv, mul_assoc]
  rw [sum_congr rfl h, sum_comm]
  simp only [← sum_smul, sum_symmetricCharacter_mul hμ, ite_smul, zero_smul]
  rw [sum_ite_eq, if_pos hμ, smul_smul, mul_inv_cancel₀
    (Nat.cast_ne_zero.2 (cycleTypeCentralizer_pos μ).ne'), one_smul]

/-- **Gluing two functions of a partition**: the sum of their products with the weight `1 / z_μ` is
the sum over the diagrams of the products of their sums against the characters. -/
theorem sum_inv_centralizer_smul_mul (Y Y' : (ℕ →₀ ℕ) → R) (n : ℕ) :
    ∑ μ ∈ cycleTypes n, (cycleTypeCentralizer μ : ℚ)⁻¹ • (Y μ * Y' μ) =
      ∑ A ∈ YoungDiagram.ofCard n, characterSum Y A * characterSum Y' A := by
  have h : ∀ μ ∈ cycleTypes n, (cycleTypeCentralizer μ : ℚ)⁻¹ • (Y μ * Y' μ) =
      ∑ A ∈ YoungDiagram.ofCard n,
        characterSum Y A * (symmetricCharacter A μ / cycleTypeCentralizer μ) • Y' μ := by
    intro μ hμ
    conv_lhs => rw [← sum_symmetricCharacter_smul_characterSum Y hμ]
    rw [sum_mul, smul_sum]
    refine sum_congr rfl fun A _ => ?_
    rw [smul_mul_assoc, smul_smul, mul_smul_comm, div_eq_inv_mul]
  rw [sum_congr rfl h, sum_comm]
  refine sum_congr rfl fun A hA => ?_
  rw [← mul_sum, ← YoungDiagram.mem_ofCard.1 hA, characterSum.eq_def Y']

end SymmetricFunction
