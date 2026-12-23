/-
Gluing of legs in the basis of power sums.
-/
import Canon.Lemmas.SymmetricFunction.MacdonaldPairing
import Canon.Lemmas.SymmetricFunction.Transpose
import Canon.Lemmas.SymmetricFunction.CauchyPairing
import Canon.Lemmas.TopologicalVertex.Evaluation

/-!
# Gluing of legs

An edge glues two legs by the sum over a partition `μ` of its winding numbers, with the weight
`(-1) ^ ℓ(μ) / z_μ`.  By the orthogonality of the characters this is, up to `(-1) ^ |μ|`, the
pairing of every diagram with its transpose.

## Main results

* `SymmetricFunction.symmetricCharacter_transpose`: `χ_(λ') = (-1) ^ (|μ| - ℓ(μ)) χ_λ` at `μ`.
* `SymmetricFunction.sum_neg_one_pow_symmetricCharacter_mul`: the twisted orthogonality.
* `TopologicalVertex.sum_edges_eq_sum_diagrams`: the gluing of finitely many edges.
-/

noncomputable section

open Finset MvPolynomial

namespace SymmetricFunction

/-- The number of parts of the partition with the multiplicities `μ`. -/
def partCount (μ : ℕ →₀ ℕ) : ℕ := μ.sum fun _ e => e

/-- The partitions of `n`, by the multiplicities of their parts. -/
def cycleTypes (n : ℕ) : Finset (ℕ →₀ ℕ) :=
  ((Finset.range n).finsupp fun _ => Finset.range (n + 1)).filter
    fun μ => Finsupp.weight partWeight μ = n

/-- Membership in the partitions of `n`. -/
theorem mem_cycleTypes {n : ℕ} {μ : ℕ →₀ ℕ} :
    μ ∈ cycleTypes n ↔ Finsupp.weight partWeight μ = n :=
  ⟨fun h => (Finset.mem_filter.1 h).2,
    fun h => Finset.mem_filter.2 ⟨mem_finsupp_of_weight_eq h, h⟩⟩

/-- The expansion in power sums of a transposed diagram changes the sign of the even power sums. -/
theorem powerSumExpansion_transpose (A : YoungDiagram) :
    powerSumExpansion A.transpose =
      aeval (fun j => (-1) ^ j * (X j : MvPolynomial ℕ ℚ)) (powerSumExpansion A) := by
  have hbot : (⊥ : YoungDiagram).transpose = ⊥ := by ext x; simp
  have h := specializePowerSum_skewSchur_transpose
    (fun k => (X (k - 1) : MvPolynomial ℕ ℚ)) A ⊥
  rw [hbot, TopologicalVertex.skewSchur_bot, TopologicalVertex.skewSchur_bot,
    specializePowerSum_eq_aeval_powerSumExpansion _ A] at h
  rw [powerSumExpansion, h]
  congr 2
  funext j
  rw [Nat.add_sub_cancel, pow_add, pow_add]
  ring

/-- **The character of the transposed diagram**: it is twisted by the sign of the permutations of
the cycle type, `(-1) ^ (|μ| - ℓ(μ))`. -/
theorem symmetricCharacter_transpose (A : YoungDiagram) (μ : ℕ →₀ ℕ) :
    symmetricCharacter A.transpose μ =
      (-1) ^ (Finsupp.weight partWeight μ + partCount μ) * symmetricCharacter A μ := by
  classical
  have hsign : ∀ ν : ℕ →₀ ℕ, aeval (R := ℚ) (fun j => (-1) ^ j * (X j : MvPolynomial ℕ ℚ)) (monomial ν 1) =
      monomial ν ((-1 : ℚ) ^ (Finsupp.weight partWeight ν + partCount ν)) := fun ν => by
    rw [aeval_monomial, map_one, one_mul, monomial_eq, Finsupp.prod, Finsupp.prod]
    simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul]
    congr 1
    rw [Finset.prod_pow_eq_pow_sum, map_pow, map_neg, map_one, Finsupp.weight_apply, partCount,
      Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib, neg_one_pow_eq_pow_mod_two,
      eq_comm, neg_one_pow_eq_pow_mod_two, eq_comm]
    congr 1
    rw [Finset.sum_nat_mod, eq_comm, Finset.sum_nat_mod, eq_comm]
    refine congrArg (· % 2) (Finset.sum_congr rfl fun j _ => ?_)
    simp only [partWeight, smul_eq_mul]
    rw [show ν j * (j + 1) + ν j = j * ν j + 2 * ν j by ring, Nat.add_mul_mod_self_left]
  have hc : (powerSumExpansion A.transpose).coeff μ =
      (-1) ^ (Finsupp.weight partWeight μ + partCount μ) * (powerSumExpansion A).coeff μ := by
    rw [powerSumExpansion_transpose]
    conv_lhs => rw [(powerSumExpansion A).as_sum]
    rw [map_sum, coeff_sum]
    have hterm : ∀ ν, aeval (fun j => (-1) ^ j * (X j : MvPolynomial ℕ ℚ))
        (monomial ν ((powerSumExpansion A).coeff ν)) = monomial ν
          ((-1) ^ (Finsupp.weight partWeight ν + partCount ν) *
            (powerSumExpansion A).coeff ν) := fun ν => by
      rw [show monomial ν ((powerSumExpansion A).coeff ν) =
          (powerSumExpansion A).coeff ν • monomial ν (1 : ℚ) by rw [smul_monomial, smul_eq_mul,
            mul_one], map_smul]
      rw [hsign, smul_monomial, smul_eq_mul, mul_comm]
    simp only [hterm, coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hμ
    · rfl
    · rw [notMem_support_iff.1 hμ, mul_zero]
  rw [symmetricCharacter, symmetricCharacter, hc]
  ring

/-- **Twisted orthogonality**: summed with `(-1) ^ ℓ(μ) / z_μ` over the partitions `μ` of `|A|`,
the characters of `A` and `B` pair `A` with its transpose. -/
theorem sum_neg_one_pow_symmetricCharacter_mul (A B : YoungDiagram) [Decidable (B = A.transpose)] :
    ∑ μ ∈ cycleTypes A.card,
        (-1 : ℚ) ^ partCount μ / cycleTypeCentralizer μ *
          (symmetricCharacter A μ * symmetricCharacter B μ) =
      if B = A.transpose then (-1) ^ A.card else 0 := by
  classical
  have hcard : A.transpose.card = A.card := Finset.card_map _
  have h := sum_coeff_mul_coeff_mul_centralizer A.transpose B
  rw [Finset.sum_subset (fun μ hμ => mem_cycleTypes.2 ((weight_eq_card_of_coeff_ne_zero
      (mem_support_iff.1 hμ)).trans hcard))
    (fun μ _ hμ => by rw [notMem_support_iff.1 hμ, zero_mul, zero_mul])] at h
  refine Eq.trans (Finset.sum_congr rfl fun μ hμ => ?_)
    ((Finset.mul_sum _ _ ((-1 : ℚ) ^ A.card)).symm.trans ?_) (b := ∑ μ ∈ cycleTypes A.card,
      (-1 : ℚ) ^ A.card * ((powerSumExpansion A.transpose).coeff μ *
        (powerSumExpansion B).coeff μ * cycleTypeCentralizer μ))
  · have hz : (cycleTypeCentralizer μ : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.2 (cycleTypeCentralizer_pos μ).ne'
    have ht := symmetricCharacter_transpose A μ
    rw [mem_cycleTypes.1 hμ, symmetricCharacter] at ht
    rw [show symmetricCharacter A μ = (-1 : ℚ) ^ (A.card + partCount μ) *
        ((cycleTypeCentralizer μ : ℚ) * (powerSumExpansion A.transpose).coeff μ) by
      rw [ht, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul], symmetricCharacter,
      pow_add]
    have hs : (-1 : ℚ) ^ partCount μ * (-1) ^ partCount μ = 1 := by
      rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
    field_simp
    linear_combination ((powerSumExpansion A.transpose).coeff μ *
      (powerSumExpansion B).coeff μ) * hs
  · rw [h]
    rcases eq_or_ne B A.transpose with rfl | hne
    · simp
    · rw [if_neg (Ne.symm hne), if_neg hne, mul_zero]

end SymmetricFunction

namespace TopologicalVertex

open SymmetricFunction

/-- **Gluing finitely many edges**: if the function of the two ends of the edges is a combination
of characters with coefficients `F`, its sum over the winding numbers `μ e`, partitions of `n e`,
with `(-1) ^ ℓ(μ e) / z_(μ e)` is the sum of the `F` at every diagram at one end and its transpose
at the other, with the sign `(-1) ^ n e`. -/
theorem sum_edges_eq_sum_diagrams {ι K : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup K]
    [Module ℚ K] (n : ι → ℕ) (F : (ι → YoungDiagram) → (ι → YoungDiagram) → K) :
    ∑ μ ∈ Fintype.piFinset fun e => cycleTypes (n e),
        (∏ e, (-1 : ℚ) ^ partCount (μ e) / cycleTypeCentralizer (μ e)) •
          ∑ a ∈ Fintype.piFinset fun e => (YoungDiagram.finite_setOf_card (n e)).toFinset,
            ∑ b ∈ Fintype.piFinset fun e => (YoungDiagram.finite_setOf_card (n e)).toFinset,
              (∏ e, symmetricCharacter (a e) (μ e) * symmetricCharacter (b e) (μ e)) • F a b =
      ∑ a ∈ Fintype.piFinset fun e => (YoungDiagram.finite_setOf_card (n e)).toFinset,
        (∏ e, (-1 : ℚ) ^ n e) • F a (fun e => (a e).transpose) := by
  classical
  simp only [Finset.smul_sum, smul_smul, ← Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hn : ∀ e, (a e).card = n e := fun e => by
    simpa using Fintype.mem_piFinset.1 ha e
  have ht : (fun e => (a e).transpose) ∈
      Fintype.piFinset fun e => (YoungDiagram.finite_setOf_card (n e)).toFinset :=
    Fintype.mem_piFinset.2 fun e => by
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact (Finset.card_map _).trans (hn e)
  have hb : ∀ b : ι → YoungDiagram,
      (∑ μ ∈ Fintype.piFinset fun e => cycleTypes (n e),
          ∏ e, (-1 : ℚ) ^ partCount (μ e) / cycleTypeCentralizer (μ e) *
            (symmetricCharacter (a e) (μ e) * symmetricCharacter (b e) (μ e))) =
        if b = fun e => (a e).transpose then ∏ e, (-1 : ℚ) ^ n e else 0 := fun b => by
    refine (Finset.prod_univ_sum (fun e => cycleTypes (n e)) fun e μ =>
      (-1 : ℚ) ^ partCount μ / cycleTypeCentralizer μ *
        (symmetricCharacter (a e) μ * symmetricCharacter (b e) μ)).symm.trans ?_
    simp only [← hn, sum_neg_one_pow_symmetricCharacter_mul, Finset.prod_ite_zero,
      Finset.mem_univ, true_implies, funext_iff]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun b _ => by
    rw [← Finset.sum_smul, hb b, ite_smul, zero_smul], Finset.sum_ite_eq', if_pos ht]

end TopologicalVertex
