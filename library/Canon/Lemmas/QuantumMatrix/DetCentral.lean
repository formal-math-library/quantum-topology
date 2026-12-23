import Canon.Lemmas.QuantumMatrix.OqM
import Canon.Lemmas.QuantumMatrix.Transpose
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Data.Fin.Rev

/-!
# The quantum determinant is central

For a quantum matrix `X` (for the unit `q`) with entries in an algebra `B`:

* `QuantumGroup.IsQMatrix.opposite`: read in the opposite algebra, `X` is a quantum matrix for `q⁻¹`;
* `QuantumGroup.IsQMatrix.qdet_opposite`: its quantum determinant for `q⁻¹` in the opposite algebra is
  the quantum determinant of `X`, so the quantum determinant can also be computed with the
  factors in the reverse order and the weights `(-q) ^ ℓ(σ)`;
* `QuantumGroup.IsQMatrix.sum_cofactor_mul_row`: the expansion along a row with the entries on
  the right of the minors;
* `QuantumGroup.IsQMatrix.qdet_commute`: the quantum determinant commutes with every entry
  of `X`;
* `QuantumGroup.OqM.det_commute`: the quantum determinant commutes with every element of the
  quantum matrix algebra `O_q(M_n)`.
-/

open MulOpposite

namespace QuantumGroup

variable {R : Type*} [CommRing R] {B : Type*} [Ring B] [Algebra R B] {q : Rˣ}

section Reverse

variable {n : ℕ}

/-- The reverse of the list of values of a sequence is the list of values of the reversed
sequence. -/
theorem reverse_ofFn_eq {α : Type*} (f : Fin n → α) :
    (List.ofFn f).reverse = List.ofFn fun i => f i.rev := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_reverse, List.getElem_ofFn, List.length_ofFn]
    congr 1
    ext
    simp only [Fin.val_rev]
    simp only [List.length_reverse, List.length_ofFn] at h1
    omega

/-- The reversal of `Fin n` has every pair of positions as an inversion, and a permutation
composed with the reversal has as inversions the pairs that are not inversions of the
permutation. -/
theorem inversions_comp_rev_add (τ : Equiv.Perm (Fin n)) :
    inversions (fun a : Fin n => τ a.rev) + inversions τ =
      inversions (Fin.rev : Fin n → Fin n) := by
  classical
  unfold inversions
  have h1 : (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ Fin.rev p.2 < Fin.rev p.1) =
      Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.rev_lt_rev, and_self]
  have h2 : (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ τ p.2.rev < τ p.1.rev).card =
      ((Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2).filter
        fun p => ¬ τ p.2 < τ p.1).card := by
    refine Finset.card_bij (fun p _ => (p.2.rev, p.1.rev)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨Fin.rev_lt_rev.2 hp.1, not_lt.2 hp.2.le⟩
    · intro p _ p' _ h
      simp only [Prod.mk.injEq, Fin.rev_inj] at h
      exact Prod.ext h.2 h.1
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨(p.2.rev, p.1.rev), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.rev_lt_rev, Fin.rev_rev]
      refine ⟨hp.1, lt_of_le_of_ne (not_lt.1 hp.2) fun h => ?_⟩
      exact hp.1.ne (τ.injective h)
  have h3 : (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ τ p.2 < τ p.1) =
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2).filter fun p => τ p.2 < τ p.1 := by
    rw [Finset.filter_filter]
  rw [h1, h2, h3, add_comm]
  exact Finset.card_filter_add_card_filter_not _

end Reverse

section Op

variable {n : ℕ} {X : Fin n → Fin n → B}

/-- Read in the opposite algebra, a quantum matrix for `q` is a quantum matrix for `q⁻¹`. -/
theorem IsQMatrix.opposite (hX : IsQMatrix q X) :
    IsQMatrix q⁻¹ fun i j => MulOpposite.op (X i j) := by
  have hq : (↑q⁻¹ : R) * (q : R) = 1 := by simp
  refine ⟨fun i k l hkl => ?_, fun i j k hij => ?_, fun i j k l hij hkl => ?_,
    fun i j k l hij hkl => ?_⟩
  · rw [← op_mul, ← op_mul, ← op_smul, hX.row i hkl, smul_smul, hq, one_smul]
  · rw [← op_mul, ← op_mul, ← op_smul, hX.col hij k, smul_smul, hq, one_smul]
  · rw [← op_mul, ← op_mul, hX.anti hij hkl]
  · rw [← op_mul, ← op_mul, ← op_mul, ← op_smul, ← op_add, inv_inv, hX.diag hij hkl,
      hX.anti hij hkl]
    congr 1
    module

/-- The quantum determinant for `q⁻¹` of a quantum matrix for `q`, read in the opposite algebra,
is its quantum determinant: `det_q X` is also the sum over the permutations `σ` of
`(-q) ^ ℓ(σ)` times the product of the `X (σ i) i` in the order of decreasing `i`. -/
theorem IsQMatrix.qdet_opposite (hX : IsQMatrix q X) :
    qdet q⁻¹ (fun i j => MulOpposite.op (X i j)) = MulOpposite.op (qdet q X) := by
  have hq : (-(q : R)) * (-(↑q⁻¹ : R)) = 1 := by simp
  have hprod : ∀ σ : Equiv.Perm (Fin n), (List.ofFn fun i => MulOpposite.op (X (σ i) i)).prod =
      MulOpposite.op (List.ofFn fun a : Fin n =>
        X ((σ * (Fin.revPerm : Equiv.Perm (Fin n))) a) a.rev).prod := fun σ => by
    rw [op_list_prod, List.map_ofFn, reverse_ofFn_eq]
    congr 2
    funext a
    simp [Fin.revPerm_apply]
  have hinv : ∀ τ : Equiv.Perm (Fin n),
      (-(q : R)) ^ inversions (τ * (Fin.revPerm : Equiv.Perm (Fin n))) =
        (-(q : R)) ^ inversions (Fin.rev : Fin n → Fin n) * (-(↑q⁻¹ : R)) ^ inversions τ :=
    fun τ => by
      have h := inversions_comp_rev_add τ
      have e : inversions (τ * (Fin.revPerm : Equiv.Perm (Fin n))) =
          inversions fun a : Fin n => τ a.rev := rfl
      rw [e, ← h, pow_add, mul_assoc, ← mul_pow, hq, one_pow, mul_one]
  have hcol := hX.sum_perm_prod_col (Fin.rev : Fin n → Fin n)
  rw [if_pos Fin.rev_injective] at hcol
  unfold qdet
  simp only [inv_inv, hprod, ← op_smul, ← Finset.op_sum]
  congr 1
  rw [← Equiv.sum_comp (Equiv.mulRight (Fin.revPerm : Equiv.Perm (Fin n)))]
  simp only [Equiv.coe_mulRight, mul_assoc]
  have hrr : (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 := by
    ext a
    simp [Fin.revPerm_apply]
  simp only [hrr, mul_one, hinv, mul_smul, ← Finset.smul_sum]
  rw [hcol, smul_smul, ← mul_pow, hq, one_pow, one_smul]
  rfl

end Op

section Central

/-- The expansion of the quantum determinant of a quantum matrix along a row, with the entries
of another row, the entries standing on the right of the minors:
`∑ k, (-q) ^ k • det_q (X without row j and column k) * X l k` is `(-q) ^ j • det_q X` if
`l = j` and `0` otherwise. -/
theorem IsQMatrix.sum_cofactor_mul_row {n : ℕ} {X : Fin (n + 1) → Fin (n + 1) → B}
    (hX : IsQMatrix q X) (l j : Fin (n + 1)) :
    ∑ k : Fin (n + 1), (-(q : R)) ^ (k : ℕ) •
        ((qdet q fun a b => X (j.succAbove a) (k.succAbove b)) * X l k) =
      if l = j then (-(q : R)) ^ (j : ℕ) • qdet q X else 0 := by
  have h := hX.opposite.sum_mul_cofactor_row l j
  have hminor : ∀ k : Fin (n + 1),
      qdet q⁻¹ (fun a b => MulOpposite.op (X (j.succAbove a) (k.succAbove b))) =
        MulOpposite.op (qdet q fun a b => X (j.succAbove a) (k.succAbove b)) := fun k =>
    (hX.submatrix (Fin.strictMono_succAbove j) (Fin.strictMono_succAbove k)).qdet_opposite
  simp only [hminor, hX.qdet_opposite, inv_inv, ← op_mul, ← op_smul, ← Finset.op_sum] at h
  apply MulOpposite.op_injective
  rw [h]
  split_ifs <;> simp

/-- The quantum determinant of a quantum matrix commutes with its entries. -/
theorem IsQMatrix.qdet_commute : ∀ {n : ℕ} {X : Fin n → Fin n → B}, IsQMatrix q X →
    ∀ i j : Fin n, Commute (qdet q X) (X i j)
  | 0, _, _, i, _ => i.elim0
  | n + 1, X, hX, b, a => by
    have hq : ∀ N : ℕ, (-(↑q⁻¹ : R)) ^ N * (-(q : R)) ^ N = 1 := fun N => by
      rw [← mul_pow]
      simp
    -- the matrix of cofactors, indexed by the removed row and the removed column
    let P : Fin (n + 1) → Fin (n + 1) → B := fun r c =>
      ((-(q : R)) ^ (c : ℕ) * (-(↑q⁻¹ : R)) ^ (r : ℕ)) •
        qdet q fun a b => X (r.succAbove a) (c.succAbove b)
    have h1 : ∀ l j : Fin (n + 1), ∑ k, P j k * X l k = if l = j then qdet q X else 0 := by
      intro l j
      have h := congrArg (fun z => (-(↑q⁻¹ : R)) ^ (j : ℕ) • z) (hX.sum_cofactor_mul_row l j)
      simp only [Finset.smul_sum, smul_smul] at h
      rw [show (∑ k, P j k * X l k) = ∑ k : Fin (n + 1), ((-(↑q⁻¹ : R)) ^ (j : ℕ) *
          (-(q : R)) ^ (k : ℕ)) • ((qdet q fun a b => X (j.succAbove a) (k.succAbove b)) * X l k)
        from Finset.sum_congr rfl fun k _ => by simp only [P, smul_mul_assoc, mul_comm], h]
      split_ifs
      · rw [smul_smul, hq, one_smul]
      · rw [smul_zero]
    have h2 : ∀ l j : Fin (n + 1), ∑ k, X k l * P k j = if l = j then qdet q X else 0 := by
      intro l j
      have h := congrArg (fun z => (-(q : R)) ^ (j : ℕ) • z) (hX.sum_mul_cofactor_col l j)
      simp only [Finset.smul_sum, smul_smul] at h
      rw [show (∑ k, X k l * P k j) = ∑ k : Fin (n + 1), ((-(q : R)) ^ (j : ℕ) *
          (-(↑q⁻¹ : R)) ^ (k : ℕ)) • (X k l * qdet q fun a b => X (k.succAbove a) (j.succAbove b))
        from Finset.sum_congr rfl fun k _ => by simp only [P, mul_smul_comm], h]
      split_ifs
      · rw [smul_smul, mul_comm, hq, one_smul]
      · rw [smul_zero]
    have e1 : ∑ k, ∑ l, X k a * P k l * X b l = X b a * qdet q X := by
      simp only [mul_assoc, ← Finset.mul_sum, h1]
      simp
    have e2 : ∑ k, ∑ l, X k a * P k l * X b l = qdet q X * X b a := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, h2]
      simp
    exact e2.symm.trans e1

end Central

namespace OqM

variable {R : Type*} [CommRing R] {q : Rˣ} {n : ℕ}

/-- The quantum determinant commutes with every element of `O_q(M_n)`. -/
theorem det_commute (a : OqM R q n) : Commute (det R q n) a := by
  induction a using induction_on with
  | algebraMap r => exact Algebra.commute_algebraMap_right r _
  | x i j => exact isQMatrix_x.qdet_commute i j
  | add a b ha hb => exact ha.add_right hb
  | mul a b ha hb => exact ha.mul_right hb

end OqM

end QuantumGroup
