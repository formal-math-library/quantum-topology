import Canon.Lemmas.QuantumMatrix.Basic
import Canon.Lemmas.QuantumMatrix.Det
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The quantum determinant of the transpose

The transpose of a quantum matrix is a quantum matrix, and so is every square submatrix whose
rows and columns are taken in increasing order. The quantum determinant, which is defined as a
sum over the permutations of the rows with the factors ordered by columns, can be expanded along
the first column (`QuantumGroup.qdet_succ_column_zero`). For a quantum matrix it agrees with the
quantum determinant of the transpose, that is with the sum over the permutations of the columns
with the factors ordered by rows (`QuantumGroup.qdet_transpose`).

The proof is by induction on the size: expand along the first column, expand the minors along
the first row, and compare with the same two expansions in the other order; the two double sums
agree term by term, because an entry of the first row commutes with an entry of the first column
that lies in another row and another column.

The last section gives the expansions of the quantum determinant of a quantum matrix along a
column and along a row, with the entries of another column or row
(`QuantumGroup.IsQMatrix.sum_mul_cofactor_col`, `QuantumGroup.IsQMatrix.sum_mul_cofactor_row`):
the matrix of quantum cofactors is a right inverse of a quantum matrix up to the quantum
determinant.
-/

namespace QuantumGroup

open Finset

variable {R : Type*} [CommRing R] {B : Type*} [Ring B] [Algebra R B]

namespace IsQMatrix

variable {n : ℕ} {q : Rˣ} {X : Fin n → Fin n → B}

/-- The transpose of a quantum matrix is a quantum matrix. -/
theorem transpose (h : IsQMatrix q X) : IsQMatrix q fun i j => X j i :=
  ⟨fun i _ _ hkl => h.col hkl i, fun _ _ k hij => h.row k hij,
    fun _ _ _ _ hij hkl => (h.anti hkl hij).symm, fun _ _ _ _ hij hkl => by
      rw [h.diag hkl hij, h.anti hkl hij]⟩

/-- A square submatrix of a quantum matrix, with rows and columns in increasing order, is a
quantum matrix. -/
theorem submatrix (h : IsQMatrix q X) {m : ℕ} {f g : Fin m → Fin n} (hf : StrictMono f)
    (hg : StrictMono g) : IsQMatrix q fun i j => X (f i) (g j) :=
  ⟨fun i _ _ hkl => h.row (f i) (hg hkl), fun _ _ k hij => h.col (hf hij) (g k),
    fun _ _ _ _ hij hkl => h.anti (hf hij) (hg hkl),
    fun _ _ _ _ hij hkl => h.diag (hf hij) (hg hkl)⟩

end IsQMatrix

section Perm

variable {n : ℕ}

/-- The permutation of `Fin (n + 1)` that sends `0` to `k` and `j + 1` to the `τ j`-th element
of the complement of `k`, in increasing order. -/
def permSucc (k : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  (finSuccEquiv' 0).trans ((Equiv.optionCongr τ).trans (finSuccEquiv' k).symm)

@[simp]
theorem permSucc_zero (k : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) : permSucc k τ 0 = k := by
  simp [permSucc]

@[simp]
theorem permSucc_succ (k : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) (j : Fin n) :
    permSucc k τ j.succ = k.succAbove (τ j) := by
  have : finSuccEquiv' (0 : Fin (n + 1)) j.succ = some j := by
    rw [finSuccEquiv'_eq_some, Fin.succAbove_zero]
  simp [permSucc, this]

/-- Every permutation of `Fin (n + 1)` is `permSucc k τ` for exactly one pair `(k, τ)`. -/
theorem permSucc_bijective :
    Function.Bijective fun p : Fin (n + 1) × Equiv.Perm (Fin n) => permSucc p.1 p.2 := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, τ⟩ ⟨k', τ'⟩ h
    have h0 : k = k' := by simpa using DFunLike.congr_fun h 0
    subst h0
    have h1 : τ = τ' := Equiv.ext fun j => by simpa using DFunLike.congr_fun h j.succ
    rw [h1]
  · simp [Fintype.card_perm, Nat.factorial_succ]

/-- The permutation `permSucc k τ` has `k` more inversions than `τ`. -/
theorem inversions_permSucc (k : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    inversions (permSucc k τ) = k + inversions τ := by
  unfold inversions
  rw [Finset.card_filter, Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Fin.sum_univ_succ]
  congr 1
  · rw [Fin.sum_univ_succ]
    simp only [lt_self_iff_false, false_and, if_false, zero_add, Fin.succ_pos, true_and,
      permSucc_zero, permSucc_succ, Fin.succAbove_lt_iff_castSucc_lt]
    rw [Equiv.sum_comp τ fun m => if m.castSucc < k then 1 else 0, ← Finset.card_filter]
    have h : (univ.filter fun m : Fin n => m.castSucc < k) =
        univ.filter fun m : Fin n => (m : ℕ) < k := by
      ext m
      simp [Fin.lt_def]
    rw [h, Fin.card_filter_val_lt]
    exact min_eq_right (Nat.lt_succ_iff.mp k.isLt)
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_succ]
    simp [Fin.succAbove_lt_succAbove_iff]

end Perm

/-- The expansion of the quantum determinant along the first column:
`det_q X = ∑ k, (-q)⁻¹ ^ k • X k 0 * det_q (X without row k and column 0)`. -/
theorem qdet_succ_column_zero {n : ℕ} (q : Rˣ) (X : Fin (n + 1) → Fin (n + 1) → B) :
    qdet q X = ∑ k : Fin (n + 1),
      (-(↑q⁻¹ : R)) ^ (k : ℕ) • (X k 0 * qdet q fun i j => X (k.succAbove i) j.succ) := by
  unfold qdet
  rw [← (Equiv.ofBijective _ permSucc_bijective).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [Equiv.ofBijective_apply, inversions_permSucc, List.ofFn_succ, List.prod_cons,
    permSucc_zero, permSucc_succ, pow_add, mul_smul, mul_smul_comm]

/-- The quantum determinant of a quantum matrix equals that of its transpose: the sum over the
permutations of the rows with the factors ordered by columns agrees with the sum over the
permutations of the columns with the factors ordered by rows. -/
theorem qdet_transpose {q : Rˣ} : ∀ {n : ℕ} {X : Fin n → Fin n → B}, IsQMatrix q X →
    qdet q (fun i j => X j i) = qdet q X
  | 0, X, _ => by simp [qdet]
  | 1, X, _ => by
    unfold qdet
    refine Finset.sum_congr rfl fun σ _ => ?_
    have : σ 0 = 0 := Subsingleton.elim _ _
    simp [this]
  | n + 2, X, hX => by
    have hs : StrictMono (Fin.succ : Fin (n + 1) → Fin (n + 2)) := Fin.strictMono_succ
    have ha : ∀ l : Fin (n + 2), StrictMono l.succAbove := fun l => Fin.strictMono_succAbove l
    have ha' : ∀ l : Fin (n + 1), StrictMono fun a : Fin n => (l.succAbove a).succ :=
      fun l => Fin.strictMono_succ.comp (Fin.strictMono_succAbove l)
    -- the minor without the rows `0`, `k + 1` and the columns `0`, `l + 1`
    have hM : ∀ k l : Fin (n + 1),
        qdet q (fun i j : Fin n => X (k.succAbove j).succ (l.succAbove i).succ) =
          qdet q fun i j : Fin n => X (k.succAbove i).succ (l.succAbove j).succ := fun k l =>
      qdet_transpose (X := fun i j : Fin n => X (k.succAbove i).succ (l.succAbove j).succ)
        (hX.submatrix (ha' k) (ha' l))
    have h1 : ∀ l : Fin (n + 2), qdet q (fun i j : Fin (n + 1) => X j.succ (l.succAbove i)) =
        qdet q fun i j : Fin (n + 1) => X i.succ (l.succAbove j) := fun l =>
      qdet_transpose (X := fun i j : Fin (n + 1) => X i.succ (l.succAbove j))
        (hX.submatrix hs (ha l))
    have h2 : ∀ k : Fin (n + 2), qdet q (fun i j : Fin (n + 1) => X (k.succAbove i) j.succ) =
        qdet q fun i j : Fin (n + 1) => X (k.succAbove j) i.succ := fun k =>
      (qdet_transpose (X := fun i j : Fin (n + 1) => X (k.succAbove i) j.succ)
        (hX.submatrix (ha k) hs)).symm
    rw [qdet_succ_column_zero q X, qdet_succ_column_zero q fun i j => X j i]
    simp only [h1, h2]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ (fun k : Fin (n + 2) => _)]
    congr 1
    · have h0 := h1 0
      simp only [Fin.succAbove_zero] at h0 ⊢
      rw [h0]
    · have e1 : ∀ l : Fin (n + 1),
          qdet q (fun i j : Fin (n + 1) => X i.succ (l.succ.succAbove j)) =
            ∑ k : Fin (n + 1), (-(↑q⁻¹ : R)) ^ (k : ℕ) • (X k.succ 0 *
              qdet q fun i j : Fin n => X (k.succAbove i).succ (l.succAbove j).succ) := fun l => by
        rw [qdet_succ_column_zero]
        simp only [Fin.succ_succAbove_zero, Fin.succ_succAbove_succ]
      have e2 : ∀ k : Fin (n + 1),
          qdet q (fun i j : Fin (n + 1) => X (k.succ.succAbove j) i.succ) =
            ∑ l : Fin (n + 1), (-(↑q⁻¹ : R)) ^ (l : ℕ) • (X 0 l.succ *
              qdet q fun i j : Fin n => X (k.succAbove i).succ (l.succAbove j).succ) := fun k => by
        rw [qdet_succ_column_zero]
        simp only [Fin.succ_succAbove_zero, Fin.succ_succAbove_succ, hM]
      simp only [e1, e2, Finset.mul_sum, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      have hc : X 0 l.succ * X k.succ 0 = X k.succ 0 * X 0 l.succ :=
        hX.anti (Fin.succ_pos k) (Fin.succ_pos l)
      simp only [mul_smul_comm, smul_smul, ← mul_assoc, hc, Fin.val_succ]
      congr 1
      ring

/-! ### Cofactor expansions -/

/-- The sequence of columns `l, 0, …, ĵ, …, n` is the permutation `permSucc j 1` when `l = j`. -/
theorem cons_succAbove_eq_permSucc {n : ℕ} (j : Fin (n + 1)) :
    (Fin.cons j j.succAbove : Fin (n + 1) → Fin (n + 1)) = ⇑(permSucc j 1) := by
  funext a
  refine Fin.cases ?_ (fun b => ?_) a
  · simp
  · simp

/-- The expansion of the quantum determinant of a quantum matrix along a column, with the
entries of another column: `∑ k, (-q)⁻¹ ^ k • X k l * det_q (X without row k and column j)` is
`(-q)⁻¹ ^ j • det_q X` if `l = j` and `0` otherwise. -/
theorem IsQMatrix.sum_mul_cofactor_col {n : ℕ} {q : Rˣ} {X : Fin (n + 1) → Fin (n + 1) → B}
    (hX : IsQMatrix q X) (l j : Fin (n + 1)) :
    ∑ k : Fin (n + 1), (-(↑q⁻¹ : R)) ^ (k : ℕ) •
        (X k l * qdet q fun a b => X (k.succAbove a) (j.succAbove b)) =
      if l = j then (-(↑q⁻¹ : R)) ^ (j : ℕ) • qdet q X else 0 := by
  have h := hX.sum_perm_prod_col (Fin.cons l j.succAbove : Fin (n + 1) → Fin (n + 1))
  have e : ∑ σ : Equiv.Perm (Fin (n + 1)), (-(↑q⁻¹ : R)) ^ inversions σ •
        (List.ofFn fun a => X (σ a) ((Fin.cons l j.succAbove : Fin (n + 1) → Fin (n + 1)) a)).prod =
      ∑ k : Fin (n + 1), (-(↑q⁻¹ : R)) ^ (k : ℕ) •
        (X k l * qdet q fun a b => X (k.succAbove a) (j.succAbove b)) := by
    unfold qdet
    rw [← (Equiv.ofBijective _ permSucc_bijective).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [Equiv.ofBijective_apply, inversions_permSucc, List.ofFn_succ, List.prod_cons,
      permSucc_zero, permSucc_succ, Fin.cons_zero, Fin.cons_succ, pow_add, mul_smul,
      mul_smul_comm]
  rw [← e, h]
  by_cases hlj : l = j
  · subst hlj
    rw [if_pos rfl, cons_succAbove_eq_permSucc, if_pos (permSucc l 1).injective,
      inversions_permSucc, Equiv.Perm.coe_one, inversions_id, add_zero]
  · rw [if_neg hlj, if_neg]
    intro hinj
    obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hlj
    have h0 : (Fin.cons l j.succAbove : Fin (n + 1) → Fin (n + 1)) 0 =
        (Fin.cons l j.succAbove : Fin (n + 1) → Fin (n + 1)) a.succ := by
      rw [Fin.cons_zero, Fin.cons_succ, ha]
    exact (Fin.succ_ne_zero a) (hinj h0).symm

/-- The expansion of the quantum determinant of a quantum matrix along a row, with the entries
of another row: `∑ k, (-q)⁻¹ ^ k • X l k * det_q (X without row j and column k)` is
`(-q)⁻¹ ^ j • det_q X` if `l = j` and `0` otherwise. -/
theorem IsQMatrix.sum_mul_cofactor_row {n : ℕ} {q : Rˣ} {X : Fin (n + 1) → Fin (n + 1) → B}
    (hX : IsQMatrix q X) (l j : Fin (n + 1)) :
    ∑ k : Fin (n + 1), (-(↑q⁻¹ : R)) ^ (k : ℕ) •
        (X l k * qdet q fun a b => X (j.succAbove a) (k.succAbove b)) =
      if l = j then (-(↑q⁻¹ : R)) ^ (j : ℕ) • qdet q X else 0 := by
  have h := hX.transpose.sum_mul_cofactor_col l j
  rw [qdet_transpose hX] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← qdet_transpose (X := fun a b => X (j.succAbove a) (k.succAbove b))
    (hX.submatrix (Fin.strictMono_succAbove j) (Fin.strictMono_succAbove k))]

end QuantumGroup
