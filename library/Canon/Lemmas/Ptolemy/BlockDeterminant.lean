/-
Determinants of matrices built from initial columns of several families of vectors.
-/
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SemiringInverse

/-!
# Determinants of blocks of initial columns

For four sequences `c i` of vectors of size `n` and four numbers `t i` with sum `n`, the
determinant of the vectors `c i j`, `j < t i`, in lexicographic order of `(i, j)`. These are the
Ptolemy coordinates of four cosets of the unitriangular matrices, the sequences being the columns
of representatives.

## Main results

* `Ptolemy.seqDet_insertSeq`: moving a column to the front.
* `Ptolemy.blockDet_add_single`: one more column in a block.
* `Ptolemy.blockDet_eq_of_sub_mem_span`: invariance under unitriangular changes in each block.
* `Ptolemy.blockDet_comp_perm`: relabelling of the blocks by a map increasing on the support.
* `Ptolemy.blockDet_ptolemy`: the Ptolemy relation.
-/

open Finset Matrix

namespace Ptolemy

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The determinant of the first `n` members of a sequence of vectors, taken as columns. -/
def seqDet (U : ℕ → Fin n → R) : R :=
  (Matrix.of fun r (k : Fin n) => U k r).det

lemma seqDet_congr {U V : ℕ → Fin n → R} (h : ∀ k < n, U k = V k) : seqDet U = seqDet V := by
  simp only [seqDet]
  congr 1
  ext r k
  exact congrFun (h k k.2) r

lemma seqDet_eq_zero {U : ℕ → Fin n → R} {k l : ℕ} (hk : k < n) (hl : l < n) (hkl : k ≠ l)
    (h : U k = U l) : seqDet U = 0 :=
  det_zero_of_column_eq (i := ⟨k, hk⟩) (j := ⟨l, hl⟩) (by simpa [Fin.ext_iff] using hkl)
    fun r => congrFun h r

lemma seqDet_map (B : Matrix (Fin n) (Fin n) R) (U : ℕ → Fin n → R) :
    seqDet (fun k => B.mulVec (U k)) = B.det * seqDet U := by
  rw [seqDet, seqDet, ← det_mul]
  rfl

/-- The sequence with `v` inserted at place `p`. -/
def insertSeq {α : Type*} (p : ℕ) (v : α) (U : ℕ → α) (k : ℕ) : α :=
  if k < p then U k else if k = p then v else U (k - 1)

lemma insertSeq_comm {α : Type*} (p : ℕ) (v w : α) (U : ℕ → α) :
    insertSeq 0 w (insertSeq p v U) = insertSeq (p + 1) v (insertSeq 0 w U) := by
  funext k
  obtain - | k := k
  · simp [insertSeq]
  · simp only [insertSeq, Nat.not_lt_zero, if_false, Nat.add_sub_cancel, Nat.succ_ne_zero,
      add_lt_add_iff_right, add_left_inj]
    split_ifs with h₁ h₂ <;> first | rfl | omega

/-- Moving the column at place `p` to the front changes the sign by `(-1) ^ p`. -/
lemma seqDet_insertSeq (p : ℕ) (hp : p < n) (v : Fin n → R) (U : ℕ → Fin n → R) :
    seqDet (insertSeq p v U) = (-1) ^ p * seqDet (insertSeq 0 v U) := by
  have : NeZero n := ⟨by omega⟩
  have key : (Matrix.of fun r (k : Fin n) => insertSeq p v U k r) =
      (Matrix.of fun r (k : Fin n) => insertSeq 0 v U k r).submatrix id
        (Fin.cycleRange ⟨p, hp⟩) := by
    ext r k
    simp only [submatrix_apply, of_apply, id_eq]
    rcases lt_trichotomy (k : ℕ) p with hk | hk | hk
    · rw [Fin.coe_cycleRange_of_lt (show k < ⟨p, hp⟩ from hk)]
      simp [insertSeq, hk]
    · rw [Fin.cycleRange_of_eq (show k = ⟨p, hp⟩ from Fin.ext hk)]
      simp [insertSeq, hk]
    · rw [Fin.cycleRange_of_gt (show (⟨p, hp⟩ : Fin n) < k from hk)]
      simp [insertSeq, hk.not_gt, hk.ne', (lt_of_le_of_lt (Nat.zero_le p) hk).ne']
  rw [seqDet, key, det_permute', Fin.sign_cycleRange]
  simp [seqDet]

lemma of_insertSeq_zero (hn : 0 < n) (U : ℕ → Fin n → R) (x : Fin n → R) :
    (Matrix.of fun r (k : Fin n) => insertSeq 0 x U k r) =
      Matrix.updateCol (Matrix.of fun r (k : Fin n) => insertSeq 0 0 U k r) ⟨0, hn⟩ x := by
  ext r k
  rw [Matrix.updateCol_apply, of_apply, of_apply]
  simp only [insertSeq, Nat.not_lt_zero, if_false]
  by_cases hk : (k : ℕ) = 0
  · rw [if_pos hk, if_pos (Fin.ext hk)]
  · rw [if_neg hk, if_neg hk, if_neg fun h => hk (congrArg Fin.val h)]

/-- The determinant as a linear function of a vector put in front. -/
def consDet (hn : 0 < n) (U : ℕ → Fin n → R) : (Fin n → R) →ₗ[R] R where
  toFun v := seqDet (insertSeq 0 v U)
  map_add' v w := by
    rw [seqDet, seqDet, seqDet, of_insertSeq_zero hn U (v + w), of_insertSeq_zero hn U v,
      of_insertSeq_zero hn U w, det_updateCol_add]
  map_smul' a v := by
    rw [seqDet, seqDet, of_insertSeq_zero hn U (a • v), of_insertSeq_zero hn U v,
      det_updateCol_smul, RingHom.id_apply, smul_eq_mul]

lemma consDet_apply (hn : 0 < n) (U : ℕ → Fin n → R) (v : Fin n → R) :
    consDet hn U v = seqDet (insertSeq 0 v U) :=
  rfl

lemma consDet_self (hn : 0 < n) (U : ℕ → Fin n → R) {k : ℕ} (hk : k + 1 < n) :
    consDet hn U (U k) = 0 :=
  seqDet_eq_zero hn hk (Nat.succ_ne_zero k).symm (by simp [insertSeq])

/-- Exchanging the first two columns. -/
lemma seqDet_cons_cons (hn : 1 < n) (v w : Fin n → R) (U : ℕ → Fin n → R) :
    seqDet (insertSeq 0 v (insertSeq 0 w U)) = -seqDet (insertSeq 0 w (insertSeq 0 v U)) := by
  rw [insertSeq_comm 0 w v U, zero_add, seqDet_insertSeq 1 hn]
  simp

/-- Adding to every column a combination of the earlier ones keeps the determinant. -/
lemma seqDet_eq_of_sub_mem_span {U V : ℕ → Fin n → R}
    (h : ∀ k < n, V k - U k ∈ Submodule.span R (U '' Set.Iio k)) : seqDet V = seqDet U := by
  suffices ∀ j ≤ n, seqDet (fun k => if k < j then U k else V k) = seqDet V by
    refine (this n le_rfl).symm.trans (seqDet_congr fun k hk => if_pos hk)
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hj
    rw [← ih (Nat.le_of_succ_le hj)]
    set W : ℕ → Fin n → R := fun k => if k < j then U k else V (k + 1) with hW
    have hn : 0 < n := by omega
    have e : ∀ x, seqDet (fun k => if k < j then U k else if k = j then x else V k) =
        (-1) ^ j * consDet hn W x := fun x => by
      rw [consDet_apply, ← seqDet_insertSeq j (by omega)]
      refine seqDet_congr fun k _ => ?_
      simp only [insertSeq, hW]
      split_ifs with h₁ h₂ h₃
      · rfl
      · rfl
      · omega
      · rw [Nat.sub_add_cancel (by omega)]
    have e₁ : (fun k => if k < j + 1 then U k else V k) =
        fun k => if k < j then U k else if k = j then U j else V k := by
      funext k
      split_ifs with h₁ h₂ h₃ <;> first | rfl | omega | skip
      subst h₃; rfl
    have e₂ : (fun k => if k < j then U k else V k) =
        fun k => if k < j then U k else if k = j then V j else V k := by
      funext k
      split_ifs with h₁ h₂ <;> first | rfl | omega | skip
      subst h₂; rfl
    rw [e₁, e₂, e, e]
    congr 1
    have : Submodule.span R (U '' Set.Iio j) ≤ LinearMap.ker (consDet hn W) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨l, hl, rfl⟩
      have hl' : l < j := hl
      have : W l = U l := if_pos hl'
      rw [SetLike.mem_coe, LinearMap.mem_ker, ← this]
      exact consDet_self hn W (by omega)
    have := LinearMap.mem_ker.1 (this (h j (by omega)))
    rw [map_sub, sub_eq_zero] at this
    exact this.symm

/-- The first `n` members span all vectors if their determinant is a unit. -/
lemma exists_sum_eq_of_isUnit_seqDet {U : ℕ → Fin n → R} (h : IsUnit (seqDet U))
    (v : Fin n → R) : ∃ x : Fin n → R, ∑ k : Fin n, x k • U k = v := by
  obtain ⟨x, hx⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 h) v
  refine ⟨x, funext fun r => ?_⟩
  rw [← hx]
  simp [mulVec, dotProduct, mul_comm]

/-- The columns of a matrix as a sequence, continued by zeros. -/
def colSeq (A : Matrix (Fin n) (Fin n) R) (j : ℕ) : Fin n → R :=
  if h : j < n then fun r => A r ⟨j, h⟩ else 0

lemma colSeq_apply (A : Matrix (Fin n) (Fin n) R) {j : ℕ} (h : j < n) (r : Fin n) :
    colSeq A j r = A r ⟨j, h⟩ := by
  rw [colSeq, dif_pos h]

lemma colSeq_mul (A B : Matrix (Fin n) (Fin n) R) (j : ℕ) :
    colSeq (A * B) j = A.mulVec (colSeq B j) := by
  by_cases h : j < n
  · ext r
    rw [colSeq_apply _ h, mul_apply]
    simp [mulVec, dotProduct, colSeq_apply _ h]
  · simp [colSeq, h]

lemma seqDet_colSeq (A : Matrix (Fin n) (Fin n) R) : seqDet (colSeq A) = A.det := by
  rw [seqDet]
  congr 1
  ext r k
  rw [of_apply, colSeq_apply _ k.2]

/-! ### Four blocks -/

/-- The members of four sequences, the first `t 0` of the first, then the first `t 1` of the
second, and so on. -/
def blockCol {α : Type*} (c : Fin 4 → ℕ → α) (t : Fin 4 → ℕ) (k : ℕ) : α :=
  if k < t 0 then c 0 k
  else if k < t 0 + t 1 then c 1 (k - t 0)
  else if k < t 0 + t 1 + t 2 then c 2 (k - (t 0 + t 1))
  else c 3 (k - (t 0 + t 1 + t 2))

/-- The place at which the block `i` begins. -/
def blockStart (t : Fin 4 → ℕ) (i : Fin 4) : ℕ :=
  ∑ l, if l < i then t l else 0

lemma blockStart_values (t : Fin 4 → ℕ) :
    blockStart t 0 = 0 ∧ blockStart t 1 = t 0 ∧ blockStart t 2 = t 0 + t 1 ∧
      blockStart t 3 = t 0 + t 1 + t 2 := by
  simp [blockStart, Fin.sum_univ_four]

lemma blockStart_add_le (t : Fin 4 → ℕ) (i : Fin 4) : blockStart t i + t i ≤ ∑ l, t l := by
  obtain ⟨h0, h1, h2, h3⟩ := blockStart_values t
  rw [Fin.sum_univ_four]
  fin_cases i <;> simp_all <;> omega

lemma blockCol_start_add {α : Type*} (c : Fin 4 → ℕ → α) {t : Fin 4 → ℕ} {i : Fin 4} {j : ℕ}
    (h : j < t i) : blockCol c t (blockStart t i + j) = c i j := by
  obtain ⟨h0, h1, h2, h3⟩ := blockStart_values t
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h ⊢
  · rw [h0, zero_add, blockCol, if_pos h]
  · rw [h1, blockCol, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  · rw [h2, blockCol, if_neg (by omega), if_neg (by omega), if_pos (by omega),
      Nat.add_sub_cancel_left]
  · rw [h3, blockCol, if_neg (by omega), if_neg (by omega), if_neg (by omega),
      Nat.add_sub_cancel_left]

lemma exists_start_add {t : Fin 4 → ℕ} {k : ℕ} (h : k < ∑ l, t l) :
    ∃ (i : Fin 4) (j : ℕ), j < t i ∧ k = blockStart t i + j := by
  obtain ⟨h0, h1, h2, h3⟩ := blockStart_values t
  rw [Fin.sum_univ_four] at h
  by_cases a0 : k < t 0
  · exact ⟨0, k, a0, by omega⟩
  by_cases a1 : k < t 0 + t 1
  · exact ⟨1, k - t 0, by omega, by omega⟩
  by_cases a2 : k < t 0 + t 1 + t 2
  · exact ⟨2, k - (t 0 + t 1), by omega, by omega⟩
  exact ⟨3, k - (t 0 + t 1 + t 2), by omega, by omega⟩

/-- The determinant of the first `t i` vectors of each of the four sequences. -/
def blockDet (c : Fin 4 → ℕ → Fin n → R) (t : Fin 4 → ℕ) : R :=
  seqDet (blockCol c t)

lemma blockDet_congr {c c' : Fin 4 → ℕ → Fin n → R} {t : Fin 4 → ℕ} (ht : ∑ i, t i = n)
    (h : ∀ i, ∀ j < t i, c i j = c' i j) : blockDet c t = blockDet c' t := by
  refine seqDet_congr fun k hk => ?_
  obtain ⟨i, j, hj, rfl⟩ := exists_start_add (ht.symm ▸ hk)
  rw [blockCol_start_add c hj, blockCol_start_add c' hj, h i j hj]

lemma blockDet_map (B : Matrix (Fin n) (Fin n) R) (c : Fin 4 → ℕ → Fin n → R) {t : Fin 4 → ℕ}
    (ht : ∑ i, t i = n) : blockDet (fun i j => B.mulVec (c i j)) t = B.det * blockDet c t := by
  rw [blockDet, blockDet, ← seqDet_map]
  refine seqDet_congr fun k hk => ?_
  obtain ⟨i, j, hj, rfl⟩ := exists_start_add (ht.symm ▸ hk)
  simp only [blockCol_start_add _ hj]

/-- Unitriangular changes within the blocks keep the determinant. -/
lemma blockDet_eq_of_sub_mem_span {c c' : Fin 4 → ℕ → Fin n → R} {t : Fin 4 → ℕ}
    (ht : ∑ i, t i = n)
    (h : ∀ i, ∀ j < t i, c' i j - c i j ∈ Submodule.span R (c i '' Set.Iio j)) :
    blockDet c' t = blockDet c t := by
  refine seqDet_eq_of_sub_mem_span fun k hk => ?_
  obtain ⟨i, j, hj, rfl⟩ := exists_start_add (ht.symm ▸ hk)
  rw [blockCol_start_add _ hj, blockCol_start_add _ hj]
  refine Submodule.span_mono ?_ (h i j hj)
  rintro _ ⟨l, hl, rfl⟩
  have hl' : l < j := hl
  exact ⟨blockStart t i + l, show blockStart t i + l < blockStart t i + j by omega,
    blockCol_start_add c (hl'.trans hj)⟩

/-- Relabelling the blocks by a permutation that is increasing on the blocks in use. -/
lemma blockDet_comp_perm {c c' : Fin 4 → ℕ → Fin n → R} {t q : Fin 4 → ℕ} (φ : Equiv.Perm (Fin 4))
    (hq : ∀ i, q (φ i) = t i) (hφ : ∀ i l, t i ≠ 0 → t l ≠ 0 → i < l → φ i < φ l)
    (hc : ∀ i, ∀ j < t i, c' (φ i) j = c i j) (ht : ∑ i, t i = n) :
    blockDet c' q = blockDet c t := by
  refine seqDet_congr fun k hk => ?_
  obtain ⟨i, j, hj, rfl⟩ := exists_start_add (ht.symm ▸ hk)
  rw [blockCol_start_add c hj, ← hc i j hj]
  have : blockStart q (φ i) = blockStart t i := by
    rw [blockStart, blockStart, ← Equiv.sum_comp φ]
    refine Finset.sum_congr rfl fun l _ => ?_
    rcases eq_or_ne (t l) 0 with hl | hl
    · simp [hq, hl]
    · have hi : t i ≠ 0 := by omega
      rcases lt_trichotomy l i with h | h | h
      · rw [if_pos h, if_pos (hφ l i hl hi h), hq]
      · subst h; simp
      · rw [if_neg h.not_gt, if_neg (hφ i l hi hl h).not_gt]
  rw [← this, blockCol_start_add c' (by rw [hq]; exact hj)]

lemma blockCol_add_single {α : Type*} (c : Fin 4 → ℕ → α) (t : Fin 4 → ℕ) (i : Fin 4) {k : ℕ}
    (hk : k ≤ ∑ l, t l) :
    blockCol c (t + Pi.single i 1) k =
      insertSeq (blockStart t i + t i) (c i (t i)) (blockCol c t) k := by
  obtain ⟨h0, h1, h2, h3⟩ := blockStart_values t
  rw [Fin.sum_univ_four] at hk
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h0, h1, h2, h3, blockCol, insertSeq,
      Pi.add_apply, Pi.single_apply, Fin.reduceEq, if_true, if_false] <;>
    split_ifs <;> first | rfl | omega | (congr 1; omega)

/-- One more column in the block `i`, moved to the front. -/
lemma blockDet_add_single (hn : 0 < n) (c : Fin 4 → ℕ → Fin n → R) {t : Fin 4 → ℕ}
    (ht : ∑ l, t l + 1 = n) (i : Fin 4) :
    blockDet c (t + Pi.single i 1) =
      (-1) ^ (blockStart t i + t i) * consDet hn (blockCol c t) (c i (t i)) := by
  have := blockStart_add_le t i
  rw [consDet_apply, ← seqDet_insertSeq _ (by omega)]
  exact seqDet_congr fun k hk => blockCol_add_single c t i (by omega)

/-- Two more columns, in different blocks. -/
lemma blockDet_add_single_add_single (c : Fin 4 → ℕ → Fin n → R) {t : Fin 4 → ℕ}
    (ht : ∑ l, t l + 2 = n) {i j : Fin 4} (hij : i < j) :
    blockDet c (t + Pi.single i 1 + Pi.single j 1) =
      (-1) ^ (blockStart t i + t i + (blockStart t j + t j)) *
        seqDet (insertSeq 0 (c i (t i)) (insertSeq 0 (c j (t j)) (blockCol c t))) := by
  have hi := blockStart_add_le t i
  have hcol : (t + Pi.single i 1 : Fin 4 → ℕ) j = t j := by simp [hij.ne']
  have hstart : blockStart (t + Pi.single i 1) j + (t + Pi.single i 1 : Fin 4 → ℕ) j =
      blockStart t j + t j + 1 := by
    have : ∀ l, (if l < j then (t + Pi.single i 1 : Fin 4 → ℕ) l else 0) =
        (if l < j then t l else 0) + (if l = i then 1 else 0) := by
      intro l
      by_cases h : l = i
      · subst h; simp [hij]
      · simp [h]
    rw [hcol]
    simp only [blockStart, this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
    ring
  have hsum : ∑ l, (t + Pi.single i 1 : Fin 4 → ℕ) l + 1 = n := by
    simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
      if_true]
    omega
  rw [blockDet_add_single (by omega) c hsum, hstart, hcol, consDet_apply]
  have : seqDet (insertSeq 0 (c j (t j)) (blockCol c (t + Pi.single i 1))) =
      seqDet (insertSeq 0 (c j (t j))
        (insertSeq (blockStart t i + t i) (c i (t i)) (blockCol c t))) := by
    refine seqDet_congr fun k hk => ?_
    simp only [insertSeq, Nat.not_lt_zero, if_false]
    split_ifs with h0
    · rfl
    all_goals
      have := blockCol_add_single c t i (k := k - 1) (by omega)
      simp_all [insertSeq]
  rw [this, insertSeq_comm, seqDet_insertSeq _ (by omega), insertSeq_comm 0, zero_add,
    seqDet_insertSeq 1 (by omega)]
  ring

end Ptolemy
