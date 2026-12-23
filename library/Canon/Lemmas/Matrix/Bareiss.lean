/-
Chio's condensation and the rounds of fraction-free elimination (Bareiss): the determinant as the
last pivot, and every entry of every round as a minor of the matrix.
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Fraction-free elimination

Chio's condensation replaces a square matrix `M` of size `n + 1` with corner entry `p` by the
matrix of size `n` with the entries `p * M (i + 1) (j + 1) - M (i + 1) 0 * M 0 (j + 1)`, whose
determinant is `p ^ (n - 1) * det M`.  A round of fraction-free elimination (Bareiss) divides
these entries by the pivot `d` of the round before.  Over a field, `d * det A / d ^ (size of A)`
does not change in a round, so after as many rounds as the matrix has rows the pivot is the
determinant.  The rounds commute with the passage to a sub-array that keeps the first rows and
columns; hence every entry of the array after `k` rounds is a minor of size `k + 1` of the matrix
at the start, and the pivot is its leading minor of size `k`.  For a matrix of integers the
divisions are therefore exact, and all numbers that occur are bounded by `k ! * B ^ k` when the
entries are bounded by `B`.

Arrays are functions of two natural numbers, so that no round changes a type; `Bareiss.corner`
cuts the square matrices out of them.

* `Matrix.det_chio`: Chio's condensation.
* `Bareiss.step`, `Bareiss.iterate_step_det`: a round without search for a pivot, and the
  quantity that the rounds keep.
* `Bareiss.iterate_step_comp_shift`: the rounds commute with the passage to sub-arrays.
* `Bareiss.iterate_step_fst`, `Bareiss.iterate_step_snd`: pivots and entries are minors.
* `Bareiss.det_corner_toFront`: the sign of bringing a row to the front.
* `Bareiss.exists_int_iterate_step_fst`, `Bareiss.exists_int_iterate_step_snd`: on arrays of
  integers the pivots and the entries are integers, with a bound.
-/

namespace Matrix

variable {R : Type*} [CommRing R]

/-- **Chio's condensation.**  For a square matrix `M` of size `n + 1` with corner entry
`p = M 0 0`, the matrix of size `n` with entries `p * M (i + 1) (j + 1) - M (i + 1) 0 * M 0 (j + 1)`
has determinant `p ^ (n - 1) * det M`; without division, `p` times the former is `p ^ n * det M`. -/
theorem det_chio {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    M 0 0 * (of fun i j : Fin n => M 0 0 * M i.succ j.succ - M i.succ 0 * M 0 j.succ).det =
      M 0 0 ^ n * M.det := by
  classical
  set L : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    of fun i j => if i = 0 then (if j = 0 then 1 else 0)
      else (if j = 0 then -M i 0 else if j = i then M 0 0 else 0) with hL
  have hLdet : L.det = M 0 0 ^ n := by
    have htri : L.IsLowerTriangular := by
      intro i j hij
      have hij' : i < j := hij
      have hj : j ≠ 0 := fun h => by simp [h] at hij'
      simp only [hL, of_apply]
      by_cases hi : i = 0
      · rw [if_pos hi, if_neg hj]
      · rw [if_neg hi, if_neg hj, if_neg (ne_of_gt hij')]
    rw [det_of_isLowerTriangular L htri, Fin.prod_univ_succ]
    simp [hL, Fin.succ_ne_zero]
  have hprod : ∀ i j, (L * M) i j =
      if i = 0 then M 0 j else M 0 0 * M i j - M i 0 * M 0 j := by
    intro i j
    rw [mul_apply]
    by_cases hi : i = 0
    · subst hi
      simp only [hL, of_apply, if_true]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb
        simp [hb]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · simp only [hL, of_apply, if_neg hi]
      rw [Finset.sum_eq_add_of_mem 0 i (Finset.mem_univ _) (Finset.mem_univ _) (Ne.symm hi)]
      · simp [hi]
        ring
      · intro c _ hc
        simp [hc.1, hc.2]
  have hdet : (L * M).det = M 0 0 * (of fun i j : Fin n =>
      M 0 0 * M i.succ j.succ - M i.succ 0 * M 0 j.succ).det := by
    rw [det_succ_column_zero, Fin.sum_univ_succ]
    have hrest : ∑ i : Fin n, (-1 : R) ^ (i.succ : ℕ) * (L * M) i.succ 0 *
        ((L * M).submatrix i.succ.succAbove Fin.succ).det = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hprod, if_neg (Fin.succ_ne_zero i)]
      ring
    rw [hrest, add_zero, hprod, if_pos rfl]
    have hsub : (L * M).submatrix (Fin.succAbove 0) Fin.succ =
        of fun i j : Fin n => M 0 0 * M i.succ j.succ - M i.succ 0 * M 0 j.succ := by
      ext i j
      rw [submatrix_apply, hprod, Fin.succAbove_zero, if_neg (Fin.succ_ne_zero i), of_apply]
    rw [hsub]
    simp
  rw [← hdet, det_mul, hLdet]

end Matrix

namespace Bareiss

variable {K : Type*} [Field K]

/-- The square matrix of size `m` in the corner of an array indexed by pairs of natural
numbers. -/
def corner (A : ℕ → ℕ → K) (m : ℕ) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun i j => A i j

/-- One round of fraction-free elimination without search for a pivot, on a pair made of the
previous pivot `d` and an array `A`: the new pivot is `A 0 0`, and the new array has the entries
`(A 0 0 * A (i + 1) (j + 1) - A (i + 1) 0 * A 0 (j + 1)) / d`. -/
def step (s : K × (ℕ → ℕ → K)) : K × (ℕ → ℕ → K) :=
  (s.2 0 0, fun i j => (s.2 0 0 * s.2 (i + 1) (j + 1) - s.2 (i + 1) 0 * s.2 0 (j + 1)) / s.1)

/-- A map of indices, moved one place up: `0` stays and `i + 1` goes to `φ i + 1`. -/
def shift (φ : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => φ i + 1

/-- The map of indices that brings the row `z` to the front: `0` goes to `z`, the indices
`1, …, z` go down by one and the later ones stay. -/
def toFront (z : ℕ) : ℕ → ℕ
  | 0 => z
  | i + 1 => if i < z then i else i + 1

/-- One round changes the determinant of a corner in a known way: with previous pivot `d ≠ 0` and
new pivot `p = A 0 0`, `p * det (corner of size m of the new array) * d ^ m` is
`p ^ m * det (corner of size m + 1 of A)`. -/
theorem step_det (d : K) (hd : d ≠ 0) (A : ℕ → ℕ → K) (m : ℕ) :
    A 0 0 * (corner (step (d, A)).2 m).det * d ^ m = A 0 0 ^ m * (corner A (m + 1)).det := by
  have h : A 0 0 * (Matrix.of fun i j : Fin m =>
      A 0 0 * A (i + 1) (j + 1) - A (i + 1) 0 * A 0 (j + 1)).det =
      A 0 0 ^ m * (corner A (m + 1)).det := Matrix.det_chio (corner A (m + 1))
  have hc : corner (step (d, A)).2 m = d⁻¹ • Matrix.of fun i j : Fin m =>
      A 0 0 * A (i + 1) (j + 1) - A (i + 1) 0 * A 0 (j + 1) := by
    ext i j
    simp [corner, step, div_eq_inv_mul]
  rw [hc, Matrix.det_smul, Fintype.card_fin, ← h, inv_pow]
  field_simp

/-- The rounds of fraction-free elimination keep `d * det A / d ^ (size of A)`: if the pivots of
the first `k` rounds do not vanish, then the pivot `d'` after `k` rounds does not vanish, and
with the corner of size `m + k` at the start and the corner of size `m` at the end,
`d * det A * d' ^ m = d' * det A' * d ^ (m + k)`. -/
theorem iterate_step_det (k m : ℕ) (s : K × (ℕ → ℕ → K)) (hd : s.1 ≠ 0)
    (hp : ∀ l < k, (step^[l] s).2 0 0 ≠ 0) :
    (step^[k] s).1 ≠ 0 ∧ s.1 * (corner s.2 (m + k)).det * (step^[k] s).1 ^ m =
      (step^[k] s).1 * (corner (step^[k] s).2 m).det * s.1 ^ (m + k) := by
  induction k generalizing s with
  | zero => exact ⟨hd, by simp [mul_comm, mul_left_comm]⟩
  | succ k ih =>
    have hp0 : s.2 0 0 ≠ 0 := hp 0 (Nat.succ_pos k)
    have hstep : (step s).1 ≠ 0 := hp0
    obtain ⟨h1, h2⟩ := ih (step s) hstep fun l hl => by
      have := hp (l + 1) (Nat.succ_lt_succ hl)
      rwa [Function.iterate_succ_apply] at this
    rw [Function.iterate_succ_apply]
    refine ⟨h1, ?_⟩
    have h3 := step_det s.1 hd s.2 (m + k)
    have h4 : (step s).1 = s.2 0 0 := rfl
    rw [h4] at h2
    have hpk : s.2 0 0 ^ (m + k) ≠ 0 := pow_ne_zero _ hp0
    apply mul_right_cancel₀ hpk
    have e : m + (k + 1) = m + k + 1 := rfl
    rw [e]
    linear_combination (-((step^[k] (step s)).1 ^ m * s.1)) * h3 + s.1 ^ (m + k + 1) * h2

/-- The map that brings the row `z` to the front sends `0` to `z`. -/
theorem toFront_zero (z : ℕ) : toFront z 0 = z :=
  rfl

/-- The map that brings the row `z` to the front sends `i + 1` to `i` when `i < z` and to
`i + 1` otherwise. -/
theorem toFront_succ (z i : ℕ) : toFront z (i + 1) = if i < z then i else i + 1 :=
  rfl

/-- The map that brings the row `z` to the front sends `i + 1` to `i` or to `i + 1`. -/
theorem toFront_succ_le (z i : ℕ) : toFront z (i + 1) ≤ i + 1 := by
  rw [toFront_succ]
  split_ifs <;> omega

/-- A shifted map of indices keeps `0`. -/
theorem shift_zero (φ : ℕ → ℕ) : shift φ 0 = 0 :=
  rfl

/-- A shifted map of indices sends `i + 1` to `φ i + 1`. -/
theorem shift_succ (φ : ℕ → ℕ) (i : ℕ) : shift φ (i + 1) = φ i + 1 :=
  rfl

/-- A round commutes with the passage to a sub-array that keeps the first row and the first
column. -/
theorem step_comp_shift (d : K) (A : ℕ → ℕ → K) (φ ψ : ℕ → ℕ) :
    step (d, fun i j => A (shift φ i) (shift ψ j)) =
      ((step (d, A)).1, fun i j => (step (d, A)).2 (φ i) (ψ j)) :=
  rfl

/-- `k` rounds commute with the passage to a sub-array that keeps the first `k` rows and the
first `k` columns. -/
theorem iterate_step_comp_shift (k : ℕ) (d : K) (A : ℕ → ℕ → K) (φ ψ : ℕ → ℕ) :
    step^[k] (d, fun i j => A (shift^[k] φ i) (shift^[k] ψ j)) =
      ((step^[k] (d, A)).1, fun i j => (step^[k] (d, A)).2 (φ i) (ψ j)) := by
  induction k generalizing d A with
  | zero => rfl
  | succ k ih =>
    have h1 : ∀ χ : ℕ → ℕ, shift^[k + 1] χ = shift (shift^[k] χ) := fun χ =>
      Function.iterate_succ_apply' shift k χ
    rw [h1, h1, Function.iterate_succ_apply, step_comp_shift, Function.iterate_succ_apply]
    exact ih (step (d, A)).1 (step (d, A)).2

/-- The `k`-fold shift of a map of indices keeps the indices below `k` and moves the others by
the map. -/
theorem iterate_shift_apply (k : ℕ) (φ : ℕ → ℕ) (i : ℕ) :
    shift^[k] φ i = if i < k then i else φ (i - k) + k := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    cases i with
    | zero => rw [shift_zero, if_pos k.succ_pos]
    | succ i =>
      rw [shift_succ, ih]
      by_cases h : i < k
      · simp [h]
      · simp [h]
        omega

/-- The shifts of the identity are the identity. -/
theorem iterate_shift_id (k : ℕ) : shift^[k] id = id := by
  funext i
  rw [iterate_shift_apply]
  split_ifs with h
  · rfl
  · simp only [id]
    omega

/-- The passage to a sub-array that keeps the first `k` rows and columns does not change the
pivots of the first `k` rounds. -/
theorem iterate_step_comp_shift_pivot (k l : ℕ) (hl : l < k) (d : K) (A : ℕ → ℕ → K)
    (φ ψ : ℕ → ℕ) :
    (step^[l] (d, fun i j => A (shift^[k] φ i) (shift^[k] ψ j))).2 0 0 =
      (step^[l] (d, A)).2 0 0 := by
  have hsplit : ∀ χ : ℕ → ℕ, shift^[k] χ = shift^[l] (shift^[k - l] χ) := by
    intro χ
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hl.le]
  have h0 : ∀ χ : ℕ → ℕ, shift^[k - l] χ 0 = 0 := by
    intro χ
    rw [iterate_shift_apply, if_pos (Nat.sub_pos_of_lt hl)]
  rw [hsplit φ, hsplit ψ, iterate_step_comp_shift]
  simp only [h0]

/-- After `k` rounds from the previous pivot `1`, with non-vanishing pivots, the pivot is the
leading minor of size `k` of the array. -/
theorem iterate_step_fst (k : ℕ) (A : ℕ → ℕ → K)
    (hp : ∀ l < k, (step^[l] (1, A)).2 0 0 ≠ 0) :
    (step^[k] (1, A)).1 = (corner A k).det := by
  obtain ⟨-, h⟩ := iterate_step_det k 0 (1, A) one_ne_zero hp
  have h0 : (corner (step^[k] (1, A)).2 0).det = 1 := Matrix.det_isEmpty
  rw [h0, zero_add] at h
  simpa using h.symm

/-- After `k` rounds from the previous pivot `1`, with non-vanishing pivots, the entry `(i, j)`
of the array is a minor of size `k + 1` of the array at the start: that of the first `k` rows
and columns with the row `i + k` and the column `j + k`. -/
theorem iterate_step_snd (k : ℕ) (A : ℕ → ℕ → K)
    (hp : ∀ l < k, (step^[l] (1, A)).2 0 0 ≠ 0) (i j : ℕ) :
    (step^[k] (1, A)).2 i j = (corner (fun a b =>
      A (if a < k then a else i + k) (if b < k then b else j + k)) (1 + k)).det := by
  set B : ℕ → ℕ → K := fun a b => A (shift^[k] (fun _ => i) a) (shift^[k] (fun _ => j) b)
    with hB
  have hrun := iterate_step_comp_shift k (1 : K) A (fun _ => i) (fun _ => j)
  have hpB : ∀ l < k, (step^[l] (1, B)).2 0 0 ≠ 0 := by
    intro l hl
    rw [hB, iterate_step_comp_shift_pivot k l hl]
    exact hp l hl
  obtain ⟨hD, h⟩ := iterate_step_det k 1 (1, B) one_ne_zero hpB
  rw [hrun] at h hD
  have h1 : (corner (fun _ _ : ℕ => (step^[k] (1, A)).2 i j) 1).det = (step^[k] (1, A)).2 i j := by
    rw [Matrix.det_fin_one]
    rfl
  simp only [h1, one_mul, one_pow, mul_one, pow_one] at h
  have hB2 : B = fun a b => A (if a < k then a else i + k) (if b < k then b else j + k) := by
    funext a b
    simp only [hB, iterate_shift_apply]
  rw [← hB2]
  exact (mul_left_cancel₀ hD (by rw [← h]; ring)).symm

/-- Bringing the row `z` of a corner to the front multiplies its determinant by `(-1) ^ z`. -/
theorem det_corner_toFront (A : ℕ → ℕ → K) (m z : ℕ) (hz : z ≤ m) :
    (corner (fun i j => A (toFront z i) j) (m + 1)).det = (-1) ^ z * (corner A (m + 1)).det := by
  set p : Fin (m + 1) := ⟨z, Nat.lt_succ_of_le hz⟩ with hp
  have hsub : corner (fun i j => A (toFront z i) j) (m + 1) =
      (corner A (m + 1)).submatrix (⇑p.cycleRange.symm) id := by
    ext i j
    simp only [corner, Matrix.of_apply, Matrix.submatrix_apply, id]
    congr 1
    induction i using Fin.cases with
    | zero => rw [Fin.cycleRange_symm_zero]; rfl
    | succ i =>
      rw [Fin.cycleRange_symm_succ]
      simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, hp, Fin.val_succ, toFront]
      split_ifs <;> rfl
  rw [hsub, Matrix.det_permute, Equiv.Perm.sign_symm, Fin.sign_cycleRange]
  simp [hp]

/-- After `k` rounds from the previous pivot `1` on an array of integers, with non-vanishing
pivots, the pivot is an integer, of absolute value at most `k ! * B ^ k` when the integers of
the array have absolute value at most `B`. -/
theorem exists_int_iterate_step_fst (k : ℕ) (N : ℕ → ℕ → ℤ)
    (hp : ∀ l < k, (step^[l] ((1 : ℚ), fun a b => (N a b : ℚ))).2 0 0 ≠ 0) :
    ∃ z : ℤ, (step^[k] ((1 : ℚ), fun a b => (N a b : ℚ))).1 = z ∧
      ∀ B : ℕ, (∀ i j, |N i j| ≤ B) → |z| ≤ k.factorial * B ^ k := by
  refine ⟨(Matrix.of fun a b : Fin k => N a b).det, ?_, fun B hB => ?_⟩
  · rw [iterate_step_fst k _ hp, Int.cast_det]
    rfl
  · have h := Matrix.det_le (A := Matrix.of fun a b : Fin k => N a b)
      (abv := AbsoluteValue.abs) (x := (B : ℤ)) fun a b => hB a b
    simpa [nsmul_eq_mul] using h

/-- After `k` rounds from the previous pivot `1` on an array of integers, with non-vanishing
pivots, every entry is an integer, of absolute value at most `(k + 1)! * B ^ (k + 1)` when the
integers of the array have absolute value at most `B`. -/
theorem exists_int_iterate_step_snd (k : ℕ) (N : ℕ → ℕ → ℤ)
    (hp : ∀ l < k, (step^[l] ((1 : ℚ), fun a b => (N a b : ℚ))).2 0 0 ≠ 0) (i j : ℕ) :
    ∃ z : ℤ, (step^[k] ((1 : ℚ), fun a b => (N a b : ℚ))).2 i j = z ∧
      ∀ B : ℕ, (∀ i j, |N i j| ≤ B) → |z| ≤ (k + 1).factorial * B ^ (k + 1) := by
  refine ⟨(Matrix.of fun a b : Fin (1 + k) =>
    N (if (a : ℕ) < k then a else i + k) (if (b : ℕ) < k then b else j + k)).det, ?_,
    fun B hB => ?_⟩
  · rw [iterate_step_snd k _ hp, Int.cast_det]
    rfl
  · have h := Matrix.det_le (A := Matrix.of fun a b : Fin (1 + k) =>
      N (if (a : ℕ) < k then a else i + k) (if (b : ℕ) < k then b else j + k))
      (abv := AbsoluteValue.abs) (x := (B : ℤ)) fun a b => hB _ _
    have hc : Fintype.card (Fin (1 + k)) = k + 1 := by rw [Fintype.card_fin, add_comm]
    rw [hc] at h
    simpa [nsmul_eq_mul] using h

end Bareiss
