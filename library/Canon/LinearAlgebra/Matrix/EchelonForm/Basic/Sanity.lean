import Canon.LinearAlgebra.Matrix.EchelonForm.Basic
import Batteries.Data.Fin.Lemmas
import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.Matrix.Notation

namespace Matrix

namespace ElementaryRowOp

variable {m n R : Type*} [DecidableEq m] [Ring R]

/-- Swapping two rows twice returns the original matrix.
Catalogue: nt-def-elementary-row-operation. -/
theorem apply_swap_apply_swap (i j : m) (hij : i ≠ j) (B : Matrix m n R) :
    (swap i j hij : ElementaryRowOp m R).apply ((swap i j hij : ElementaryRowOp m R).apply B) =
      B := by
  ext k l
  simp [apply, Equiv.swap_apply_self]

/-- Every elementary row operation is injective on matrices (it can be undone): Type II needs a
unit scalar and Type III needs two different rows.
Catalogue: nt-def-elementary-row-operation. -/
theorem apply_injective (e : ElementaryRowOp m R) :
    Function.Injective (e.apply : Matrix m n R → Matrix m n R) := by
  intro B B' h
  cases e with
  | swap i j hij =>
    have := congrArg (apply (swap i j hij)) h
    simpa only [apply_swap_apply_swap] using this
  | scale i c =>
    ext k l
    have hk := congrFun (congrFun h k) l
    by_cases hki : k = i
    · subst hki
      simp only [apply, updateRow_self, Pi.smul_apply, smul_eq_mul] at hk
      exact (Units.mul_right_inj c).mp hk
    · simpa [apply, updateRow_ne hki] using hk
  | addMul i j c hij =>
    have hj : B j = B' j := by
      have := congrFun h j
      simpa [apply, updateRow_ne hij.symm] using this
    ext k l
    have hk := congrFun (congrFun h k) l
    by_cases hki : k = i
    · subst hki
      simp only [apply, updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk
      rw [hj] at hk
      exact add_right_cancel hk
    · simpa [apply, updateRow_ne hki] using hk

/-- On `!![1, 2; 3, 4]` over `ℚ`: adding `2 ·` row 1 to row 0 gives `!![7, 10; 3, 4]`, scaling
row 1 by `3` gives `!![1, 2; 9, 12]`, and swapping the rows gives `!![3, 4; 1, 2]`.
Catalogue: nt-def-elementary-row-operation. -/
theorem apply_example :
    (addMul 0 1 2 (by decide) : ElementaryRowOp (Fin 2) ℚ).apply !![1, 2; 3, 4] =
        !![7, 10; 3, 4] ∧
      (scale 1 (Units.mk0 3 three_ne_zero) : ElementaryRowOp (Fin 2) ℚ).apply !![1, 2; 3, 4] =
        !![1, 2; 9, 12] ∧
      (swap 0 1 (by decide) : ElementaryRowOp (Fin 2) ℚ).apply !![1, 2; 3, 4] =
        !![3, 4; 1, 2] := by
  decide +kernel

end ElementaryRowOp

/-- The zero matrix (over any type with zero) has the empty pivot sequence.
Catalogue: nt-def-pivot-sequence. -/
theorem pivotSequence_zero {R : Type*} [Zero R] [DecidableEq R] (m n : ℕ) :
    pivotSequence (0 : Matrix (Fin m) (Fin n) R) = [] := by
  have h : ∀ i : Fin m,
      (Fin.find? fun j => decide ((0 : Matrix (Fin m) (Fin n) R) i j ≠ 0)) = none :=
    fun i => Fin.find?_eq_none_iff.mpr fun j => by simp
  simp only [pivotSequence, h]
  simp

/-- The pivot sequence of the `n × n` identity matrix over a nontrivial ring is
`(0, 1, …, n - 1)`, Shoup's `(1, …, n)` shifted to `0`-based columns.
Catalogue: nt-def-pivot-sequence. -/
theorem pivotSequence_one {R : Type*} [Ring R] [Nontrivial R] [DecidableEq R] (n : ℕ) :
    pivotSequence (1 : Matrix (Fin n) (Fin n) R) = List.finRange n := by
  have h : ∀ i : Fin n,
      (Fin.find? fun j => decide ((1 : Matrix (Fin n) (Fin n) R) i j ≠ 0)) = some i := by
    intro i
    rw [Fin.find?_eq_some_iff]
    exact ⟨by simp, fun j hj => by simp [hj.ne']⟩
  simp only [pivotSequence, h]
  exact List.filterMap_some

/-- The pivot sequence of `!![0, 1, 2, 0; 0, 0, 0, 1; 0, 0, 0, 0]` over `ℚ` is `(1, 3)`: the first
non-zero column of each non-zero row, not the last one, and no entry for the zero row.
Catalogue: nt-def-pivot-sequence. -/
theorem pivotSequence_example :
    pivotSequence !![(0 : ℚ), 1, 2, 0; 0, 0, 0, 1; 0, 0, 0, 0] = [1, 3] := by
  decide +kernel

/-- The zero matrix over any type with zero is in row echelon form, and its pivot
sequence is empty (`r = 0`). Non-instance: over `ℤ`, `!![0, 1; 1, 0]` is not in row echelon form.
Catalogue: nt-def-row-echelon-form. -/
theorem isRowEchelon_zero {R : Type*} [Zero R] [DecidableEq R] (m n : ℕ) :
    (0 : Matrix (Fin m) (Fin n) R).IsRowEchelon ∧
      pivotSequence (0 : Matrix (Fin m) (Fin n) R) = [] ∧
      ¬ (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ).IsRowEchelon :=
  ⟨fun _ _ _ _ _ => rfl, pivotSequence_zero m n,
    fun h => absurd (h (i₁ := 0) (i₂ := 1) (by decide) (j₂ := 0) (fun j hj => by simp at hj))
      (by decide)⟩

/-- Non-instance: over `ℤ`, `!![0, 0; 0, 1]` is not in row echelon form, since its zero row lies
above a non-zero row (Shoup: all entries in rows `r + 1, …, m` are zero).
Catalogue: nt-def-row-echelon-form. -/
theorem not_isRowEchelon_zero_row_above :
    ¬ (!![(0 : ℤ), 0; 0, 1]).IsRowEchelon :=
  fun h => absurd (h (i₁ := 0) (i₂ := 1) (by decide) (j₂ := 1)
    (fun j hj => by fin_cases j <;> simp_all)) (by simp)

/-- Over `ℤ`, `!![2, 1; 0, 3]` is in row echelon form: over a ring the pivots `2` and `3` need
not be units.
Catalogue: nt-def-row-echelon-form. -/
theorem isRowEchelon_nonunit_pivots :
    (!![(2 : ℤ), 1; 0, 3]).IsRowEchelon := by
  intro i₁ i₂ h j₂
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₂ <;> revert h <;> decide +kernel

/-- Over a field, the zero matrix and the identity matrix are in reduced row echelon form.
Catalogue: nt-def-reduced-row-echelon-form. -/
theorem isReducedRowEchelon_zero_one {F : Type*} [Field F] (m n : ℕ) :
    (0 : Matrix (Fin m) (Fin n) F).IsReducedRowEchelon ∧
      (1 : Matrix (Fin n) (Fin n) F).IsReducedRowEchelon := by
  have hlead : ∀ {i c : Fin n}, (1 : Matrix (Fin n) (Fin n) F).IsLeadingEntry i c → i = c :=
    fun {i c} h => by_contra fun hne => h.2 (one_apply_ne hne)
  refine ⟨⟨fun _ _ _ _ _ => rfl, fun _ _ h => (h.2 rfl).elim, fun _ _ _ _ _ => rfl⟩,
    ⟨?_, ?_, ?_⟩⟩
  · intro i₁ i₂ h12 j₂ hz
    by_cases hj : i₂ = j₂
    · subst hj
      have := hz i₁ h12
      simp at this
    · exact one_apply_ne hj
  · intro i c h
    obtain rfl := hlead h
    exact one_apply_eq i
  · intro i₁ i₂ c h12 h
    obtain rfl := hlead h
    exact one_apply_ne h12.ne

/-- Non-instance: over `ℚ`, `!![1, 1; 0, 1]` is in row echelon form but not in reduced row
echelon form, since the entry above the pivot of row 1 is non-zero (Shoup's condition (2)).
Catalogue: nt-def-reduced-row-echelon-form. -/
theorem isRowEchelon_not_isReducedRowEchelon_above_pivot :
    (!![(1 : ℚ), 1; 0, 1]).IsRowEchelon ∧ ¬ (!![(1 : ℚ), 1; 0, 1]).IsReducedRowEchelon := by
  refine ⟨?_, fun h => ?_⟩
  · intro i₁ i₂ h j₂
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₂ <;> revert h <;> decide +kernel
  · have hlead : (!![(1 : ℚ), 1; 0, 1]).IsLeadingEntry 1 1 :=
      ⟨fun j hj => by fin_cases j <;> simp_all, by simp⟩
    exact absurd (h.eq_zero (i₁ := 0) (i₂ := 1) (by decide) hlead) (by simp)

/-- Non-instance: over `ℚ`, `!![2]` is in row echelon form but not in reduced row echelon form,
since its pivot is `2 ≠ 1` (Shoup's condition (3)).
Catalogue: nt-def-reduced-row-echelon-form. -/
theorem isRowEchelon_not_isReducedRowEchelon_pivot_ne_one :
    (!![(2 : ℚ)]).IsRowEchelon ∧ ¬ (!![(2 : ℚ)]).IsReducedRowEchelon := by
  refine ⟨fun i₁ i₂ h => absurd h (by fin_cases i₁; fin_cases i₂; decide), fun h => ?_⟩
  have hlead : (!![(2 : ℚ)]).IsLeadingEntry 0 0 :=
    ⟨fun j hj => absurd hj (Fin.not_lt_zero j), by simp⟩
  exact absurd (h.eq_one hlead) (by norm_num)

/-- A `3 × 3` test matrix over `ℚ`: column 0 needs a row swap, column 1 has no pivot, and
column 2 needs clearing above its pivot. -/
abbrev testMatrix : Matrix (Fin 3) (Fin 3) ℚ := !![0, 0, 2; 1, 2, 1; 2, 4, 0]

/-- Gaussian elimination on `!![0, 0, 2; 1, 2, 1; 2, 4, 0]` over `ℚ` outputs its reduced row echelon
form `!![1, 2, 0; 0, 0, 1; 0, 0, 0]`.
Catalogue: nt-con-gaussian-elimination. -/
theorem gaussianElimination_example :
    gaussianElimination testMatrix = !![1, 2, 0; 0, 0, 1; 0, 0, 0] := by
  decide +kernel

/-- Agreement with Mathlib: the output of Gaussian elimination on the test matrix satisfies
`Matrix.IsReducedRowEchelon`, with pivot sequence `(0, 2)`.
Catalogue: nt-con-gaussian-elimination. -/
theorem isReducedRowEchelon_gaussianElimination_example :
    (gaussianElimination testMatrix).IsReducedRowEchelon ∧
      pivotSequence (gaussianElimination testMatrix) = [0, 2] := by
  rw [gaussianElimination_example]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i₁ i₂ h j₂
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₂ <;> revert h <;> decide +kernel
  · intro i
    fin_cases i <;> decide +kernel
  · intro i₁ i₂
    fin_cases i₁ <;> fin_cases i₂ <;> decide +kernel
  · decide +kernel

/-- Degenerate case: Gaussian elimination on an `m × n` zero matrix performs no row operation
and outputs the zero matrix.
Catalogue: nt-con-gaussian-elimination. -/
theorem gaussianElimination_zero {F : Type*} [Field F] [DecidableEq F] (m n : ℕ) :
    gaussianElimination (0 : Matrix (Fin m) (Fin n) F) = 0 ∧
      gaussianEliminationOps (0 : Matrix (Fin m) (Fin n) F) = [] := by
  have hpiv : ∀ j : Fin n, findPivotRow? (0 : Matrix (Fin m) (Fin n) F) 0 j = none := by
    intro j
    simp [findPivotRow?]
  have hstep : ∀ j : Fin n,
      gaussianEliminationStep ((0 : Matrix (Fin m) (Fin n) F), 0, []) j = (0, 0, []) := by
    intro j
    simp [gaussianEliminationStep, hpiv]
  have hfold : ∀ l : List (Fin n),
      l.foldl gaussianEliminationStep ((0 : Matrix (Fin m) (Fin n) F), 0, []) = (0, 0, []) := by
    intro l
    induction l with
    | nil => rfl
    | cons j l ih => simp only [List.foldl_cons, hstep, ih]
  exact ⟨by simp [gaussianElimination, hfold], by simp [gaussianEliminationOps, hfold]⟩

/-- On the test matrix `A`, extended Gaussian elimination returns `(B, X)` with `X A = B`, and
`X = !![-1/2, 1, 0; 1/2, 0, 0; 1, -2, 1]`.
Catalogue: nt-con-extended-gaussian-elimination. -/
theorem extendedGaussianElimination_example :
    (extendedGaussianElimination testMatrix).2 * testMatrix =
        (extendedGaussianElimination testMatrix).1 ∧
      (extendedGaussianElimination testMatrix).2 = !![-1/2, 1, 0; 1/2, 0, 0; 1, -2, 1] := by
  decide +kernel

/-- Degenerate case: extended Gaussian elimination on an `m × n` zero matrix returns the zero
matrix together with the `m × m` identity.
Catalogue: nt-con-extended-gaussian-elimination. -/
theorem extendedGaussianElimination_zero {F : Type*} [Field F] [DecidableEq F] (m n : ℕ) :
    extendedGaussianElimination (0 : Matrix (Fin m) (Fin n) F) = (0, 1) := by
  obtain ⟨h₁, h₂⟩ := gaussianElimination_zero (F := F) m n
  simp [extendedGaussianElimination, h₁, h₂, ElementaryRowOp.applyList]

end Matrix
