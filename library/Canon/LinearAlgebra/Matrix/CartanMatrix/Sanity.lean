import Canon.KacMoody.CartanMatrix
import Canon.LinearAlgebra.Matrix.CartanMatrix
import Canon.LinearAlgebra.RootSystem.GeneralizedCartan
import Mathlib.LinearAlgebra.Matrix.Cartan
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Tests for Cartan matrices

Examples of finite type (`A_n`, `B₂`, `G₂`), of affine type and on an infinite index type;
matrices that fail each of the three conditions; and the first properties: stability under
transposition, under passage to a principal submatrix and under block sums, and the sign of the
products `a i j * a j i`.
-/

namespace Matrix

namespace IsCartanMatrix

variable {I J : Type*}

/-! ### Examples -/

/-- Example: the matrix of type `A₂`, with rows `(2, -1)` and `(-1, 2)`. -/
theorem a_two : (!![2, -1; -1, 2] : Matrix (Fin 2) (Fin 2) ℤ).IsCartanMatrix :=
  ⟨fun i => by fin_cases i <;> decide, fun i j => by fin_cases i <;> fin_cases j <;> decide,
    fun i j => by fin_cases i <;> fin_cases j <;> decide⟩

/-- Example: Mathlib's matrix `CartanMatrix.A n` of type `A_n`, for every `n`. -/
theorem a_type (n : ℕ) : (CartanMatrix.A n).IsCartanMatrix :=
  ⟨fun i => congrFun (CartanMatrix.A_diag n) i, CartanMatrix.A_apply_le_zero_of_ne n,
    fun i j => by rw [(CartanMatrix.A_isSymm n).apply i j]⟩

/-- Example of a matrix that is not symmetric: type `B₂`, with rows `(2, -2)` and `(-1, 2)`. -/
theorem b_two : (!![2, -2; -1, 2] : Matrix (Fin 2) (Fin 2) ℤ).IsCartanMatrix :=
  ⟨fun i => by fin_cases i <;> decide, fun i j => by fin_cases i <;> fin_cases j <;> decide,
    fun i j => by fin_cases i <;> fin_cases j <;> decide⟩

/-- Example: type `G₂`, with rows `(2, -3)` and `(-1, 2)`. -/
theorem g_two : CartanMatrix.G₂.IsCartanMatrix :=
  ⟨CartanMatrix.G₂_diag, CartanMatrix.G₂_off_diag_nonpos,
    fun i j => by fin_cases i <;> fin_cases j <;> decide⟩

/-- Example of affine type: the singular matrix with rows `(2, -2)` and `(-2, 2)`; a Cartan
matrix need not be positive definite. -/
theorem affine_a_one : (!![2, -2; -2, 2] : Matrix (Fin 2) (Fin 2) ℤ).IsCartanMatrix ∧
    (!![2, -2; -2, 2] : Matrix (Fin 2) (Fin 2) ℤ).det = 0 :=
  ⟨⟨fun i => by fin_cases i <;> decide, fun i j => by fin_cases i <;> fin_cases j <;> decide,
    fun i j => by fin_cases i <;> fin_cases j <;> decide⟩, by decide⟩

/-- Example on an infinite index type: the matrix of type `A_∞` on `ℤ`, with `2` on the diagonal
and `-1` between neighbours. -/
theorem a_infinity :
    (Matrix.of fun i j : ℤ => if i = j then (2 : ℤ) else if i = j + 1 ∨ j = i + 1 then -1 else 0
      ).IsCartanMatrix := by
  refine ⟨fun i => by simp, fun i j h => ?_, fun i j => ?_⟩
  · simp only [Matrix.of_apply, if_neg h]
    split_ifs <;> norm_num
  · simp only [Matrix.of_apply]
    by_cases h : i = j
    · subst h; simp
    · have h' : ¬ j = i := fun e => h e.symm
      have hor : (i = j + 1 ∨ j = i + 1) ↔ (j = i + 1 ∨ i = j + 1) := Or.comm
      simp only [if_neg h, if_neg h', hor]

/-- Degenerate case: over an empty index type the unique matrix is a Cartan matrix. -/
theorem of_isEmpty [IsEmpty I] (C : Matrix I I ℤ) : C.IsCartanMatrix :=
  ⟨fun i => isEmptyElim i, fun i => isEmptyElim i, fun i => isEmptyElim i⟩

/-! ### Matrices that are not Cartan matrices -/

/-- Non-example (diagonal): the identity matrix has diagonal entries `1`, not `2`. -/
theorem not_one : ¬ (1 : Matrix (Fin 2) (Fin 2) ℤ).IsCartanMatrix := fun h => by
  have := h.diag 0
  revert this
  decide

/-- Non-example (diagonal): the zero matrix. -/
theorem not_zero : ¬ (0 : Matrix (Fin 1) (Fin 1) ℤ).IsCartanMatrix := fun h => by
  have := h.diag 0
  revert this
  decide

/-- Non-example (sign): a positive entry off the diagonal. -/
theorem not_of_pos : ¬ (!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℤ).IsCartanMatrix := fun h => by
  have := h.nonpos 0 1 (by decide)
  revert this
  decide

/-- Non-example (zero pattern): the triangular matrix with rows `(2, -1)` and `(0, 2)`. -/
theorem not_triangular : ¬ (!![2, -1; 0, 2] : Matrix (Fin 2) (Fin 2) ℤ).IsCartanMatrix :=
  fun h => by
    have := (h.eq_zero_iff 1 0).mp (by decide)
    revert this
    decide

/-! ### Properties -/

/-- The three conditions, spelled out. -/
theorem iff_forall (C : Matrix I I ℤ) :
    C.IsCartanMatrix ↔
      (∀ i, C i i = 2) ∧ (∀ i j, i ≠ j → C i j ≤ 0) ∧ ∀ i j, C i j = 0 ↔ C j i = 0 :=
  ⟨fun h => ⟨h.diag, h.nonpos, h.eq_zero_iff⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

/-- The transpose of a Cartan matrix is a Cartan matrix. -/
theorem transpose {C : Matrix I I ℤ} (h : C.IsCartanMatrix) : C.transpose.IsCartanMatrix :=
  ⟨fun i => h.diag i, fun i j hij => h.nonpos j i (Ne.symm hij), fun i j => h.eq_zero_iff j i⟩

/-- A principal submatrix of a Cartan matrix, along any injective map of index types, is a
Cartan matrix. -/
theorem submatrix {C : Matrix I I ℤ} (h : C.IsCartanMatrix) {f : J → I}
    (hf : Function.Injective f) : (C.submatrix f f).IsCartanMatrix :=
  ⟨fun j => h.diag (f j), fun i j hij => h.nonpos (f i) (f j) (hf.ne hij),
    fun i j => h.eq_zero_iff (f i) (f j)⟩

/-- The block sum of two Cartan matrices is a Cartan matrix. -/
theorem fromBlocks {C : Matrix I I ℤ} {D : Matrix J J ℤ} (hC : C.IsCartanMatrix)
    (hD : D.IsCartanMatrix) : (Matrix.fromBlocks C 0 0 D).IsCartanMatrix := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (i | j) <;> simp [hC.diag, hD.diag]
  · rintro (i | i) (j | j) hij
    · simpa using hC.nonpos i j (fun e => hij (congrArg Sum.inl e))
    · simp
    · simp
    · simpa using hD.nonpos i j (fun e => hij (congrArg Sum.inr e))
  · rintro (i | i) (j | j)
    · simpa using hC.eq_zero_iff i j
    · simp
    · simp
    · simpa using hD.eq_zero_iff i j

/-- Two entries in mirror positions off the diagonal have a nonnegative product, which vanishes
only when both entries do. -/
theorem mul_nonneg_and {C : Matrix I I ℤ} (h : C.IsCartanMatrix) {i j : I} (hij : i ≠ j) :
    0 ≤ C i j * C j i ∧ (C i j * C j i = 0 ↔ C i j = 0 ∧ C j i = 0) := by
  refine ⟨mul_nonneg_of_nonpos_of_nonpos (h.nonpos i j hij) (h.nonpos j i hij.symm), ?_⟩
  constructor
  · intro h0
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact ⟨h1, (h.eq_zero_iff i j).mp h1⟩
    · exact ⟨(h.eq_zero_iff j i).mp h1, h1⟩
  · rintro ⟨h1, _⟩
    rw [h1, zero_mul]

/-- A Cartan matrix has no zero row: the index type is empty or the matrix is nonzero. -/
theorem ne_zero [Nonempty I] {C : Matrix I I ℤ} (h : C.IsCartanMatrix) : C ≠ 0 := fun h0 => by
  obtain ⟨i⟩ := ‹Nonempty I›
  have := h.diag i
  rw [h0] at this
  norm_num at this

/-- Agreement with the generalized Cartan matrices of `Matrix.IsGeneralizedCartan`. -/
theorem iff_isGeneralizedCartan (C : Matrix I I ℤ) :
    C.IsCartanMatrix ↔ C.IsGeneralizedCartan :=
  ⟨fun h => ⟨h.diag, h.nonpos, h.eq_zero_iff⟩, fun h => ⟨h.diag, h.nonpos, h.eq_zero_iff⟩⟩

/-- Agreement with the Cartan matrices of Kac–Moody theory, `KacMoody.IsCartanMatrix`: the two
predicates hold for the same integer matrices. -/
theorem iff_kacMoody_isCartanMatrix (C : Matrix I I ℤ) :
    C.IsCartanMatrix ↔ KacMoody.IsCartanMatrix C :=
  ⟨fun h => ⟨h.diag, h.nonpos, h.eq_zero_iff⟩, fun h => ⟨h.diag, h.nonpos, h.zero_iff⟩⟩

end IsCartanMatrix

end Matrix
