import Canon.LinearAlgebra.Matrix.EchelonForm.Rank
import Mathlib.Algebra.Field.Rat
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

open Matrix Module

namespace Matrix

/-- A rank-one `2 × 2` matrix over `ℚ` with two non-zero rows. -/
def rankOneTest : Matrix (Fin 2) (Fin 2) ℚ := !![1, 2; 2, 4]

/-- A `2 × 2` matrix over `ℚ` whose row space and column space differ. -/
def rowColTest : Matrix (Fin 2) (Fin 2) ℚ := !![1, 2; 0, 0]

/-- The rows `(1, 2), (2, 4)` of `!![1, 2; 2, 4]` span the line through `(1, 2)`, not a plane.
Catalogue: nt-def-row-space-of-a-matrix. -/
theorem rowSpace_rankOneTest : rankOneTest.rowSpace = ℚ ∙ ![1, 2] := by
  apply le_antisymm
  · rw [rowSpace, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    fin_cases i
    · exact ⟨1, by
        ext j
        fin_cases j <;>
          simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.mk_one, Fin.isValue,
            Pi.smul_apply, cons_val_zero, cons_val_one, cons_val_fin_one, smul_eq_mul, mul_one,
            one_mul, rankOneTest, row_apply, of_apply, cons_val']⟩
    · exact ⟨2, by
        ext j
        fin_cases j <;>
          simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.mk_one, Fin.isValue,
            Pi.smul_apply, cons_val_zero, cons_val_one, cons_val_fin_one, smul_eq_mul, mul_one,
            rankOneTest, row_apply, of_apply, cons_val', two_mul, two_add_two_eq_four]⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span ⟨0, by
      ext j
      fin_cases j <;>
        simp only [rankOneTest, Fin.isValue, Fin.zero_eta, Fin.mk_one, row_apply, of_apply,
          cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, Nat.succ_eq_add_one,
          Nat.reduceAdd]⟩

/-- The columns `(1, 2), (2, 4)` of `!![1, 2; 2, 4]` span the line through `(1, 2)`, not a plane.
Catalogue: nt-def-column-space-of-a-matrix. -/
theorem colSpace_rankOneTest : rankOneTest.colSpace = ℚ ∙ ![1, 2] := by
  apply le_antisymm
  · rw [colSpace, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    fin_cases i
    · exact ⟨1, by
        ext j
        fin_cases j <;>
          simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.mk_one, Fin.isValue,
            Pi.smul_apply, cons_val_zero, cons_val_one, cons_val_fin_one, smul_eq_mul, mul_one,
            one_mul, rankOneTest, col_apply, of_apply, cons_val']⟩
    · exact ⟨2, by
        ext j
        fin_cases j <;>
          simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.mk_one, Fin.isValue,
            Pi.smul_apply, cons_val_zero, cons_val_one, cons_val_fin_one, smul_eq_mul, mul_one,
            rankOneTest, col_apply, of_apply, cons_val', two_mul, two_add_two_eq_four]⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span ⟨0, by
      ext j
      fin_cases j <;>
        simp only [rankOneTest, Fin.isValue, Fin.zero_eta, Fin.mk_one, col_apply, of_apply,
          cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, Nat.succ_eq_add_one,
          Nat.reduceAdd]⟩

/-- The row space of the `n × n` identity matrix is all of `F^{1×n}`.
Catalogue: nt-def-row-space-of-a-matrix. -/
theorem rowSpace_one {R : Type*} [CommSemiring R] {n : Type*} [Fintype n] [DecidableEq n] :
    (1 : Matrix n n R).rowSpace = ⊤ := by
  have h : Set.range (1 : Matrix n n R).row = Set.range (Pi.basisFun R n) := by
    congr 1
    ext i j
    simp only [row_apply, one_eq_pi_single, Pi.basisFun_apply]
  rw [rowSpace, h, (Pi.basisFun R n).span_eq]

/-- The row space of `!![1, 2; 0, 0]` over `ℚ` contains the row `(1, 2)` but not the column
`(1, 0)`: it is spanned by the rows, not the columns.
Catalogue: nt-def-row-space-of-a-matrix. -/
theorem rowSpace_rowColTest :
    ![1, 2] ∈ rowColTest.rowSpace ∧ ![1, 0] ∉ rowColTest.rowSpace := by
  refine ⟨Submodule.subset_span ⟨0, by
    ext j
    fin_cases j <;>
      simp only [rowColTest, Fin.isValue, Fin.zero_eta, Fin.mk_one, row_apply, of_apply,
        cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, Nat.succ_eq_add_one,
        Nat.reduceAdd]⟩, ?_⟩
  intro h
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp h
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, rowColTest, of_row, Fin.isValue,
    Finset.sum_apply, Pi.smul_apply, cons_val', cons_val_zero, cons_val_fin_one, smul_eq_mul,
    Fin.sum_univ_two, mul_one, cons_val_one, mul_zero, add_zero, mul_eq_zero,
    OfNat.ofNat_ne_zero, or_false] at h0 h1
  rw [h0] at h1
  simp only [one_ne_zero] at h1

/-- Degenerate case: a matrix with no rows has row space `0`.
Catalogue: nt-def-row-space-of-a-matrix. -/
theorem rowSpace_eq_bot_of_isEmpty {R : Type*} [Semiring R] {m n : Type*} [IsEmpty m]
    (A : Matrix m n R) : A.rowSpace = ⊥ := by
  rw [rowSpace, Set.range_eq_empty, Submodule.span_empty]

/-- The column space of the zero matrix is `{0}`.
Catalogue: nt-def-column-space-of-a-matrix. -/
theorem colSpace_zero {R : Type*} [CommSemiring R] {m n : Type*} :
    (0 : Matrix m n R).colSpace = ⊥ := by
  rw [colSpace, Submodule.span_eq_bot]
  rintro _ ⟨j, rfl⟩
  rfl

/-- The column space of `!![1, 2; 0, 0]` over `ℚ` contains the column `(1, 0)` but not the
row-direction vector `(1, 2)`.
Catalogue: nt-def-column-space-of-a-matrix. -/
theorem colSpace_rowColTest :
    ![1, 0] ∈ rowColTest.colSpace ∧ ![1, 2] ∉ rowColTest.colSpace := by
  refine ⟨Submodule.subset_span ⟨0, by
    ext j
    fin_cases j <;>
      simp only [rowColTest, Fin.isValue, Fin.zero_eta, Fin.mk_one, col_apply, of_apply,
        cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, Nat.succ_eq_add_one,
        Nat.reduceAdd]⟩, ?_⟩
  intro h
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp h
  have h1 := congrFun hc 1
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, rowColTest, Fin.isValue, Finset.sum_apply,
    Pi.smul_apply, col_apply, of_apply, cons_val', cons_val_fin_one, cons_val_one, smul_eq_mul,
    Fin.sum_univ_two, cons_val_zero, mul_zero, add_zero, OfNat.zero_ne_ofNat] at h1

/-- The `n × n` identity matrix has row rank `n`.
Catalogue: nt-def-row-rank-of-a-matrix. -/
theorem rowRank_one {F : Type*} [Field F] (n : ℕ) :
    (1 : Matrix (Fin n) (Fin n) F).rowRank = n := by
  rw [rowRank, rowSpace_one, finrank_top, Module.finrank_fin_fun]

/-- `!![1, 2; 2, 4]` has row rank `1`: neither its number of rows nor its number of non-zero rows.
Catalogue: nt-def-row-rank-of-a-matrix. -/
theorem rowRank_rankOneTest : rankOneTest.rowRank = 1 := by
  rw [rowRank, rowSpace_rankOneTest, finrank_span_singleton]
  intro h
  simpa only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, cons_val_zero, Pi.zero_apply,
    one_ne_zero] using congrFun h 0

/-- Degenerate case: the zero matrix has row rank `0`, for arbitrary index types.
Catalogue: nt-def-row-rank-of-a-matrix. -/
theorem rowRank_zero {F : Type*} [Field F] {m n : Type*} :
    (0 : Matrix m n F).rowRank = 0 := by
  have h : (0 : Matrix m n F).rowSpace = ⊥ := by
    rw [rowSpace, Submodule.span_eq_bot]
    rintro _ ⟨i, rfl⟩
    rfl
  rw [rowRank, h, finrank_bot]

/-- The `n × n` identity matrix has column rank `n`.
Catalogue: nt-def-column-rank-of-a-matrix. -/
theorem colRank_one {F : Type*} [Field F] (n : ℕ) :
    (1 : Matrix (Fin n) (Fin n) F).colRank = n := by
  rw [colRank, colSpace, ← rank_eq_finrank_span_cols, rank_one, Fintype.card_fin]

/-- Degenerate case: the zero matrix has column rank `0`, including when it has no rows.
Catalogue: nt-def-column-rank-of-a-matrix. -/
theorem colRank_zero {F : Type*} [Field F] {m n : Type*} :
    (0 : Matrix m n F).colRank = 0 := by
  rw [colRank, colSpace_zero, finrank_bot]

/-- `!![1, 2; 2, 4]` has column rank `1`.
Catalogue: nt-def-column-rank-of-a-matrix. -/
theorem colRank_rankOneTest : rankOneTest.colRank = 1 := by
  rw [colRank, colSpace_rankOneTest, finrank_span_singleton]
  intro h
  simpa only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, cons_val_zero, Pi.zero_apply,
    one_ne_zero] using congrFun h 0

/-- The column null space of the identity matrix is `{0}`.
Catalogue: nt-def-column-null-space-of-a-matrix. -/
theorem colNullSpace_one {R : Type*} [CommSemiring R] {n : Type*} [Fintype n] [DecidableEq n] :
    (1 : Matrix n n R).colNullSpace = ⊥ := by
  rw [colNullSpace, mulVecLin_one, LinearMap.ker_id]

/-- Degenerate case: the column null space of the zero matrix is the whole space.
Catalogue: nt-def-column-null-space-of-a-matrix. -/
theorem colNullSpace_zero {R : Type*} [CommSemiring R] {m n : Type*} [Fintype n] :
    (0 : Matrix m n R).colNullSpace = ⊤ := by
  rw [colNullSpace, mulVecLin_zero, LinearMap.ker_zero]

/-- The column null space of `!![1, 1; 0, 0]` over `ℚ` contains `(1, -1)` and not `(0, 1)`; the
row null space `{v : v A = 0}` does the opposite.
Catalogue: nt-def-column-null-space-of-a-matrix. -/
theorem colNullSpace_example :
    ![1, -1] ∈ (!![1, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ).colNullSpace ∧
      ![0, 1] ∉ (!![1, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ).colNullSpace := by
  simp only [colNullSpace, LinearMap.mem_ker, mulVecLin_apply]
  constructor
  · ext i
    fin_cases i <;>
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        mulVec_cons, one_smul, neg_smul, mulVec_empty, add_zero, Pi.add_apply,
        Function.comp_apply, cons_val_zero, cons_val_one, cons_val_fin_one, head_cons,
        Pi.neg_apply, tail_cons, add_neg_cancel, neg_zero, Pi.zero_apply]
  · intro h
    simpa only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, mulVec_cons, zero_smul,
      one_smul, mulVec_empty, add_zero, Pi.add_apply, Pi.zero_apply, Function.comp_apply,
      cons_val_zero, tail_cons, head_cons, zero_add, one_ne_zero] using congrFun h 0

/-- On the invertible `!![1, 2; 3, 4]` over `ℚ` with `w = (5, 6)`, the algorithm returns
the unique solution `v = (-1, 2)`.
Catalogue: nt-con-algorithm-to-decide-solvability-and-solve-a-linear-system-vi. -/
theorem solveVecMul?_invertible :
    solveVecMul? (!![1, 2; 3, 4] : Matrix (Fin 2) (Fin 2) ℚ) ![5, 6] = some ![-1, 2] := by
  decide +kernel

/-- On the singular `!![1, 2; 2, 4]`, `w = (2, 4)` lies in the row space and the algorithm returns
a solution of `v A = w`, while `w = (1, 0)` does not and the algorithm returns `none`.
Catalogue: nt-con-algorithm-to-decide-solvability-and-solve-a-linear-system-vi. -/
theorem solveVecMul?_rankOneTest :
    (solveVecMul? rankOneTest ![2, 4]).map (· ᵥ* rankOneTest) = some ![2, 4] ∧
      solveVecMul? rankOneTest ![1, 0] = none := by
  decide +kernel

/-- Degenerate case `m = 0`: with no rows, `v A = w` is solvable (by the empty vector) iff
`w = 0`.
Catalogue: nt-con-algorithm-to-decide-solvability-and-solve-a-linear-system-vi. -/
theorem solveVecMul?_no_rows :
    solveVecMul? (0 : Matrix (Fin 0) (Fin 1) ℚ) ![0] = some ![] ∧
      solveVecMul? (0 : Matrix (Fin 0) (Fin 1) ℚ) ![1] = none := by
  decide +kernel

end Matrix

namespace Submodule

/-- Shoup's form of the definition: the orthogonal complement of the row space of `A` consists of
the `u` with `uᵀ` in the column null space of `A`.
Catalogue: nt-def-orthogonal-complement. -/
theorem dotProductOrthogonal_rowSpace {R : Type*} [CommSemiring R] {m n : Type*} [Fintype n]
    (A : Matrix m n R) : A.rowSpace.dotProductOrthogonal = A.colNullSpace := by
  ext u
  simp only [dotProductOrthogonal, mem_orthogonalBilin_iff, dotProductBilin_apply_apply,
    Matrix.colNullSpace, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro h
    ext i
    rw [Matrix.mulVec, Pi.zero_apply]
    exact h _ (subset_span ⟨i, rfl⟩)
  · intro h u' hu'
    have hle : A.rowSpace ≤ LinearMap.ker ((dotProductBilin R R).flip u) := by
      rw [Matrix.rowSpace, span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      exact congrFun h i
    simpa only [LinearMap.mem_ker, LinearMap.flip_apply, dotProductBilin_apply_apply] using
      hle hu'

/-- Over `ℝ`, the orthogonal complement for the dot product is the Euclidean orthogonal
complement, transported along `EuclideanSpace ℝ n ≃ (n → ℝ)`.
Catalogue: nt-def-orthogonal-complement. -/
theorem dotProductOrthogonal_euclidean {n : Type*} [Fintype n]
    (U : Submodule ℝ (EuclideanSpace ℝ n)) :
    (U.map (WithLp.linearEquiv 2 ℝ (n → ℝ)).toLinearMap).dotProductOrthogonal =
      Uᗮ.map (WithLp.linearEquiv 2 ℝ (n → ℝ)).toLinearMap := by
  ext x
  simp only [dotProductOrthogonal, mem_orthogonalBilin_iff, dotProductBilin_apply_apply]
  rw [mem_map_equiv, mem_orthogonal]
  constructor
  · intro h u hu
    rw [EuclideanSpace.inner_eq_star_dotProduct, WithLp.coe_symm_linearEquiv, WithLp.ofLp_toLp,
      star_trivial, dotProduct_comm]
    exact h _ ⟨u, hu, rfl⟩
  · rintro h _ ⟨u, hu, rfl⟩
    have := h u hu
    rwa [EuclideanSpace.inner_eq_star_dotProduct, WithLp.coe_symm_linearEquiv, WithLp.ofLp_toLp,
      star_trivial, dotProduct_comm] at this

/-- Degenerate case: the orthogonal complement of the zero subspace is the whole space.
Catalogue: nt-def-orthogonal-complement. -/
theorem dotProductOrthogonal_bot {R : Type*} [CommSemiring R] {n : Type*} [Fintype n] :
    (⊥ : Submodule R (n → R)).dotProductOrthogonal = ⊤ := by
  ext u
  simp only [dotProductOrthogonal, mem_orthogonalBilin_iff, mem_bot, forall_eq,
    dotProductBilin_apply_apply, zero_dotProduct, mem_top]

end Submodule

namespace Matrix

/-- Over `ZMod 2`, the non-zero vector `(1, 1)` is self-orthogonal.
Catalogue: nt-def-isotropic-vector. -/
theorem isSelfOrthogonal_zmod_two : IsSelfOrthogonal (![1, 1] : Fin 2 → ZMod 2) := by
  unfold IsSelfOrthogonal
  decide

/-- Over `ℚ`, `(1, 0)` is not self-orthogonal; and, as the source decides, `0` is.
Catalogue: nt-def-isotropic-vector. -/
theorem isSelfOrthogonal_rat :
    ¬ IsSelfOrthogonal (![1, 0] : Fin 2 → ℚ) ∧ IsSelfOrthogonal (0 : Fin 2 → ℚ) := by
  simp only [IsSelfOrthogonal, Nat.succ_eq_add_one, Nat.reduceAdd, dotProduct_cons, head_cons,
    mul_one, tail_cons, mul_zero, dotProduct_of_isEmpty, add_zero, one_ne_zero,
    not_false_eq_true, dotProduct_zero, and_self]

/-- Test: a non-zero self-orthogonal `u` spans a line `U` with `U ⊓ U^⊥ ≠ 0`, so
`F^{1×n}` is not `U ⊕ U^⊥`.
Catalogue: nt-def-isotropic-vector. -/
theorem inf_dotProductOrthogonal_ne_bot {F : Type*} [Field F] {n : Type*} [Fintype n]
    {u : n → F} (hu : u ≠ 0) (hself : IsSelfOrthogonal u) :
    (F ∙ u) ⊓ (F ∙ u).dotProductOrthogonal ≠ ⊥ := by
  intro h
  have hmem : u ∈ (F ∙ u) ⊓ (F ∙ u).dotProductOrthogonal := by
    refine Submodule.mem_inf.mpr ⟨Submodule.mem_span_singleton_self u, ?_⟩
    simp only [Submodule.dotProductOrthogonal, Submodule.mem_orthogonalBilin_iff,
      dotProductBilin_apply_apply]
    intro u' hu'
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu'
    rw [smul_dotProduct, hself, smul_zero]
  rw [h, Submodule.mem_bot] at hmem
  exact hu hmem

/-- A literal reading of the definition fails: a subspace containing a nonzero self-orthogonal
vector need not meet its orthogonal complement nontrivially. Over `ZMod 2`, `U = F^2` contains
`(1, 1)`, which is self-orthogonal, but `U^⊥ = 0`, so `U ⊓ U^⊥ = ⊥`.
Catalogue: nt-def-isotropic-vector. -/
theorem top_inf_dotProductOrthogonal_zmod_two :
    IsSelfOrthogonal (![1, 1] : Fin 2 → ZMod 2) ∧
      (⊤ : Submodule (ZMod 2) (Fin 2 → ZMod 2)) ⊓ (⊤ : Submodule _ _).dotProductOrthogonal = ⊥ := by
  refine ⟨isSelfOrthogonal_zmod_two, ?_⟩
  rw [top_inf_eq, eq_bot_iff]
  intro u hu
  rw [Submodule.mem_bot]
  simp only [Submodule.dotProductOrthogonal, Submodule.mem_orthogonalBilin_iff,
    dotProductBilin_apply_apply] at hu
  refine dotProduct_eq_zero u fun w => ?_
  rw [dotProduct_comm]
  exact hu w Submodule.mem_top

/-- A family of real row vectors that is orthonormal for the dot product is pairwise
orthogonal.
Catalogue: nt-def-pairwise-orthogonal-family-of-vectors. -/
theorem isPairwiseOrthogonal_of_orthonormal {ι : Type*} [DecidableEq ι] {l : ℕ}
    (v : ι → Fin l → ℝ) (h : ∀ i j, v i ⬝ᵥ v j = if i = j then 1 else 0) :
    IsPairwiseOrthogonal v := by
  intro i j hij
  simpa only [dotProductBilin_apply_apply, hij, ↓reduceIte] using h i j

/-- The standard basis of `ℝ^{1×2}` is pairwise orthogonal, although no vector in it is
self-orthogonal.
Catalogue: nt-def-pairwise-orthogonal-family-of-vectors. -/
theorem isPairwiseOrthogonal_single :
    IsPairwiseOrthogonal (fun i : Fin 2 => (Pi.single i 1 : Fin 2 → ℝ)) := by
  rw [IsPairwiseOrthogonal, LinearMap.isOrthoᵢ_def]
  intro i j hij
  rw [dotProductBilin_apply_apply, single_dotProduct, one_mul, Pi.single_eq_of_ne hij]

/-- `(1, 1), (1, 0)` over `ℚ` is not pairwise orthogonal.
Catalogue: nt-def-pairwise-orthogonal-family-of-vectors. -/
theorem not_isPairwiseOrthogonal_example :
    ¬ IsPairwiseOrthogonal (![![1, 1], ![1, 0]] : Fin 2 → Fin 2 → ℚ) := by
  intro h
  have := LinearMap.isOrthoᵢ_def.mp h 0 1 (by decide)
  rw [dotProductBilin_apply_apply] at this
  simp only [dotProduct, Fin.isValue, cons_val', cons_val_fin_one, cons_val_zero, cons_val_one,
    Fin.sum_univ_two, mul_one, mul_zero, add_zero, one_ne_zero] at this

end Matrix

