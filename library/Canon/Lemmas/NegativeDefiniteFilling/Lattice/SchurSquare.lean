/-
Squares of covectors for a definite rational form and their additivity over a block decomposition.
-/
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Rat.Star
import Mathlib.Tactic.LinearCombination

/-!
# The rational square of a covector

For the intersection matrix `M` of a four-manifold with rational homology spheres at the ends, a
class with values `c` on the basis has square `c ⬝ᵥ M⁻¹ *ᵥ c`.  When the manifold is cut along a
rational homology sphere so that `A` is the matrix of the first piece, the second piece has the
Schur complement `D - Bᵀ A⁻¹ B` as matrix and the two squares add up.  In a negative definite
manifold both pieces are negative definite, so a negative definite surgery is made of negative
definite surgeries on single components.

## Main results

* `Matrix.dotProduct_inv_mulVec_fromBlocks`: the additivity of the squares.
* `Matrix.negDef_fromBlocks`: the pieces of a negative definite matrix are negative definite.
* `Matrix.dotProduct_inv_mulVec_add_card_fromBlocks`: `c² + b₂` is additive.
* `Matrix.dotProduct_inv_mulVec_nonpos`: the square is not positive.
* `Matrix.eq_zero_of_dotProduct_inv_mulVec_eq_zero`: and zero for the zero class alone.
* `Matrix.dotProduct_inv_mulVec_unique`: the square of a class by any representative.
-/

namespace Matrix

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

section Field

variable {K : Type*} [Field K]

/-- A vector that a symmetric invertible matrix sends to the covector gives the square of it. -/
theorem dotProduct_inv_mulVec_eq {M : Matrix n n K} (hM : IsUnit M.det) {c v : n → K}
    (hv : M *ᵥ v = c) : c ⬝ᵥ M⁻¹ *ᵥ c = c ⬝ᵥ v := by
  rw [← hv, mulVec_mulVec, nonsing_inv_mul M hM, one_mulVec]

/-- A multiple of a covector that is represented by `w` has the square `w ⬝ᵥ M *ᵥ w / k ^ 2`. -/
theorem dotProduct_inv_mulVec_unique {M : Matrix n n K} (hM : IsUnit M.det) {c w : n → K} {k : K}
    (hk : k ≠ 0) (hw : M *ᵥ w = k • c) : w ⬝ᵥ M *ᵥ w / k ^ 2 = c ⬝ᵥ M⁻¹ *ᵥ c := by
  have hv : M *ᵥ (k⁻¹ • w) = c := by
    rw [mulVec_smul, hw, smul_smul, inv_mul_cancel₀ hk, one_smul]
  rw [dotProduct_inv_mulVec_eq hM hv, hw, dotProduct_smul, dotProduct_smul, dotProduct_comm c w,
    smul_eq_mul, smul_eq_mul]
  field_simp

/-- The squares add up when a symmetric matrix is cut into a leading block and its Schur
complement: the second piece sees the covector `y - Bᵀ A⁻¹ x`. -/
theorem dotProduct_inv_mulVec_fromBlocks {A : Matrix m m K} (B : Matrix m n K) (D : Matrix n n K)
    (hA : IsUnit A.det) (hAs : A.IsSymm) (hS : IsUnit (D - Bᵀ * A⁻¹ * B).det)
    (x : m → K) (y : n → K) :
    Sum.elim x y ⬝ᵥ (fromBlocks A B Bᵀ D)⁻¹ *ᵥ Sum.elim x y =
      x ⬝ᵥ A⁻¹ *ᵥ x + (y - Bᵀ *ᵥ A⁻¹ *ᵥ x) ⬝ᵥ
        (D - Bᵀ * A⁻¹ * B)⁻¹ *ᵥ (y - Bᵀ *ᵥ A⁻¹ *ᵥ x) := by
  have hdet : IsUnit (fromBlocks A B Bᵀ D).det := by
    let _ := A.invertibleOfIsUnitDet hA
    rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv]
    exact hA.mul hS
  set S := D - Bᵀ * A⁻¹ * B with hSdef
  set w := y - Bᵀ *ᵥ A⁻¹ *ᵥ x with hw
  set u := S⁻¹ *ᵥ w with hu
  have h2 : S *ᵥ u = w := by rw [hu, mulVec_mulVec, mul_nonsing_inv S hS, one_mulVec]
  have hv : fromBlocks A B Bᵀ D *ᵥ Sum.elim (A⁻¹ *ᵥ x - A⁻¹ *ᵥ B *ᵥ u) u = Sum.elim x y := by
    rw [fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
    congr 1
    · rw [mulVec_sub, mulVec_mulVec, mul_nonsing_inv A hA, one_mulVec,
        mulVec_mulVec _ A A⁻¹, mul_nonsing_inv A hA, one_mulVec, sub_add_cancel]
    · rw [mulVec_sub]
      have h3 : D *ᵥ u - Bᵀ *ᵥ A⁻¹ *ᵥ B *ᵥ u = w := by
        rw [← h2, hSdef, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
      rw [hw] at h3
      linear_combination (norm := abel) h3
  rw [dotProduct_inv_mulVec_eq hdet hv, sumElim_dotProduct_sumElim, dotProduct_sub,
    sub_add_eq_add_sub, sub_dotProduct, add_sub_assoc]
  congr 1
  rw [dotProduct_mulVec x A⁻¹, ← mulVec_transpose, transpose_nonsing_inv, hAs.eq,
    dotProduct_mulVec (A⁻¹ *ᵥ x) B, ← mulVec_transpose]

end Field

/-- A negative definite rational matrix has a nonzero determinant. -/
theorem isUnit_det_of_negDef {M : Matrix n n ℚ} (hM : (-M).PosDef) : IsUnit M.det :=
  (isUnit_iff_isUnit_det M).1 (IsUnit.neg_iff M |>.1 hM.isUnit)

omit [DecidableEq n] in
/-- A negative definite matrix takes negative values on the nonzero vectors. -/
theorem dotProduct_mulVec_neg_of_negDef {M : Matrix n n ℚ} (hM : (-M).PosDef) {v : n → ℚ}
    (hv : v ≠ 0) : v ⬝ᵥ M *ᵥ v < 0 := by
  have h := hM.dotProduct_mulVec_pos hv
  rwa [star_trivial, neg_mulVec, dotProduct_neg, neg_pos] at h

/-- The square of a covector for a negative definite form is not positive. -/
theorem dotProduct_inv_mulVec_nonpos {M : Matrix n n ℚ} (hM : (-M).PosDef) (c : n → ℚ) :
    c ⬝ᵥ M⁻¹ *ᵥ c ≤ 0 := by
  have hv : M *ᵥ (M⁻¹ *ᵥ c) = c := by
    rw [mulVec_mulVec, mul_nonsing_inv M (isUnit_det_of_negDef hM), one_mulVec]
  rcases eq_or_ne (M⁻¹ *ᵥ c) 0 with h | h
  · simp [h]
  · have := dotProduct_mulVec_neg_of_negDef hM h
    rw [hv, dotProduct_comm] at this
    exact this.le

/-- The square of a covector for a negative definite form is zero for the zero covector alone. -/
theorem eq_zero_of_dotProduct_inv_mulVec_eq_zero {M : Matrix n n ℚ} (hM : (-M).PosDef) {c : n → ℚ}
    (h0 : c ⬝ᵥ M⁻¹ *ᵥ c = 0) : c = 0 := by
  have hv : M *ᵥ (M⁻¹ *ᵥ c) = c := by
    rw [mulVec_mulVec, mul_nonsing_inv M (isUnit_det_of_negDef hM), one_mulVec]
  by_contra hc
  have hne : M⁻¹ *ᵥ c ≠ 0 := fun e => hc (by rw [← hv, e, mulVec_zero])
  have := dotProduct_mulVec_neg_of_negDef hM hne
  rw [hv, dotProduct_comm, h0] at this
  exact lt_irrefl _ this

omit [DecidableEq n] in
/-- The pieces of a negative definite block matrix, the leading block and its Schur complement,
are negative definite. -/
theorem negDef_fromBlocks {A : Matrix m m ℚ} {B : Matrix m n ℚ} {D : Matrix n n ℚ}
    (h : (-fromBlocks A B Bᵀ D).PosDef) :
    (-A).PosDef ∧ (-(D - Bᵀ * A⁻¹ * B)).PosDef := by
  have hA : (-A).PosDef := by
    have e : -A = (-fromBlocks A B Bᵀ D).submatrix Sum.inl Sum.inl := by ext i j; simp
    exact e ▸ h.submatrix Sum.inl_injective
  refine ⟨hA, .of_dotProduct_mulVec_pos ?_ fun v hv => ?_⟩
  · have hAs : Aᵀ = A := by
      have := hA.isHermitian
      rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_neg, neg_inj] at this
    have hDs : Dᵀ = D := by
      have hD := (h.submatrix (e := Sum.inr) Sum.inr_injective).isHermitian
      rw [IsHermitian, conjTranspose_eq_transpose_of_trivial] at hD
      ext i j
      simpa using congrFun (congrFun hD i) j
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_neg, transpose_sub, hDs,
      transpose_mul, transpose_mul, transpose_transpose, transpose_nonsing_inv, hAs,
      Matrix.mul_assoc]
  · have hu : Sum.elim (-(A⁻¹ *ᵥ B *ᵥ v)) v ≠ 0 := fun e =>
      hv (funext fun i => congrFun e (Sum.inr i))
    have := dotProduct_mulVec_neg_of_negDef h hu
    rw [fromBlocks_mulVec] at this
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, sumElim_dotProduct_sumElim] at this
    rw [mulVec_neg, mulVec_mulVec _ A A⁻¹, mul_nonsing_inv A (isUnit_det_of_negDef hA), one_mulVec,
      neg_add_cancel, dotProduct_zero, zero_add, mulVec_neg, neg_add_eq_sub] at this
    rwa [star_trivial, neg_mulVec, dotProduct_neg, neg_pos, sub_mulVec, ← mulVec_mulVec,
      ← mulVec_mulVec]

/-- For a negative definite form cut into two pieces, `c² + b₂` is the sum over the pieces. -/
theorem dotProduct_inv_mulVec_add_card_fromBlocks {A : Matrix m m ℚ} {B : Matrix m n ℚ}
    {D : Matrix n n ℚ} (h : (-fromBlocks A B Bᵀ D).PosDef) (x : m → ℚ) (y : n → ℚ) :
    Sum.elim x y ⬝ᵥ (fromBlocks A B Bᵀ D)⁻¹ *ᵥ Sum.elim x y + Fintype.card (m ⊕ n) =
      (x ⬝ᵥ A⁻¹ *ᵥ x + Fintype.card m) +
        ((y - Bᵀ *ᵥ A⁻¹ *ᵥ x) ⬝ᵥ (D - Bᵀ * A⁻¹ * B)⁻¹ *ᵥ (y - Bᵀ *ᵥ A⁻¹ *ᵥ x) +
          Fintype.card n) := by
  obtain ⟨hA, hS⟩ := negDef_fromBlocks h
  have hAs : A.IsSymm := by
    have := hA.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_neg, neg_inj] at this
  rw [dotProduct_inv_mulVec_fromBlocks B D (isUnit_det_of_negDef hA) hAs (isUnit_det_of_negDef hS),
    Fintype.card_sum, Nat.cast_add]
  ring

end Matrix
