/-
Transposed block forms of the R-matrix and their exchange.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Blocks
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The transposed blocks

Transposing every block of a block form of the R-matrix gives an invertible matrix of blocks,
whose inverse is again exchanged.

* `QuantumGroup.QuiverFrobenius.dualBlock`: the inverse of the transposed blocks.
* `QuantumGroup.QuiverFrobenius.exch_dualBlock`: it satisfies `R S₂ S₁ = S₁ S₂ R`.
* `QuantumGroup.QuiverFrobenius.glBlock_pair_exchange`: the exchange of two block forms sharing
  their second factor.
-/

noncomputable section

open Matrix
open scoped Kronecker

namespace QuantumGroup.QuiverFrobenius

variable {k : Type*} [Field k] {q : kˣ} {N : ℕ}

theorem isUnit_of_diagonal_add (M : Matrix (Fin N × Fin N) (Fin N × Fin N) k)
    (a : Fin N × Fin N → k) (ha : ∀ x, a x ≠ 0) (c : Fin N → Fin N → k) (f : Fin N → ℕ)
    (hc : ∀ i j, c i j ≠ 0 → f j < f i)
    (hM : ∀ i x j y, M (i, x) (j, y) = (if i = j ∧ x = y then a (i, x) else 0) +
      if i = x ∧ j = y then c x y else 0) : IsUnit M := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  rw [← Matrix.coe_mulVecLin, ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have row : ∀ i x, a (i, x) * v (i, x) + (if i = x then ∑ y, c x y * v (y, y) else 0) = 0 := by
    intro i x
    have := congrFun hv (i, x)
    rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type] at this
    refine Eq.trans ?_ this
    simp only [hM, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, ite_and,
      Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const_zero]
  have hdiag : ∀ n x, f x = n → v (x, x) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hx
      have h := row x x
      rw [if_pos rfl, Finset.sum_eq_zero, add_zero] at h
      · exact (mul_eq_zero.1 h).resolve_left (ha _)
      · intro y _
        by_cases hy : c x y = 0
        · rw [hy, zero_mul]
        · rw [ih _ (hx ▸ hc x y hy) y rfl, mul_zero]
  funext ⟨i, x⟩
  by_cases h : i = x
  · subst h; exact hdiag _ i rfl
  · have := row i x
    rw [if_neg h, add_zero] at this
    exact (mul_eq_zero.1 this).resolve_left (ha _)

theorem glRDiag_ne_zero (q : kˣ) (i j : Fin N) : glRDiag q i j ≠ 0 := by
  rw [glRDiag]; split_ifs
  exacts [q.ne_zero, one_ne_zero]

variable (q N)

/-- The block form with every block transposed. -/
def transposedBlock (σ : Bool) : Matrix (Fin N) (Fin N) (Matrix (Fin N) (Fin N) k) :=
  (glBlock q N σ).map Matrix.transpose

theorem isUnit_transposedBlock (σ : Bool) : IsUnit (transposedBlock q N σ) := by
  refine (MulEquiv.isUnit_map (Matrix.compRingEquiv (Fin N) (Fin N) k).toMulEquiv).1 ?_
  cases σ
  · refine isUnit_of_diagonal_add _ (fun p => glRDiag q⁻¹ p.1 p.2)
      (fun p => glRDiag_ne_zero q⁻¹ _ _) (glROff q⁻¹) (fun i => i) (fun i j h => ?_)
      (fun i x j y => ?_)
    · simp only [glROff, ne_eq, ite_eq_right_iff, Classical.not_imp] at h
      exact h.1
    · show glRMatrix q⁻¹ N (i, y) (j, x) = _
      rw [glRMatrix_apply_eq]
      grind [glRDiag, glROff]
  · refine isUnit_of_diagonal_add _ (fun p => glRDiag q p.2 p.1)
      (fun p => glRDiag_ne_zero q _ _) (fun x y => glROff q y x) (fun i => N - i)
      (fun i j h => ?_) (fun i x j y => ?_)
    · simp only [glROff, ne_eq, ite_eq_right_iff, Classical.not_imp] at h
      have : (i : ℕ) < j := h.1
      have := j.isLt
      omega
    · show glRMatrix q N (y, i) (x, j) = _
      rw [glRMatrix_apply_eq]
      grind [glRDiag, glROff]

/-- The inverse of the transposed blocks. -/
def dualBlock (σ : Bool) : Matrix (Fin N) (Fin N) (Matrix (Fin N) (Fin N) k) :=
  ↑(isUnit_transposedBlock q N σ).unit⁻¹

theorem dualBlock_mul (σ : Bool) : dualBlock q N σ * transposedBlock q N σ = 1 :=
  (isUnit_transposedBlock q N σ).val_inv_mul

theorem transposedBlock_mul (σ : Bool) : transposedBlock q N σ * dualBlock q N σ = 1 :=
  (isUnit_transposedBlock q N σ).mul_val_inv

variable {q N}

/-- Transposing blocks turns `R S₂ T₁ = T₁ S₂ R` into `R T₁ S₂ = S₂ T₁ R`. -/
theorem transposed_exchange {S T : Matrix (Fin N) (Fin N) (Matrix (Fin N) (Fin N) k)}
    (h : rMat q N * legTwo N S * legOne T N = legOne T N * legTwo N S * rMat q N) :
    rMat q N * legOne (T.map Matrix.transpose) N * legTwo N (S.map Matrix.transpose) =
      legTwo N (S.map Matrix.transpose) * legOne (T.map Matrix.transpose) N * rMat q N := by
  refine Matrix.ext fun x y => ?_
  have e := congrArg Matrix.transpose (congrFun (congrFun h x) y)
  rw [Matrix.mul_assoc] at e ⊢
  simp only [Matrix.mul_apply (M := rMat q N), Matrix.mul_apply (N := rMat q N),
    legTwo_mul_legOne_apply, legOne_mul_legTwo_apply, Matrix.transpose_sum, Matrix.map_apply,
    Matrix.transpose_mul, Algebra.algebraMap_eq_smul_one, Matrix.transpose_smul,
    smul_one_mul, mul_smul_one] at e ⊢
  exact e

theorem exch_transposed {S T U V : Matrix (Fin N) (Fin N) (Matrix (Fin N) (Fin N) k)}
    (h : rMat q N * legTwo N S * legOne T N = legOne T N * legTwo N S * rMat q N)
    (hU : U * T.map Matrix.transpose = 1) (hU' : T.map Matrix.transpose * U = 1)
    (hV : V * S.map Matrix.transpose = 1) (hV' : S.map Matrix.transpose * V = 1) :
    Exch (rMat q N) (rMat q⁻¹ N) U (T.map Matrix.transpose) V (S.map Matrix.transpose) := by
  refine ⟨?_, rMat_mul_inv q _, rMat_inv_mul q _, hU, hU', hV, hV'⟩
  refine exch_inv (transposed_exchange h) ?_ ?_ ?_ ?_ <;>
    simp only [kronecker_one_mul, one_kronecker_mul, hU, hU', hV, hV', one_kronecker_one]

/-- The dual blocks are exchanged, singly and in the mixed order. -/
theorem exch_dualBlock (σ σ' : Bool) (h : σ' = σ ∨ σ' = true) :
    Exch (rMat q N) (rMat q⁻¹ N) (dualBlock q N σ) (transposedBlock q N σ)
      (dualBlock q N σ') (transposedBlock q N σ') := by
  refine exch_transposed ?_ (dualBlock_mul q N σ) (transposedBlock_mul q N σ)
    (dualBlock_mul q N σ') (transposedBlock_mul q N σ')
  rcases h with rfl | rfl
  · cases σ'
    exacts [glBlock_exchange_false q _, glBlock_exchange_true q _]
  · cases σ
    exacts [glBlock_exchange_mixed q _, glBlock_exchange_true q _]

/-- A matrix of blocks of pairs as a matrix on three legs, the pair first. -/
def pairThreeLeg (Z : Matrix (Fin N) (Fin N) (Matrix (Fin N × Fin N) (Fin N × Fin N) k)) :
    Matrix (Fin N × Fin N × Fin N) (Fin N × Fin N × Fin N) k :=
  Matrix.of fun x y => Z x.2.2 y.2.2 (x.1, x.2.1) (y.1, y.2.1)

theorem pairThreeLeg_mul
    (A C : Matrix (Fin N) (Fin N) (Matrix (Fin N × Fin N) (Fin N × Fin N) k)) :
    pairThreeLeg (A * C) = pairThreeLeg A * pairThreeLeg C := by
  ext x y
  simp only [pairThreeLeg, Matrix.of_apply, Matrix.mul_apply, Matrix.sum_apply]
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun p => (p.2.1, p.2.2, p.1), fun p => (p.2.2, p.1, p.2.1),
    fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => rfl

omit [Field k] in
theorem pairThreeLeg_injective : Function.Injective (pairThreeLeg (k := k) (N := N)) :=
  fun _ _ h => Matrix.ext fun i j => Matrix.ext fun a b =>
    congrFun (congrFun h (a.1, a.2, i)) (b.1, b.2, j)

theorem pairThreeLeg_left (M : Matrix (Fin N × Fin N) (Fin N × Fin N) k) :
    pairThreeLeg ((toBlock M).map fun Z => Z ⊗ₖ (1 : Matrix (Fin N) (Fin N) k)) = leg13 M := by
  ext ⟨a, b, x⟩ ⟨c, e, y⟩
  by_cases h : b = e <;> simp [pairThreeLeg, toBlock, leg13, kroneckerMap_apply, h]

theorem pairThreeLeg_right (M : Matrix (Fin N × Fin N) (Fin N × Fin N) k) :
    pairThreeLeg ((toBlock M).map fun Z => (1 : Matrix (Fin N) (Fin N) k) ⊗ₖ Z) = leg23 M := by
  ext ⟨a, b, x⟩ ⟨c, e, y⟩
  by_cases h : a = c <;> simp [pairThreeLeg, toBlock, leg23, kroneckerMap_apply, h]

theorem pairThreeLeg_diagonal (M : Matrix (Fin N × Fin N) (Fin N × Fin N) k) :
    pairThreeLeg (Matrix.diagonal fun _ => M) = leg12 M := by
  ext ⟨a, b, x⟩ ⟨c, e, y⟩
  by_cases h : x = y <;> simp [pairThreeLeg, leg12, h]

theorem threeLeg_scalar (M : Matrix (Fin N × Fin N) (Fin N × Fin N) k) :
    threeLeg (M.map (algebraMap k (Matrix (Fin N) (Fin N) k))) = leg23 M := by
  ext ⟨x, i, j⟩ ⟨y, a, b⟩
  by_cases h : x = y <;> simp [threeLeg, leg23, Matrix.algebraMap_matrix_apply, h]

theorem leg23_mul (A C : Matrix (Fin N × Fin N) (Fin N × Fin N) k) :
    leg23 (A * C) = leg23 A * leg23 C := by
  rw [← threeLeg_scalar, ← threeLeg_scalar, ← threeLeg_scalar, ← threeLeg_mul, Matrix.map_mul]

theorem leg23_one : leg23 (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) k) = 1 := by
  ext ⟨x, i, j⟩ ⟨y, a, b⟩
  simp [leg23, Matrix.one_apply]
  grind

variable (q) in
/-- The exchange of two block forms with a common second factor, over the pairs of their first
factors. -/
theorem glBlock_pair_exchange (σ₁ σ₂ : Bool) (h : σ₁ = σ₂ ∨ σ₁ = true) (i j : Fin N) :
    glRMatrix q N * (((glBlock q N σ₁).map fun Z => Z ⊗ₖ (1 : Matrix (Fin N) (Fin N) k)) *
        (glBlock q N σ₂).map fun Z => (1 : Matrix (Fin N) (Fin N) k) ⊗ₖ Z) i j =
      (((glBlock q N σ₂).map fun Z => (1 : Matrix (Fin N) (Fin N) k) ⊗ₖ Z) *
        (glBlock q N σ₁).map fun Z => Z ⊗ₖ (1 : Matrix (Fin N) (Fin N) k)) i j *
        glRMatrix q N := by
  have key : ∀ X Y : Matrix (Fin N) (Fin N) (Matrix (Fin N × Fin N) (Fin N × Fin N) k),
      leg12 (glRMatrix q N) * pairThreeLeg X = pairThreeLeg Y * leg12 (glRMatrix q N) →
      glRMatrix q N * X i j = Y i j * glRMatrix q N := fun X Y e => by
    rw [← pairThreeLeg_diagonal, ← pairThreeLeg_mul, ← pairThreeLeg_mul] at e
    have := congrFun (congrFun (pairThreeLeg_injective e) i) j
    rwa [Matrix.diagonal_mul, Matrix.mul_diagonal] at this
  refine key _ _ ?_
  rw [pairThreeLeg_mul, pairThreeLeg_mul]
  have hL : pairThreeLeg ((glBlock q N σ₁).map fun Z => Z ⊗ₖ (1 : Matrix (Fin N) (Fin N) k)) =
      leg13 (cond σ₁ (glRMatrix q N) (glR21 q⁻¹ N)) := by
    cases σ₁
    · exact pairThreeLeg_left (glR21 q⁻¹ N)
    · exact pairThreeLeg_left (glRMatrix q N)
  have hR : pairThreeLeg ((glBlock q N σ₂).map fun Z => (1 : Matrix (Fin N) (Fin N) k) ⊗ₖ Z) =
      leg23 (cond σ₂ (glRMatrix q N) (glR21 q⁻¹ N)) := by
    cases σ₂
    · exact pairThreeLeg_right (glR21 q⁻¹ N)
    · exact pairThreeLeg_right (glRMatrix q N)
  rw [hL, hR]
  have yb := glRMatrix_yangBaxter q (N := N)
  cases σ₁ <;> cases σ₂
  · show leg12 (glRMatrix q N) * (leg13 (glR21 q⁻¹ N) * leg23 (glR21 q⁻¹ N)) =
      leg23 (glR21 q⁻¹ N) * leg13 (glR21 q⁻¹ N) * leg12 (glRMatrix q N)
    let σ : Fin N × Fin N × Fin N ≃ Fin N × Fin N × Fin N :=
      ⟨fun x => (x.2.2, x.1, x.2.1), fun x => (x.2.1, x.2.2, x.1), fun _ => rfl, fun _ => rfl⟩
    have h1 : (leg12 (glRMatrix q N)).submatrix σ σ = leg13 (glR21 q N) := by
      ext x y; simp [leg12, leg13, glR21, σ]
    have h2 : (leg13 (glRMatrix q N)).submatrix σ σ = leg23 (glR21 q N) := by
      ext x y; simp [leg23, leg13, glR21, σ, Prod.swap]
    have h3 : (leg23 (glRMatrix q N)).submatrix σ σ = leg12 (glRMatrix q N) := by
      ext x y; simp [leg12, leg23, σ]
    have e := congrArg (fun M => M.submatrix σ σ) yb
    simp only [← submatrix_mul_equiv _ _ σ σ σ, h1, h2, h3] at e
    rw [← mul_assoc]
    exact exch_inv e.symm (by rw [← leg13_mul, glR21_mul_inv, leg13_one])
      (by rw [← leg13_mul]; simpa using congrArg leg13 (glR21_mul_inv q⁻¹ N) |>.trans leg13_one)
      (by rw [← leg23_mul, glR21_mul_inv]; exact leg23_one)
      (by rw [← leg23_mul]; simpa using congrArg leg23 (glR21_mul_inv q⁻¹ N) |>.trans leg23_one)
  · simp at h
  · show leg12 (glRMatrix q N) * (leg13 (glRMatrix q N) * leg23 (glR21 q⁻¹ N)) =
      leg23 (glR21 q⁻¹ N) * leg13 (glRMatrix q N) * leg12 (glRMatrix q N)
    let σ : Fin N × Fin N × Fin N ≃ Fin N × Fin N × Fin N :=
      ⟨fun x => (x.1, x.2.2, x.2.1), fun x => (x.1, x.2.2, x.2.1), fun _ => rfl, fun _ => rfl⟩
    have h1 : (leg12 (glRMatrix q N)).submatrix σ σ = leg13 (glRMatrix q N) := by
      ext x y; simp [leg12, leg13, σ]
    have h2 : (leg13 (glRMatrix q N)).submatrix σ σ = leg12 (glRMatrix q N) := by
      ext x y; simp [leg12, leg13, σ]
    have h3 : (leg23 (glRMatrix q N)).submatrix σ σ = leg23 (glR21 q N) := by
      ext x y; simp [leg23, glR21, σ, Prod.swap]
    have e := congrArg (fun M => M.submatrix σ σ) yb
    simp only [← submatrix_mul_equiv _ _ σ σ σ, h1, h2, h3] at e
    have a₁ : leg23 (glR21 q⁻¹ N) * leg23 (glR21 q N) = 1 := by
      rw [← leg23_mul]; simpa using congrArg leg23 (glR21_mul_inv q⁻¹ N) |>.trans leg23_one
    have a₂ : leg23 (glR21 q N) * leg23 (glR21 q⁻¹ N) = 1 := by
      rw [← leg23_mul, glR21_mul_inv]; exact leg23_one
    calc leg12 (glRMatrix q N) * (leg13 (glRMatrix q N) * leg23 (glR21 q⁻¹ N))
        = leg23 (glR21 q⁻¹ N) * (leg23 (glR21 q N) * leg12 (glRMatrix q N) *
            leg13 (glRMatrix q N)) * leg23 (glR21 q⁻¹ N) := by
          rw [← mul_assoc, ← mul_assoc, ← mul_assoc, a₁, one_mul]
      _ = leg23 (glR21 q⁻¹ N) * (leg13 (glRMatrix q N) * leg12 (glRMatrix q N) *
            leg23 (glR21 q N)) * leg23 (glR21 q⁻¹ N) := by rw [e]
      _ = _ := by simp only [mul_assoc, a₂, mul_one]
  · show leg12 (glRMatrix q N) * (leg13 (glRMatrix q N) * leg23 (glRMatrix q N)) =
      leg23 (glRMatrix q N) * leg13 (glRMatrix q N) * leg12 (glRMatrix q N)
    rw [← mul_assoc]
    exact yb

end QuantumGroup.QuiverFrobenius
