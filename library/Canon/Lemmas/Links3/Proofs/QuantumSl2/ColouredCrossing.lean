import Canon.Lemmas.Links3.Proofs.CableFormula.CrossingOperator
import Canon.Lemmas.Links3.Proofs.QuantumSl2.WeightModuleRMatrix
import Canon.Published3.QuantumSl2.ColouredCrossing
import Canon.Published3.QuantumSl2.RMatrixCoefficient

/-!
# The crossing of two coloured strands in the bracket variable

A proof writes the weight `Canon.QHolonomicity.WeightModule.braiding` of a crossing in terms of the
upper and of the lower strand, and a negative crossing with the R-matrix of the dual modules at the
inverse parameter. The official map `Published3.colouredCrossing` lists the strands from left to
right, and a negative crossing gets the inverse of the R-matrix.

## Main results

* `Published3.Links.ColouredCrossing.braidingCoeff_eq_rMatrixCoeff`: the coefficients of the
  R-matrix agree.
* `Published3.Links.ColouredCrossing.braiding_true_eq`, `braiding_false_eq`: the weights of a
  crossing are the entries of the official map.
-/

open Matrix Finset QuantumSl2 Canon.QHolonomicity
open scoped Kronecker

namespace Published3.Links.ColouredCrossing

variable {k : Type*} [Field k]

/-- **The coefficients of the R-matrix agree**: those of the proofs for the bracket variable `s` are
the official ones for `q = s²`. -/
theorem braidingCoeff_eq_rMatrixCoeff (s : kˣ) (n : ℕ) :
    braidingCoeff s n = rMatrixCoeff (s ^ 2) n := by
  rw [braidingCoeff_eq, qExpCoeff, rMatrixCoeff, Units.val_inv_eq_inv_val, div_mul_eq_mul_div]

section Inverse

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The R-matrix of two modules as a product of matrices. -/
private theorem of_rMatrix_eq (A : kˣ) (M : WeightModule k ι) (N : WeightModule k κ) {B : ℕ}
    (hB : M.raise ^ B = 0) :
    of (fun x y : ι × κ => WeightModule.rMatrix A M N y.1 y.2 x.1 x.2) =
      (∑ j ∈ range B, braidingCoeff A j • (M.raise ⊗ₖ N.lower) ^ j) *
        diagonal fun y : ι × κ => ((A ^ (M.wt y.1 * N.wt y.2) : kˣ) : k) := by
  ext x y
  rw [mul_diagonal, Matrix.sum_apply, of_apply, WeightModule.rMatrix]
  simp only [WeightModule.kronecker_pow, Matrix.smul_apply, kroneckerMap_apply, smul_eq_mul]
  set j := ((M.wt x.1 - M.wt y.1) / 2).toNat with hj
  rw [sum_eq_single j, mul_assoc (braidingCoeff A j)]
  · intro i _ hi
    by_cases h : (M.raise ^ i) x.1 y.1 = 0
    · rw [h, zero_mul, mul_zero]
    · exact absurd (WeightModule.toNat_wt_sub h).symm hi
  · intro h
    rw [mem_range, not_lt] at h
    rw [← Nat.add_sub_cancel' h, pow_add, hB, zero_mul, Matrix.zero_apply, zero_mul, mul_zero]

/-- The R-matrix of the dual modules at the inverse parameter is the inverse of the R-matrix. -/
private theorem of_rMatrix_mul_of_rMatrix_dual {A : kˣ} (hA : ∀ n : ℕ, n ≠ 0 → (A : k) ^ n ≠ 1)
    (M : WeightModule k ι) (N : WeightModule k κ) :
    of (fun x y : ι × κ => WeightModule.rMatrix A M N y.1 y.2 x.1 x.2) *
      of (fun x y : ι × κ => WeightModule.rMatrix A⁻¹ M.dual N.dual x.1 x.2 y.1 y.2) = 1 := by
  obtain ⟨B, hB⟩ := M.exists_raise_pow_eq_zero
  have hz : (M.raise ⊗ₖ N.lower) ^ B = 0 := by
    rw [WeightModule.kronecker_pow, hB, zero_kronecker]
  have hD : (diagonal fun y : ι × κ => ((A ^ (M.wt y.1 * N.wt y.2) : kˣ) : k)) *
      (diagonal fun y : ι × κ => ((A⁻¹ ^ (M.wt y.1 * N.wt y.2) : kˣ) : k)) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext y
    rw [← Units.val_mul, ← mul_zpow, mul_inv_cancel, one_zpow, Units.val_one]
  have h := congrArg transpose (of_rMatrix_eq A⁻¹ M.dual N.dual (B := B) (by
    rw [WeightModule.dual, ← transpose_pow, hB, transpose_zero]))
  rw [transpose_mul, diagonal_transpose, transpose_sum] at h
  simp only [transpose_smul, transpose_pow, WeightModule.dual, ← kroneckerMap_transpose,
    transpose_transpose, neg_mul_neg] at h
  refine (congrArg₂ (· * ·) (of_rMatrix_eq A M N hB) h).trans ?_
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _), hD, Matrix.one_mul,
    CrossingOperator.sum_pow_mul_sum_pow hA hz]

end Inverse

variable {s : kˣ}

/-- **The weights of a positive crossing**, at which the upper strand starts on the left, are the
entries of the official map. -/
theorem braiding_true_eq (X Y : WeightModuleB (s ^ 2)) (u u' : X.ι) (l l' : Y.ι) :
    WeightModule.braiding s true (bracketModule X) (bracketModule Y) u l u' l' =
      colouredCrossing true X Y (l', u') (u, l) :=
  rMatrix_bracketModule X Y u u' l l'

/-- **The weights of a negative crossing**, at which the upper strand starts on the right, are the
entries of the official map if `s` is not a root of unity. -/
theorem braiding_false_eq (hs : ∀ n : ℕ, n ≠ 0 → (s : k) ^ n ≠ 1) (X Y : WeightModuleB (s ^ 2))
    (u u' : Y.ι) (l l' : X.ι) :
    WeightModule.braiding s false (bracketModule Y) (bracketModule X) u l u' l' =
      colouredCrossing false X Y (u', l') (l, u) := by
  have h := of_rMatrix_mul_of_rMatrix_dual hs (bracketModule Y) (bracketModule X)
  have hR : of (fun x y : Y.ι × X.ι =>
      WeightModule.rMatrix s (bracketModule Y) (bracketModule X) y.1 y.2 x.1 x.2) =
        WeightModuleB.rMatrix Y X :=
    Matrix.ext fun x y => rMatrix_bracketModule Y X y.1 x.1 y.2 x.2
  rw [hR] at h
  exact (congrFun₂ (Matrix.inv_eq_right_inv h) (u', l') (u, l)).symm

end Published3.Links.ColouredCrossing
