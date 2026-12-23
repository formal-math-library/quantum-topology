/-
The residual action and the differential as matrices on residual coordinates.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.FactorDifference
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.LaplacianFrame

/-!
# The matrices of the residual action

With `σ` the parities of the coordinates, `P` the pairing and `A` the coefficients of the
residual action, the derivation by the residual differential has the matrix
`(-1) ^ (n + 1) σ A P`.  It squares to zero and commutes with the matrix of a reduction.

## Main definitions

* `QuantisationTheory.BVBFV.parityMatrix`: the diagonal matrix of parities.
* `QuantisationTheory.BVBFV.actionMatrix`: the coefficients of the residual action.
* `QuantisationTheory.BVBFV.differentialMatrix`: the matrix of the residual differential.

## Main results

* `QuantisationTheory.BVBFV.actionMatrix_mul_pairing_mul_self`: `A P A = 0`.
* `QuantisationTheory.BVBFV.componentMatrix_mul_differentialMatrix`: reductions are chain maps.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical Matrix
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P) (ι : Type) [Fintype ι]

/-- The parities of the residual coordinates. -/
def parityMatrix : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ :=
  Matrix.diagonal fun y => (((coordinateDegree W.deg y).negOnePow : ℤ) : ℝ)

/-- The coefficients of the residual action. -/
def actionMatrix : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ :=
  Matrix.of W.actionCoefficient

/-- The matrix of the derivation by the residual differential. -/
def differentialMatrix : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ :=
  (-1 : ℝ) ^ (n + 1) • (parityMatrix W ι * actionMatrix W ι * pairingMatrix n W.deg)

variable {W ι}

theorem parityMatrix_mul_self : parityMatrix W ι * parityMatrix W ι = 1 := by
  rw [parityMatrix, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  refine congrArg Matrix.diagonal (funext fun y => ?_)
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

omit [Fintype ι] in
theorem parityMatrix_transpose : (parityMatrix W ι)ᵀ = parityMatrix W ι :=
  Matrix.diagonal_transpose _

/-- An even matrix commutes with the parities. -/
theorem parityMatrix_mul_of_degree {B : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ} {d : ℤ}
    (hB : ∀ y z, coordinateDegree W.deg y + coordinateDegree W.deg z ≠ d → B y z = 0) :
    parityMatrix W ι * B = ((d.negOnePow : ℤ) : ℝ) • (B * parityMatrix W ι) := by
  ext y z
  rw [parityMatrix, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, smul_eq_mul]
  by_cases h : coordinateDegree W.deg y + coordinateDegree W.deg z = d
  · rw [← h, Int.negOnePow_add, Units.val_mul, Int.cast_mul]
    have hz : (((coordinateDegree W.deg z).negOnePow : ℤ) : ℝ) *
        (((coordinateDegree W.deg z).negOnePow : ℤ) : ℝ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    linear_combination (-(((coordinateDegree W.deg y).negOnePow : ℤ) : ℝ) * B y z) * hz
  · simp [hB y z h]

/-- A graded symmetric matrix of degree zero and its transpose. -/
theorem transpose_of_symm {B : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ}
    (hB : ∀ y z, coordinateDegree W.deg y + coordinateDegree W.deg z ≠ 0 → B y z = 0)
    (hs : ∀ y z, B y z = koszulSign ℝ (coordinateDegree W.deg y) (coordinateDegree W.deg z) *
      B z y) :
    Bᵀ = parityMatrix W ι * B := by
  ext y z
  rw [Matrix.transpose_apply, parityMatrix, Matrix.diagonal_mul, hs z y]
  by_cases h : coordinateDegree W.deg y + coordinateDegree W.deg z = 0
  · rw [show coordinateDegree W.deg z = -coordinateDegree W.deg y by omega, koszulSign,
      neg_mul, Int.negOnePow_neg, Int.negOnePow_mul_self]
  · simp [hB y z h]

theorem actionMatrix_transpose :
    (actionMatrix W ι)ᵀ = parityMatrix W ι * actionMatrix W ι :=
  transpose_of_symm (fun y z => actionCoefficient_eq_zero W y z) (actionCoefficient_symm W)

theorem parityMatrix_mul_actionMatrix :
    parityMatrix W ι * actionMatrix W ι = actionMatrix W ι * parityMatrix W ι := by
  rw [parityMatrix_mul_of_degree (B := actionMatrix W ι) (d := 0)
    fun y z => actionCoefficient_eq_zero W y z]
  simp

omit [Fintype ι] in
/-- The pairing has degree minus one. -/
theorem pairingMatrix_eq_zero (y z : Bool × ι × W.Res)
    (h : coordinateDegree W.deg y + coordinateDegree W.deg z ≠ -1) :
    pairingMatrix n W.deg y z = 0 := by
  rw [pairingMatrix, Matrix.of_apply, if_neg fun hz => h ?_]
  subst hz
  obtain ⟨_ | _, i, r⟩ := y <;> simp [coordinateDegree]

omit [Fintype ι] in
theorem pairingMatrix_transpose :
    (pairingMatrix (ι := ι) n W.deg)ᵀ = pairingMatrix n W.deg := by
  ext y z
  simp only [Matrix.transpose_apply, pairingMatrix, Matrix.of_apply]
  by_cases h : z = (!y.1, y.2)
  · subst h
    simp
  · rw [if_neg h, if_neg fun hy => h ?_]
    subst hy
    simp

theorem parityMatrix_mul_pairingMatrix :
    parityMatrix W ι * pairingMatrix (ι := ι) n W.deg =
      -(pairingMatrix (ι := ι) n W.deg * parityMatrix W ι) := by
  rw [parityMatrix_mul_of_degree (B := pairingMatrix (ι := ι) n W.deg) (d := -1)
    fun y z => pairingMatrix_eq_zero y z]
  simp

/-- The product with the pairing moves a column to the conjugate coordinate. -/
theorem mul_pairingMatrix_apply (B : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ)
    (y z : Bool × ι × W.Res) :
    ((B * pairingMatrix (ι := ι) n W.deg :
      Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ) y z) =
      B y (!z.1, z.2) * pairingSign n (W.deg z.2.2) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (!z.1, z.2) (fun w _ hw => ?_)
    fun h => absurd (Finset.mem_univ _) h]
  · simp [pairingMatrix]
  · rw [pairingMatrix, Matrix.of_apply, if_neg fun hz => hw ?_, mul_zero]
    subst hz
    simp

/-- The entries of the differential. -/
theorem differentialMatrix_apply (y z : Bool × ι × W.Res) :
    differentialMatrix W ι y z = if y.1 = z.1 ∧ y.2.1 = z.2.1 then
      (((coordinateDegree W.deg y).negOnePow : ℤ) : ℝ) * (if y.1 then W.differential y.2.2 z.2.2
        else (-1) ^ (n + 1 + W.deg z.2.2) * W.differential z.2.2 y.2.2) else 0 := by
  rw [differentialMatrix, Matrix.smul_apply, mul_pairingMatrix_apply, parityMatrix,
    Matrix.diagonal_mul, smul_eq_mul, actionMatrix, Matrix.of_apply]
  obtain ⟨_ | _, j, s⟩ := y <;> obtain ⟨_ | _, i, r⟩ := z
  all_goals simp only [ResidualSpace.actionCoefficient, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, Bool.true_eq_false, false_and, true_and, if_false, if_true, mul_zero,
    zero_mul]
  · by_cases hi : j = i
    swap
    · rw [if_neg hi, if_neg hi]
      simp
    rw [if_pos hi, if_pos hi, pairingSign, koszulSign]
    by_cases hd : W.deg s = W.deg r + 1
    swap
    · rw [W.differential_eq_zero r s hd]
      simp
    have key : ((-1 : ℝ) ^ (n + 1)) * ((((1 * (1 + (n : ℤ) * (1 - (W.deg r : ℤ)))).negOnePow :
        ℤ) : ℝ) * ((((1 - (W.deg r : ℤ)) * ((n : ℤ) + 1 - W.deg r)).negOnePow : ℤ) : ℝ)) =
          (-1) ^ (n + 1 + W.deg r) := by
      simp only [← Int.cast_negOnePow_natCast, ← Int.cast_mul, ← Units.val_mul,
        ← Int.negOnePow_add]
      congr 2
      rw [Int.negOnePow_eq_iff]
      obtain ⟨u, hu⟩ := Int.even_mul_succ_self (W.deg r : ℤ)
      refine ⟨u + 1 - (W.deg r : ℤ) * (n + 2) + (n : ℤ), ?_⟩
      push_cast
      linear_combination hu
    linear_combination ((((coordinateDegree W.deg (false, j, s)).negOnePow : ℤ) : ℝ) *
      W.differential r s) * key
  · by_cases hi : i = j
    swap
    · rw [if_neg hi, if_neg (Ne.symm hi)]
      simp
    rw [if_pos hi, if_pos hi.symm, pairingSign, koszulSign, koszulSign]
    by_cases hd : W.deg r = W.deg s + 1
    swap
    · rw [W.differential_eq_zero s r hd]
      simp
    have key : ((-1 : ℝ) ^ (n + 1)) * ((((1 * (1 + (n : ℤ) * (1 - (W.deg r : ℤ)))).negOnePow :
        ℤ) : ℝ) * (((((1 - (W.deg s : ℤ)) * ((W.deg r : ℤ) - 2)).negOnePow : ℤ) : ℝ) *
        ((((1 - (W.deg s : ℤ)) * ((n : ℤ) + 1 - W.deg s)).negOnePow : ℤ) : ℝ))) = 1 := by
      simp only [← Int.cast_negOnePow_natCast, ← Int.cast_mul, ← Units.val_mul,
        ← Int.negOnePow_add]
      rw [Int.negOnePow_even, Units.val_one, Int.cast_one]
      refine ⟨(n : ℤ) + 1 - (W.deg s : ℤ) * n, ?_⟩
      rw [show (W.deg r : ℤ) = W.deg s + 1 by omega]
      push_cast
      ring
    linear_combination ((((coordinateDegree W.deg (true, j, s)).negOnePow : ℤ) : ℝ) *
      W.differential s r) * key

/-- The differential squares to zero. -/
theorem differentialMatrix_mul_self : differentialMatrix W ι * differentialMatrix W ι = 0 := by
  ext y z
  rw [Matrix.mul_apply, Matrix.zero_apply]
  simp only [differentialMatrix_apply, Fintype.sum_prod_type]
  obtain ⟨b, j, s⟩ := y
  obtain ⟨b', i, r⟩ := z
  rw [Finset.sum_eq_single b (fun c _ hc => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero
      fun _ _ => by rw [if_neg (fun h => hc h.1.symm), zero_mul])
    fun h => absurd (Finset.mem_univ _) h,
    Finset.sum_eq_single j (fun c _ hc => Finset.sum_eq_zero fun _ _ => by
      rw [if_neg (fun h => hc h.2.symm), zero_mul]) fun h => absurd (Finset.mem_univ _) h]
  by_cases h : b = b' ∧ j = i
  swap
  · exact Finset.sum_eq_zero fun _ _ => by rw [if_neg h, mul_zero]
  obtain ⟨rfl, rfl⟩ := h
  cases b <;>
    simp only [and_self, if_true, Bool.false_eq_true, if_false]
  · rw [← mul_zero ((((coordinateDegree W.deg (false, j, s)).negOnePow : ℤ) : ℝ) *
        ((((coordinateDegree W.deg (false, j, s)) - 1).negOnePow : ℤ) : ℝ) *
          (-1) ^ (n + 1 + W.deg r) * (-1) ^ (n + 1 + (W.deg r + 1))),
      ← differential_comp W r s, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases h1 : W.deg u = W.deg r + 1
    swap; · simp [W.differential_eq_zero r u h1]
    by_cases h2 : W.deg s = W.deg u + 1
    swap; · simp [W.differential_eq_zero u s h2]
    rw [show coordinateDegree W.deg (false, j, s) - 1 = coordinateDegree W.deg (false, j, u) by
      simp [coordinateDegree, h2]; ring, h1]
    ring
  · rw [← mul_zero ((((coordinateDegree W.deg (true, j, s)).negOnePow : ℤ) : ℝ) *
        ((((coordinateDegree W.deg (true, j, s)) - 1).negOnePow : ℤ) : ℝ)),
      ← differential_comp W s r, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases h1 : W.deg u = W.deg s + 1
    swap; · simp [W.differential_eq_zero s u h1]
    rw [show coordinateDegree W.deg (true, j, s) - 1 = coordinateDegree W.deg (true, j, u) by
      simp [coordinateDegree, h1]]
    ring

/-- **`A P A = 0`.** -/
theorem actionMatrix_mul_pairing_mul_self :
    actionMatrix W ι * pairingMatrix n W.deg * actionMatrix W ι = 0 := by
  set S := parityMatrix W ι
  set A := actionMatrix W ι
  set Q := pairingMatrix n W.deg (ι := ι)
  have h := differentialMatrix_mul_self (W := W) (ι := ι)
  simp only [differentialMatrix, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at h
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul] at h
  have hQS : Q * S = -(S * Q) := by rw [parityMatrix_mul_pairingMatrix, neg_neg]
  have hSAS : S * A * S = A := by
    rw [parityMatrix_mul_actionMatrix, Matrix.mul_assoc, parityMatrix_mul_self, Matrix.mul_one]
  calc A * Q * A = (A * Q * A * Q) * Q := by
        rw [Matrix.mul_assoc _ Q Q, pairingMatrix_mul_self, Matrix.mul_one]
    _ = -(S * A * Q * (S * A * Q)) * Q := by
        congr 1
        rw [show S * A * Q * (S * A * Q) = S * A * (Q * S) * A * Q by simp only [Matrix.mul_assoc],
          hQS, Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_mul, neg_neg,
          show S * A * (S * Q) * A * Q = S * A * S * (Q * A * Q) by simp only [Matrix.mul_assoc],
          hSAS]
        simp only [Matrix.mul_assoc]
    _ = 0 := by rw [h]; simp

section Reduction

variable {W' : ResidualSpace P} {M : Bool → W'.Res → W.Res → ℝ}

/-- A reduction as a matrix. -/
abbrev reductionMatrix (W W' : ResidualSpace P) (ι : Type) (M : Bool → W'.Res → W.Res → ℝ) :
    Matrix (Bool × ι × W'.Res) (Bool × ι × W.Res) ℝ :=
  Matrix.of (componentMatrix ι M)

omit [Fintype ι] in
/-- A reduction keeps the degrees of the coordinates. -/
theorem reductionMatrix_eq_zero (hM : IsResidualReduction W W' M) {x : Bool × ι × W'.Res}
    {y : Bool × ι × W.Res} (h : coordinateDegree W.deg y ≠ coordinateDegree W'.deg x) :
    componentMatrix ι M x y = 0 := by
  rw [componentMatrix_eq]
  exact componentVector_eq_zero x.1 x.2.1 (fun r hr => hM.1 x.1 x.2.2 r hr) y h

/-- **A reduction carries the differential to that of the smaller space.** -/
theorem componentMatrix_mul_differentialMatrix (hM : IsResidualReduction W W' M) :
    reductionMatrix W W' ι M * differentialMatrix W ι =
      differentialMatrix W' ι * reductionMatrix W W' ι M := by
  ext ⟨b, i, t⟩ ⟨b', j, s⟩
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [differentialMatrix_apply, reductionMatrix, Matrix.of_apply, componentMatrix_eq,
    componentVector_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single b (fun c _ hc => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero
      fun _ _ => by rw [if_neg (fun h => hc h.1), zero_mul])
    fun h => absurd (Finset.mem_univ _) h,
    Finset.sum_eq_single i (fun c _ hc => Finset.sum_eq_zero fun _ _ => by
      rw [if_neg (fun h => hc h.2), zero_mul]) fun h => absurd (Finset.mem_univ _) h,
    Finset.sum_eq_single b (fun c _ hc => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero
      fun _ _ => by rw [if_neg (fun h => hc h.1.symm), zero_mul])
    fun h => absurd (Finset.mem_univ _) h,
    Finset.sum_eq_single i (fun c _ hc => Finset.sum_eq_zero fun _ _ => by
      rw [if_neg (fun h => hc h.2.symm), zero_mul]) fun h => absurd (Finset.mem_univ _) h]
  by_cases h : b = b' ∧ i = j
  swap
  · refine (Finset.sum_eq_zero fun r _ => ?_).trans (Finset.sum_eq_zero fun u _ => ?_).symm
    · rw [if_neg h, mul_zero]
    · rw [if_neg (c := b' = b ∧ j = i) fun h' => h ⟨h'.1.symm, h'.2.symm⟩, mul_zero]
  obtain ⟨rfl, rfl⟩ := h
  cases b <;> simp only [and_self, if_true, Bool.false_eq_true, if_false]
  · calc ∑ r, M false t r * ((((coordinateDegree W.deg (false, i, r)).negOnePow : ℤ) : ℝ) *
          ((-1) ^ (n + 1 + W.deg s) * W.differential s r))
        = (((coordinateDegree W'.deg (false, i, t)).negOnePow : ℤ) : ℝ) *
            (-1) ^ (n + 1 + W.deg s) * ∑ r, M false t r * W.differential s r := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          by_cases hr : W.deg r = W'.deg t
          · simp only [coordinateDegree, hr]
            ring
          · simp [hM.1 false t r hr]
      _ = _ := by
          rw [hM.2.2.2.1, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hu : W.deg s = W'.deg u
          · rw [hu]; ring
          · simp [hM.1 false u s hu]
  · calc ∑ r, M true t r * ((((coordinateDegree W.deg (true, i, r)).negOnePow : ℤ) : ℝ) *
          W.differential r s)
        = (((coordinateDegree W'.deg (true, i, t)).negOnePow : ℤ) : ℝ) *
            ∑ r, M true t r * W.differential r s := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          by_cases hr : W.deg r = W'.deg t
          · simp only [coordinateDegree, hr]
            ring
          · simp [hM.1 true t r hr]
      _ = _ := by
          rw [hM.2.2.1, Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ => by ring

theorem reductionMatrix_mul_parityMatrix (hM : IsResidualReduction W W' M) :
    reductionMatrix W W' ι M * parityMatrix W ι =
      parityMatrix W' ι * reductionMatrix W W' ι M := by
  ext x y
  rw [parityMatrix, parityMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul]
  show componentMatrix ι M x y * _ = _ * componentMatrix ι M x y
  by_cases h : coordinateDegree W.deg y = coordinateDegree W'.deg x
  · rw [h, mul_comm]
  · simp [reductionMatrix_eq_zero hM h]

/-- A reduction carries the action with the pairing to that of the smaller space. -/
theorem reductionMatrix_mul_action (hM : IsResidualReduction W W' M) :
    reductionMatrix W W' ι M * (actionMatrix W ι * pairingMatrix n W.deg) =
      actionMatrix W' ι * pairingMatrix n W'.deg * reductionMatrix W W' ι M := by
  have h := componentMatrix_mul_differentialMatrix (ι := ι) hM
  simp only [differentialMatrix, Matrix.mul_smul, Matrix.smul_mul] at h
  have h' := congrArg (fun X => parityMatrix W' ι * X)
    (smul_right_injective (Matrix (Bool × ι × W'.Res) (Bool × ι × W.Res) ℝ)
      (pow_ne_zero (n + 1) (by norm_num : (-1 : ℝ) ≠ 0)) h)
  simp only [← Matrix.mul_assoc, ← reductionMatrix_mul_parityMatrix hM] at h'
  simp only [Matrix.mul_assoc] at h' ⊢
  rw [← Matrix.mul_assoc (parityMatrix W ι) (parityMatrix W ι), parityMatrix_mul_self,
    Matrix.one_mul] at h'
  refine h'.trans ?_
  rw [← Matrix.mul_assoc (parityMatrix W' ι) (parityMatrix W' ι), parityMatrix_mul_self,
    Matrix.one_mul]

end Reduction

end QuantisationTheory.BVBFV
