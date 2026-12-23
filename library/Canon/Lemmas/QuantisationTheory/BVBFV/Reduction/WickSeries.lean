/-
Truncated exponentials of contractions and the master equation.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ConstantCoefficient
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.SecondOrder
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleActionBracket
import Canon.Lemmas.QuantisationTheory.BVBFV.StateScaling

/-!
# Exponentials of two contractions

For homotopy tensors `c₁`, `c₀` the contractions `T = (iħ/2) ∂∂` satisfy `T 𝔇 + R = 𝔇 T`, where
`𝔇` is the operator of the master equation of the Feynman series and `R` the Laplacian along the
complement.  The difference of the truncated exponentials of `T₁` and `T₀` of a solution is half
the reduced operator of an explicit functional, up to a term with the last contraction.

## Main definitions

* `QuantisationTheory.BVBFV.scaledContraction`: one contraction with its factor `iħ/2`.
* `QuantisationTheory.BVBFV.contractionExp`: the truncated exponential.
* `QuantisationTheory.BVBFV.contractionSum`, `QuantisationTheory.BVBFV.contractionMean`: the
  interpolating sums.
* `QuantisationTheory.BVBFV.feynmanMaster`, `QuantisationTheory.BVBFV.reducedMaster`: the operators.

## Main results

* `QuantisationTheory.BVBFV.contractionExp_sub_eq`: the difference of two exponentials.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical Matrix
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] {W W' : ResidualSpace P}

omit [Fintype ι] in
/-- The boundary operator is additive. -/
theorem boundaryOperator_add (V : Interaction n P.M ι) (hn : n ≠ 0) (W : ResidualSpace P)
    (X Y : List (W.gaugeData.variables ι).Point → StateRing) :
    boundaryOperator V W.gaugeData P.boundaryOrientation (X + Y) =
      boundaryOperator V W.gaugeData P.boundaryOrientation X +
        boundaryOperator V W.gaugeData P.boundaryOrientation Y := by
  funext l
  refine PowerSeries.ext fun K => ?_
  let T := truncatedLinear V P.boundaryOrientation K W.gaugeData P.isClopen_aPart
  have hT : ∀ Z, PowerSeries.coeff K (boundaryOperator V W.gaugeData P.boundaryOrientation Z l) =
      PowerSeries.coeff K (T Z l) :=
    fun Z => agreeUpTo_boundaryOperator W.gaugeData P.isClopen_aPart V hn _ K Z l K le_rfl
  rw [Pi.add_apply, map_add, hT, hT, hT, map_add, Pi.add_apply, map_add]

/-- A real number as a constant series. -/
theorem algebraMap_eq_constantCoefficient (t : ℝ) :
    algebraMap ℝ StateRing t = constantCoefficient (t : ℂ) 0 := by
  have h := real_smul_stateRing t 1
  rwa [Algebra.smul_def, mul_one, mul_one] at h

/-- One contraction with the factor `iħ/2`. -/
def scaledContraction (c : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ)
    (X : List (W.gaugeData.variables ι).Point → StateRing) :
    List (W.gaugeData.variables ι).Point → StateRing :=
  constantCoefficient (Complex.I / 2) 1 • secondOrder c X

/-- The first `N` terms of the exponential of a contraction. -/
def contractionExp (c : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ) (N : ℕ)
    (X : List (W.gaugeData.variables ι).Point → StateRing) :
    List (W.gaugeData.variables ι).Point → StateRing :=
  ∑ j ∈ Finset.range N,
    algebraMap ℝ StateRing ((j.factorial : ℝ)⁻¹) • (scaledContraction c)^[j] X

/-- The sum `T₁ ^ j + T₁ ^ (j - 1) T₀ + ⋯ + T₀ ^ j`. -/
def contractionSum (c₁ c₀ : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ) :
    ℕ → (List (W.gaugeData.variables ι).Point → StateRing) →
      List (W.gaugeData.variables ι).Point → StateRing
  | 0, X => X
  | j + 1, X => scaledContraction c₁ (contractionSum c₁ c₀ j X) + (scaledContraction c₀)^[j + 1] X

/-- The first `N` terms of the mean of the exponentials between `T₀` and `T₁`. -/
def contractionMean (c₁ c₀ : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ) (N : ℕ)
    (X : List (W.gaugeData.variables ι).Point → StateRing) :
    List (W.gaugeData.variables ι).Point → StateRing :=
  ∑ j ∈ Finset.range N,
    algebraMap ℝ StateRing (((j + 1).factorial : ℝ)⁻¹) • contractionSum c₁ c₀ j X

/-- The Laplacian of the complement of the image, with its factor `ħ²`. -/
def complementLaplacian (W W' : ResidualSpace P) (M : Bool → W'.Res → W.Res → ℝ)
    (X : List (W.gaugeData.variables ι).Point → StateRing) :
    List (W.gaugeData.variables ι).Point → StateRing :=
  constantCoefficient 1 2 • secondOrder ((2⁻¹ : ℝ) • (pairingMatrix (ι := ι) n W.deg -
    Matrix.transpose (reductionMatrix W W' ι M) * pairingMatrix (ι := ι) n W'.deg *
      reductionMatrix W W' ι M)) X

/-- The operator that kills the Feynman series of a space of residual fields. -/
def feynmanMaster (V : Interaction n P.M ι) (W : ResidualSpace P)
    (X : List (W.gaugeData.variables ι).Point → StateRing) :
    List (W.gaugeData.variables ι).Point → StateRing :=
  constantCoefficient 1 2 • secondOrder ((2⁻¹ : ℝ) • pairingMatrix (ι := ι) n W.deg) X +
    boundaryOperator V W.gaugeData P.boundaryOrientation X +
      constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 •
        derivation (residualDifferential W ι) X

/-- The same operator with the Laplacian of the image of a reduction. -/
def reducedMaster (V : Interaction n P.M ι) (W W' : ResidualSpace P)
    (M : Bool → W'.Res → W.Res → ℝ) (X : List (W.gaugeData.variables ι).Point → StateRing) :
    List (W.gaugeData.variables ι).Point → StateRing :=
  constantCoefficient 1 2 • secondOrder ((2⁻¹ : ℝ) •
      (Matrix.transpose (reductionMatrix W W' ι M) * pairingMatrix (ι := ι) n W'.deg *
        reductionMatrix W W' ι M)) X +
    boundaryOperator V W.gaugeData P.boundaryOrientation X +
      constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 •
        derivation (residualDifferential W ι) X

variable {c c₀ c₁ : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ}
  {M : Bool → W'.Res → W.Res → ℝ} {V : Interaction n P.M ι}
  {X : List (W.gaugeData.variables ι).Point → StateRing}

theorem scaledContraction_add (X Y : List (W.gaugeData.variables ι).Point → StateRing) :
    scaledContraction c (X + Y) = scaledContraction c X + scaledContraction c Y := by
  rw [scaledContraction, secondOrder_add, smul_add]
  rfl

theorem scaledContraction_smul (a : StateRing)
    (X : List (W.gaugeData.variables ι).Point → StateRing) :
    scaledContraction c (a • X) = a • scaledContraction c X := by
  rw [scaledContraction, secondOrder_smul, smul_comm]
  rfl

theorem scaledContraction_mem
    (hX : X ∈ formalFunctionals (W.gaugeData.variables ι) StateRing) :
    scaledContraction c X ∈ formalFunctionals (W.gaugeData.variables ι) StateRing :=
  Submodule.smul_mem _ _ (secondOrder_mem hX)

theorem iterate_scaledContraction_mem
    (hX : X ∈ formalFunctionals (W.gaugeData.variables ι) StateRing) (j : ℕ) :
    (scaledContraction c)^[j] X ∈ formalFunctionals (W.gaugeData.variables ι) StateRing := by
  induction j with
  | zero => exact hX
  | succ j ih => rw [Function.iterate_succ_apply']; exact scaledContraction_mem ih

theorem contractionSum_mem (hX : X ∈ formalFunctionals (W.gaugeData.variables ι) StateRing)
    (j : ℕ) :
    contractionSum c₁ c₀ j X ∈ formalFunctionals (W.gaugeData.variables ι) StateRing := by
  induction j with
  | zero => exact hX
  | succ j ih =>
    exact Submodule.add_mem _ (scaledContraction_mem ih) (iterate_scaledContraction_mem hX _)

theorem contractionMean_mem (hX : X ∈ formalFunctionals (W.gaugeData.variables ι) StateRing)
    (N : ℕ) :
    contractionMean c₁ c₀ N X ∈ formalFunctionals (W.gaugeData.variables ι) StateRing :=
  Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (contractionSum_mem hX _)

theorem complementLaplacian_add (X Y : List (W.gaugeData.variables ι).Point → StateRing) :
    complementLaplacian W W' M (X + Y) =
      complementLaplacian W W' M X + complementLaplacian W W' M Y := by
  rw [complementLaplacian, secondOrder_add, smul_add]
  rfl

theorem complementLaplacian_smul (a : StateRing)
    (X : List (W.gaugeData.variables ι).Point → StateRing) :
    complementLaplacian W W' M (a • X) = a • complementLaplacian W W' M X := by
  rw [complementLaplacian, secondOrder_smul, smul_comm]
  rfl

theorem feynmanMaster_add (hn : n ≠ 0) (X Y : List (W.gaugeData.variables ι).Point → StateRing) :
    feynmanMaster V W (X + Y) = feynmanMaster V W X + feynmanMaster V W Y := by
  simp only [feynmanMaster, secondOrder_add, boundaryOperator_add V hn, derivation_add, smul_add]
  abel

theorem feynmanMaster_smul (a : StateRing) (X : List (W.gaugeData.variables ι).Point → StateRing) :
    feynmanMaster V W (a • X) = a • feynmanMaster V W X := by
  simp only [feynmanMaster, secondOrder_smul, StateScaling.boundaryOperator_smul, derivation_smul,
    smul_add, smul_comm a]

theorem reducedMaster_smul (a : StateRing) (X : List (W.gaugeData.variables ι).Point → StateRing) :
    reducedMaster V W W' M (a • X) = a • reducedMaster V W W' M X := by
  simp only [reducedMaster, secondOrder_smul, StateScaling.boundaryOperator_smul, derivation_smul,
    smul_add, smul_comm a]

/-- The operator is the reduced one plus the Laplacian of the complement. -/
theorem feynmanMaster_eq (X : List (W.gaugeData.variables ι).Point → StateRing) :
    feynmanMaster V W X = reducedMaster V W W' M X + complementLaplacian W W' M X := by
  rw [feynmanMaster, reducedMaster, complementLaplacian, smul_sub, secondOrder_matrix_sub,
    smul_sub]
  abel

theorem pairingMatrix_image_eq_zero (hM : IsResidualReduction W W' M) (y z : Bool × ι × W.Res)
    (h : coordinateDegree W.deg y + coordinateDegree W.deg z ≠ -1) :
    (Matrix.transpose (reductionMatrix W W' ι M) * pairingMatrix (ι := ι) n W'.deg *
      reductionMatrix W W' ι M : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ) y z = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun x' _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_eq_zero fun x _ => ?_
  simp only [Matrix.transpose_apply, reductionMatrix, Matrix.of_apply]
  by_cases hy : coordinateDegree W.deg y = coordinateDegree W'.deg x
  swap; · simp [reductionMatrix_eq_zero hM hy]
  by_cases hz : coordinateDegree W.deg z = coordinateDegree W'.deg x'
  swap; · simp [reductionMatrix_eq_zero hM hz]
  rw [pairingMatrix_eq_zero x x' (by rw [← hy, ← hz]; exact h), mul_zero, zero_mul]

theorem complementPairing_eq_zero (hM : IsResidualReduction W W' M) (y z : Bool × ι × W.Res)
    (h : coordinateDegree W.deg y + coordinateDegree W.deg z ≠ -1) :
    ((2⁻¹ : ℝ) • (pairingMatrix (ι := ι) n W.deg - Matrix.transpose (reductionMatrix W W' ι M) *
      pairingMatrix (ι := ι) n W'.deg * reductionMatrix W W' ι M)) y z = 0 := by
  rw [Matrix.smul_apply, Matrix.sub_apply, pairingMatrix_eq_zero y z h,
    pairingMatrix_image_eq_zero hM y z h]
  simp

/-- The transpose of the differential. -/
theorem differentialMatrix_transpose :
    (differentialMatrix W ι)ᵀ =
      (-1 : ℝ) ^ (n + 1) • (pairingMatrix (ι := ι) n W.deg * actionMatrix W ι) := by
  rw [differentialMatrix, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
    pairingMatrix_transpose, parityMatrix_transpose, actionMatrix_transpose,
    parityMatrix_mul_actionMatrix, Matrix.mul_assoc (actionMatrix W ι), parityMatrix_mul_self,
    Matrix.mul_one]

/-- The coefficient of the commutator of a tensor with the differential. -/
theorem commutatorMatrix_eq {d : ℤ}
    (hc : ∀ y z, coordinateDegree W.deg y + coordinateDegree W.deg z ≠ d → c y z = 0) :
    (differentialMatrix W ι)ᵀ * c + parityMatrix W ι * c * differentialMatrix W ι =
      (-1 : ℝ) ^ (n + 1) • (pairingMatrix (ι := ι) n W.deg * actionMatrix W ι * c +
        ((d.negOnePow : ℤ) : ℝ) • (c * actionMatrix W ι * pairingMatrix (ι := ι) n W.deg)) := by
  rw [differentialMatrix_transpose, differentialMatrix, Matrix.smul_mul, Matrix.mul_smul,
    parityMatrix_mul_of_degree (B := c) hc, Matrix.smul_mul, ← smul_add]
  refine congrArg _ (congrArg (_ + ·) (congrArg _ ?_))
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc c (parityMatrix W ι), parityMatrix_mul_self, Matrix.mul_one]

/-- Sign factors of the constants. -/
theorem constant_mul_sign (a : ℂ) :
    constantCoefficient ((-1) ^ (n + 1) * a) 1 * algebraMap ℝ StateRing ((-1 : ℝ) ^ (n + 1)) =
      constantCoefficient a 1 := by
  have h : algebraMap ℝ StateRing ((-1 : ℝ) ^ (n + 1)) =
      constantCoefficient ((-1 : ℂ) ^ (n + 1)) 0 := by
    rw [algebraMap_eq_constantCoefficient]
    push_cast
    rfl
  rw [h, constantCoefficient_mul, add_zero, mul_right_comm, ← mul_pow, neg_one_mul, neg_neg,
    one_pow, one_mul]

/-- **A contraction past the operator leaves the Laplacian of the complement.** -/
theorem scaledContraction_feynmanMaster (hn : n ≠ 0)
    (hc : IsHomotopyTensor W W' M c)
    (hX : X ∈ formalFunctionals (W.gaugeData.variables ι) StateRing) :
    scaledContraction c (feynmanMaster V W X) + complementLaplacian W W' M X =
      feynmanMaster V W (scaledContraction c X) := by
  rw [scaledContraction, scaledContraction, feynmanMaster_smul]
  set Q := pairingMatrix (ι := ι) n W.deg
  set Qm := Matrix.transpose (reductionMatrix W W' ι M) * pairingMatrix (ι := ι) n W'.deg *
    reductionMatrix W W' ι M
  have hh := hc.homogeneous
  have hQ : ∀ y z, coordinateDegree W.deg y + coordinateDegree W.deg z ≠ -1 →
      ((2⁻¹ : ℝ) • Q) y z = 0 := fun y z h => by
    rw [Matrix.smul_apply, show Q y z = 0 from pairingMatrix_eq_zero y z h, smul_zero]
  have h1 : secondOrder c (secondOrder ((2⁻¹ : ℝ) • Q) X) =
      secondOrder ((2⁻¹ : ℝ) • Q) (secondOrder c X) := by
    rw [secondOrder_comm hX hh hQ, koszulSign_zero_right, one_smul]
  have h2 := boundaryOperator_secondOrder V hn hX hh
  rw [koszulSign_zero_right, one_smul] at h2
  have h3 := secondOrder_derivation odd_neg_one hasMatrix_residualDifferential hX hh
  rw [koszulSign_zero_right, one_smul, commutatorMatrix_eq hh, Int.negOnePow_zero, Units.val_one,
    Int.cast_one, one_smul, show Q * actionMatrix W ι * c + c * actionMatrix W ι * Q = Q - Qm from
      hc.homotopy, secondOrder_matrix_smul] at h3
  rw [feynmanMaster, secondOrder_add, secondOrder_add, secondOrder_smul, secondOrder_smul, h1, ← h2,
    h3, complementLaplacian, secondOrder_matrix_smul (2⁻¹ : ℝ) (F := X), feynmanMaster]
  simp only [smul_add, smul_smul]
  have hk : constantCoefficient (Complex.I / 2) 1 *
      constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 *
        algebraMap ℝ StateRing ((-1 : ℝ) ^ (n + 1)) =
      -(constantCoefficient 1 2 * algebraMap ℝ StateRing (2⁻¹ : ℝ)) := by
    rw [mul_assoc, constant_mul_sign]
    rw [algebraMap_eq_constantCoefficient, constantCoefficient_mul, constantCoefficient_mul, show
      -constantCoefficient
      ((1 : ℂ) * ((2⁻¹ : ℝ) : ℂ)) (2 + 0) = constantCoefficient (-((1 : ℂ) * ((2⁻¹ : ℝ) : ℂ)))
        (2 + 0) by simp [constantCoefficient, hbarMonomial]]
    refine congrArg₂ constantCoefficient ?_ (by norm_num)
    push_cast
    linear_combination (1 / 2 : ℂ) * Complex.I_mul_I
  rw [← mul_assoc (constantCoefficient (Complex.I / 2) 1), hk, neg_smul]
  abel

/-- **An exact contraction is a commutator with the reduced operator.** -/
theorem scaledContraction_sub_eq (hn : n ≠ 0) (hM : IsResidualReduction W W' M)
    (h₀ : IsHomotopyTensor W W' M c₀) (h₁ : IsHomotopyTensor W W' M c₁)
    (hX : X ∈ formalFunctionals (W.gaugeData.variables ι) StateRing) :
    scaledContraction (c₁ - c₀) X = algebraMap ℝ StateRing (2⁻¹ : ℝ) •
      (secondOrder (c₀ * pairingMatrix (ι := ι) n W.deg * (c₁ - c₀)) (reducedMaster V W W' M X) +
        reducedMaster V W W' M
          (secondOrder (c₀ * pairingMatrix (ι := ι) n W.deg * (c₁ - c₀)) X)) := by
  set k := c₀ * pairingMatrix (ι := ι) n W.deg * (c₁ - c₀)
  have hk : ∀ y z, coordinateDegree W.deg y + coordinateDegree W.deg z ≠ 1 → k y z = 0 := by
    intro y z h
    simp only [k, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases ha : coordinateDegree W.deg y + coordinateDegree W.deg b = 0
    swap; · simp [h₀.homogeneous y b ha]
    by_cases hb : coordinateDegree W.deg a + coordinateDegree W.deg z = 0
    swap; · simp [h₀.homogeneous a z hb, h₁.homogeneous a z hb]
    rw [pairingMatrix_eq_zero b a (by omega), mul_zero, zero_mul]
  have hQm : ∀ y z, coordinateDegree W.deg y + coordinateDegree W.deg z ≠ -1 →
      ((2⁻¹ : ℝ) • (Matrix.transpose (reductionMatrix W W' ι M) * pairingMatrix (ι := ι) n W'.deg *
        reductionMatrix W W' ι M)) y z = 0 := fun y z h => by
    rw [Matrix.smul_apply, pairingMatrix_image_eq_zero hM y z h, smul_zero]
  have hneg : koszulSign StateRing (-1) (1 : ℤ) = -1 := by simp [koszulSign]
  have h1 := secondOrder_comm hX hk hQm
  rw [hneg] at h1
  have h2 := boundaryOperator_secondOrder V hn hX hk
  rw [hneg] at h2
  have h3 := secondOrder_derivation odd_neg_one hasMatrix_residualDifferential hX hk
  rw [hneg, commutatorMatrix_eq hk, Int.negOnePow_one, Units.val_neg, Units.val_one, Int.cast_neg,
    Int.cast_one, neg_one_smul, ← sub_eq_add_neg, h₀.sub_eq h₁, secondOrder_matrix_smul] at h3
  rw [scaledContraction, reducedMaster, reducedMaster, secondOrder_add, secondOrder_add,
    secondOrder_smul, secondOrder_smul, h1, h2, h3]
  simp only [neg_one_smul, smul_add, smul_neg, smul_smul]
  have hc : algebraMap ℝ StateRing (2⁻¹ : ℝ) * constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 *
      algebraMap ℝ StateRing ((-1 : ℝ) ^ (n + 1)) = constantCoefficient (Complex.I / 2) 1 := by
    rw [mul_assoc, constant_mul_sign]
    rw [algebraMap_eq_constantCoefficient, constantCoefficient_mul, zero_add]
    refine congrArg (constantCoefficient · 1) ?_
    push_cast
    ring
  rw [← mul_assoc (algebraMap ℝ StateRing (2⁻¹ : ℝ)), hc]
  abel

/-- A contraction commutes with the Laplacian of the complement. -/
theorem scaledContraction_complementLaplacian (hM : IsResidualReduction W W' M)
    (hc : ∀ y z, coordinateDegree W.deg y + coordinateDegree W.deg z ≠ 0 → c y z = 0)
    (hX : X ∈ formalFunctionals (W.gaugeData.variables ι) StateRing) :
    scaledContraction c (complementLaplacian W W' M X) =
      complementLaplacian W W' M (scaledContraction c X) := by
  rw [scaledContraction, scaledContraction, complementLaplacian_smul, complementLaplacian,
    complementLaplacian, secondOrder_smul,
    secondOrder_comm hX hc (complementPairing_eq_zero hM), koszulSign_zero_right, one_smul]

/-- A power of a contraction past the operator. -/
theorem iterate_scaledContraction_feynmanMaster (hn : n ≠ 0) (hM : IsResidualReduction W W' M)
    (hc : IsHomotopyTensor W W' M c)
    (hX : X ∈ formalFunctionals (W.gaugeData.variables ι) StateRing) (j : ℕ) :
    (scaledContraction c)^[j + 1] (feynmanMaster V W X) +
        ((j + 1 : ℕ) : StateRing) • complementLaplacian W W' M ((scaledContraction c)^[j] X) =
      feynmanMaster V W ((scaledContraction c)^[j + 1] X) := by
  induction j with
  | zero =>
    simpa using scaledContraction_feynmanMaster hn hc hX
  | succ j ih =>
    rw [Function.iterate_succ_apply' (n := j + 1), Function.iterate_succ_apply' (n := j + 1),
      ← scaledContraction_feynmanMaster hn hc (iterate_scaledContraction_mem hX (j + 1)), ← ih,
      scaledContraction_add, scaledContraction_smul,
      scaledContraction_complementLaplacian hM hc.homogeneous (iterate_scaledContraction_mem hX j),
      ← Function.iterate_succ_apply' (scaledContraction c) j, add_assoc]
    push_cast
    simp only [add_smul, one_smul, two_smul, Nat.succ_eq_add_one, add_assoc]

theorem contractionSum_zero (X : List (W.gaugeData.variables ι).Point → StateRing) :
    contractionSum c₁ c₀ 0 X = X :=
  rfl

theorem contractionSum_succ (j : ℕ) (X : List (W.gaugeData.variables ι).Point → StateRing) :
    contractionSum c₁ c₀ (j + 1) X =
      scaledContraction c₁ (contractionSum c₁ c₀ j X) + (scaledContraction c₀)^[j + 1] X :=
  rfl

/-- The operator of the mean vanishes but for the Laplacian of the complement. -/
theorem contractionSum_feynmanMaster (hn : n ≠ 0) (hM : IsResidualReduction W W' M)
    (h₀ : IsHomotopyTensor W W' M c₀) (h₁ : IsHomotopyTensor W W' M c₁)
    (hX : X ∈ formalFunctionals (W.gaugeData.variables ι) StateRing) (j : ℕ) :
    contractionSum c₁ c₀ (j + 1) (feynmanMaster V W X) +
        ((j + 2 : ℕ) : StateRing) • complementLaplacian W W' M (contractionSum c₁ c₀ j X) =
      feynmanMaster V W (contractionSum c₁ c₀ (j + 1) X) := by
  induction j with
  | zero =>
    simp only [contractionSum_succ, contractionSum_zero, Function.iterate_one, feynmanMaster_add hn,
      ← scaledContraction_feynmanMaster hn h₁ hX, ← scaledContraction_feynmanMaster hn h₀ hX,
      zero_add, Nat.cast_ofNat, two_smul]
    abel
  | succ j ih =>
    rw [contractionSum_succ (j + 1), contractionSum_succ (j + 1) (X := X), feynmanMaster_add hn,
      ← scaledContraction_feynmanMaster hn h₁ (contractionSum_mem hX (j + 1)), ← ih,
      ← iterate_scaledContraction_feynmanMaster hn hM h₀ hX, scaledContraction_add,
      scaledContraction_smul,
      scaledContraction_complementLaplacian hM h₁.homogeneous (contractionSum_mem hX j),
      contractionSum_succ j (X := X), complementLaplacian_add, smul_add]
    push_cast
    simp only [add_smul, one_smul, two_smul]
    abel

/-- A contraction commutes with finite sums. -/
theorem scaledContraction_sum {α : Type*} (s : Finset α)
    (f : α → List (W.gaugeData.variables ι).Point → StateRing) :
    scaledContraction c (∑ a ∈ s, f a) = ∑ a ∈ s, scaledContraction c (f a) := by
  induction s using Finset.cons_induction with
  | empty =>
    have h := scaledContraction_smul (c := c) (0 : StateRing)
      (0 : List (W.gaugeData.variables ι).Point → StateRing)
    rwa [zero_smul, zero_smul] at h
  | cons a s ha ih => rw [Finset.sum_cons, scaledContraction_add, ih, Finset.sum_cons]

/-- A difference of two contractions, applied to the sum. -/
theorem scaledContraction_sub_contractionSum
    (h₀ : IsHomotopyTensor W W' M c₀) (h₁ : IsHomotopyTensor W W' M c₁)
    (hX : X ∈ formalFunctionals (W.gaugeData.variables ι) StateRing) (j : ℕ) :
    scaledContraction (c₁ - c₀) (contractionSum c₁ c₀ j X) =
      (scaledContraction c₁)^[j + 1] X - (scaledContraction c₀)^[j + 1] X := by
  have hsub : ∀ Y, scaledContraction (c₁ - c₀) Y =
      scaledContraction c₁ Y - scaledContraction c₀ Y := fun Y => by
    rw [scaledContraction, secondOrder_matrix_sub, smul_sub]
    rfl
  have hb : ∀ y z, coordinateDegree W.deg y + coordinateDegree W.deg z ≠ 0 →
      (c₁ - c₀) y z = 0 := fun y z h => by
    rw [Matrix.sub_apply, h₀.homogeneous y z h, h₁.homogeneous y z h, sub_zero]
  induction j with
  | zero => rw [contractionSum_zero, hsub, Function.iterate_one, Function.iterate_one]
  | succ j ih =>
    have hcomm : scaledContraction (c₁ - c₀) (scaledContraction c₁ (contractionSum c₁ c₀ j X)) =
        scaledContraction c₁ (scaledContraction (c₁ - c₀) (contractionSum c₁ c₀ j X)) := by
      simp only [scaledContraction, secondOrder_smul,
        secondOrder_comm (contractionSum_mem hX j) hb h₁.homogeneous, koszulSign_zero_right,
        one_smul]
    have hlin : ∀ Y Z, scaledContraction c₁ (Y - Z) =
        scaledContraction c₁ Y - scaledContraction c₁ Z := fun Y Z => by
      rw [eq_sub_iff_add_eq, ← scaledContraction_add, sub_add_cancel]
    rw [contractionSum_succ, scaledContraction_add, hcomm, ih, hlin, hsub,
      Function.iterate_succ_apply' (scaledContraction c₁) (j + 1),
      Function.iterate_succ_apply' (scaledContraction c₀) (j + 1)]
    abel

/-- The mean satisfies the reduced equation up to its last term. -/
theorem reducedMaster_contractionMean (hn : n ≠ 0) (hM : IsResidualReduction W W' M)
    (h₀ : IsHomotopyTensor W W' M c₀) (h₁ : IsHomotopyTensor W W' M c₁)
    (hX : X ∈ formalFunctionals (W.gaugeData.variables ι) StateRing)
    (hF : feynmanMaster V W X = 0) (N : ℕ) :
    reducedMaster V W W' M (contractionMean c₁ c₀ (N + 1) X) +
        algebraMap ℝ StateRing (((N + 1).factorial : ℝ)⁻¹) •
          complementLaplacian W W' M (contractionSum c₁ c₀ N X) = 0 := by
  have hz : ∀ j, contractionSum c₁ c₀ j (0 : List (W.gaugeData.variables ι).Point → StateRing) =
      0 := by
    have hT : ∀ c, scaledContraction c (0 : List (W.gaugeData.variables ι).Point → StateRing) = 0 :=
      fun c => by
        have h := scaledContraction_smul (c := c) (0 : StateRing)
          (0 : List (W.gaugeData.variables ι).Point → StateRing)
        rwa [zero_smul, zero_smul] at h
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [contractionSum_succ, ih, hT, Function.iterate_fixed (hT c₀), add_zero]
  induction N with
  | zero =>
    simp only [zero_add, contractionMean, Finset.sum_range_one, Nat.factorial_one, Nat.cast_one,
      inv_one, map_one, one_smul, contractionSum_zero, ← feynmanMaster_eq, hF]
  | succ N ih =>
    have hstep := contractionSum_feynmanMaster (V := V) hn hM h₀ h₁ hX N
    rw [hF, hz, zero_add, feynmanMaster_eq (W' := W') (M := M)] at hstep
    have hadd : ∀ Y Z, reducedMaster V W W' M (Y + Z) =
        reducedMaster V W W' M Y + reducedMaster V W W' M Z := fun Y Z => by
      have h := feynmanMaster_add (V := V) hn Y Z
      simp only [feynmanMaster_eq (W' := W') (M := M), complementLaplacian_add] at h
      rw [← add_left_inj (complementLaplacian W W' M Y + complementLaplacian W W' M Z), h]
      abel
    rw [contractionMean, Finset.sum_range_succ, ← contractionMean, hadd, reducedMaster_smul,
      eq_neg_of_add_eq_zero_left ih, add_assoc, ← smul_add, ← hstep, smul_smul,
      show algebraMap ℝ StateRing (((N + 1 + 1).factorial : ℝ)⁻¹) * ((N + 2 : ℕ) : StateRing) =
        algebraMap ℝ StateRing (((N + 1).factorial : ℝ)⁻¹) by
        rw [← map_natCast (algebraMap ℝ StateRing), ← map_mul]
        refine congrArg _ ?_
        rw [Nat.factorial_succ (N + 1)]
        push_cast
        field_simp
        ring,
      neg_add_cancel]

/-- **The difference of two truncated exponentials of a solution.** -/
theorem contractionExp_sub_eq (hn : n ≠ 0) (hM : IsResidualReduction W W' M)
    (h₀ : IsHomotopyTensor W W' M c₀) (h₁ : IsHomotopyTensor W W' M c₁)
    (hX : X ∈ formalFunctionals (W.gaugeData.variables ι) StateRing)
    (hF : feynmanMaster V W X = 0) (N : ℕ) :
    contractionExp c₁ (N + 2) X - contractionExp c₀ (N + 2) X =
      algebraMap ℝ StateRing (2⁻¹ : ℝ) •
        (reducedMaster V W W' M (secondOrder (c₀ * pairingMatrix (ι := ι) n W.deg * (c₁ - c₀))
            (contractionMean c₁ c₀ (N + 1) X)) -
          algebraMap ℝ StateRing (((N + 1).factorial : ℝ)⁻¹) •
            secondOrder (c₀ * pairingMatrix (ι := ι) n W.deg * (c₁ - c₀))
              (complementLaplacian W W' M (contractionSum c₁ c₀ N X))) := by
  have hl : contractionExp c₁ (N + 2) X - contractionExp c₀ (N + 2) X =
      scaledContraction (c₁ - c₀) (contractionMean c₁ c₀ (N + 1) X) := by
    simp only [contractionMean, scaledContraction_sum, scaledContraction_smul]
    rw [contractionExp, contractionExp,
      Finset.sum_range_succ' (fun j => algebraMap ℝ StateRing ((j.factorial : ℝ)⁻¹) •
        (scaledContraction c₁)^[j] X) (N + 1),
      Finset.sum_range_succ' (fun j => algebraMap ℝ StateRing ((j.factorial : ℝ)⁻¹) •
        (scaledContraction c₀)^[j] X) (N + 1)]
    simp only [scaledContraction_sub_contractionSum h₀ h₁ hX, smul_sub, Finset.sum_sub_distrib,
      Function.iterate_zero, id]
    abel
  rw [hl, scaledContraction_sub_eq (V := V) hn hM h₀ h₁ (contractionMean_mem hX _),
    eq_neg_of_add_eq_zero_left (reducedMaster_contractionMean hn hM h₀ h₁ hX hF N)]
  refine congrArg _ ?_
  rw [show ∀ Y, secondOrder (c₀ * pairingMatrix (ι := ι) n W.deg * (c₁ - c₀)) (-Y) =
      -secondOrder (c₀ * pairingMatrix (ι := ι) n W.deg * (c₁ - c₀)) Y from fun Y => by
    rw [← neg_one_smul StateRing Y, secondOrder_smul, neg_one_smul], secondOrder_smul]
  abel

end QuantisationTheory.BVBFV
