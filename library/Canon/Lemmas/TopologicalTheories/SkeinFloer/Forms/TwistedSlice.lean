/-
The slice of the twisted character variety.
-/
import Canon.TopologicalTheories.SkeinFloer.TwistedSurface
import Mathlib.Tactic.LinearCombination

/-!
# The last pair of the twisted character variety

For a product of commutators `C` in the domain of the slice the pair `(A, B)` of the slice has
determinants one and commutator `-C⁻¹`, and depends analytically on `C`.

## Main results

* `FarTopology.SkeinFloer.det_sliceFst`, `FarTopology.SkeinFloer.det_sliceSnd`
* `FarTopology.SkeinFloer.prod_commutatorLetters_slice`
* `FarTopology.SkeinFloer.analyticAt_slice`
-/

open Matrix

namespace FarTopology.SkeinFloer

variable {C : Matrix (Fin 2) (Fin 2) ℂ}

/-- The square of `z ^ (-1/2)` is the inverse of `z`. -/
theorem cpow_neg_half_sq {z : ℂ} (hz : z ≠ 0) :
    (z ^ (-(1 / 2) : ℂ)) ^ 2 * z = 1 := by
  rw [← Complex.cpow_nat_mul, show ((2 : ℕ) : ℂ) * (-(1 / 2)) = -1 by norm_num,
    Complex.cpow_neg_one, inv_mul_cancel₀ hz]

/-- The identity is in the domain of the slice. -/
theorem one_mem_sliceDomain : (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ sliceDomain := by
  have h0 : torusTarget (1 : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by simp [torusTarget]
  have h1 : sliceSlope (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by simp [sliceSlope, h0]
  have h2 : sliceFactor (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by simp [sliceFactor, h1]
  have h3 : sliceIntertwiner (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      !![2 * Complex.I, 0; 0, -(2 * Complex.I)] := by
    simp [sliceIntertwiner, sliceSnd, h0, h1, h2, pairFst, pairSnd, two_mul, add_comm]
  refine ⟨?_, ?_, ?_⟩
  · simp [h0]
  · simp [h1]
  · rw [h3]
    simp [Matrix.det_fin_two]

/-- The factor of the slice normalises the second matrix. -/
theorem sliceFactor_sq (hC : C ∈ sliceDomain) :
    sliceFactor C ^ 2 * (1 + sliceSlope C ^ 2) = 1 :=
  cpow_neg_half_sq fun h => by simpa [h] using hC.2.1

/-- The second matrix of the slice has determinant one. -/
theorem det_sliceSnd (hC : C ∈ sliceDomain) : (sliceSnd C).det = 1 := by
  simp only [sliceSnd, pairSnd, Matrix.det_fin_two, Matrix.smul_apply, Matrix.add_apply,
    smul_eq_mul]
  simp
  linear_combination sliceFactor_sq hC

/-- The first matrix of the slice has determinant one. -/
theorem det_sliceFst (hC : C ∈ sliceDomain) : (sliceFst C).det = 1 := by
  rw [sliceFst, Matrix.det_smul, Fintype.card_fin]
  exact cpow_neg_half_sq fun h => by simpa [h] using hC.2.2

/-- A traceless two by two matrix squares to minus its determinant. -/
theorem mul_self_of_trace_eq_zero {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X.trace = 0) :
    X * X = -X.det • 1 := by
  rw [Matrix.trace_fin_two] at hX
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.det_fin_two] <;>
    first
      | linear_combination (X 0 0) * hX
      | linear_combination (X 0 1) * hX
      | linear_combination (X 1 0) * hX
      | linear_combination (X 1 1) * hX

/-- The intertwiner of the slice conjugates `B` to `-C⁻¹ B`. -/
theorem mul_sliceIntertwiner (hdet : C.det = 1) (hC : C ∈ sliceDomain) :
    torusTarget C * sliceSnd C * sliceIntertwiner C = sliceIntertwiner C * sliceSnd C := by
  have hD : (torusTarget C).det = 1 := by
    simp [torusTarget, Matrix.det_neg, Matrix.det_adjugate, hdet]
  simp only [sliceIntertwiner]
  set D := torusTarget C with hDdef
  set r := sliceSlope C with hr
  set c := sliceFactor C with hc
  set P := -(pairFst * pairSnd)
  have hcr : c ^ 2 * (1 + r ^ 2) = 1 := sliceFactor_sq hC
  have hrD : r * (2 - D.trace) = D 1 0 - D 0 1 := div_mul_cancel₀ _ hC.1
  set X := D * sliceSnd C - (c * r) • 1 with hX
  set Y := c • pairSnd with hY
  have hB : sliceSnd C = (c * r) • 1 + Y := by
    simp [sliceSnd, hY, smul_add, smul_smul, ← hr, ← hc]
  have hX0 : X.trace = 0 := by
    rw [Matrix.trace_fin_two] at hrD ⊢
    simp [hX, hB, hY, pairSnd, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination -c * hrD
  have hXd : X.det = c ^ 2 := by
    rw [Matrix.trace_fin_two] at hX0
    have h1 : (D * sliceSnd C).det = 1 := by rw [Matrix.det_mul, hD, det_sliceSnd hC, one_mul]
    rw [hX] at hX0 ⊢
    generalize D * sliceSnd C = Z at h1 hX0 ⊢
    simp [Matrix.det_fin_two] at hX0 h1 ⊢
    linear_combination h1 - c * r * hX0 - hcr
  have hXX : X * X = -c ^ 2 • 1 := by rw [mul_self_of_trace_eq_zero hX0, hXd]
  have hYY : Y * Y = -c ^ 2 • 1 := by
    rw [mul_self_of_trace_eq_zero (by simp [hY, pairSnd, Matrix.trace_fin_two])]
    congr 1
    simp [hY, pairSnd, Matrix.det_fin_two]
    ring
  rw [show D * sliceSnd C = (c * r) • 1 + X by rw [hX, add_sub_cancel], hB]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, ← mul_assoc, hXX]
  rw [mul_assoc P Y Y, hYY]
  simp only [mul_smul_comm, mul_one]
  module

/-- **The slice identity:** the last pair has commutator `-C⁻¹`. -/
theorem prod_commutatorLetters_slice (hdet : C.det = 1) (hC : C ∈ sliceDomain) :
    (commutatorLetters (sliceFst C) (sliceSnd C)).prod = torusTarget C := by
  simp only [commutatorLetters, List.prod_cons, List.prod_nil, mul_one]
  have h : sliceFst C * sliceSnd C = torusTarget C * sliceSnd C * sliceFst C := by
    simp only [sliceFst, smul_mul_assoc, mul_smul_comm, mul_sliceIntertwiner hdet hC]
  calc sliceFst C * (sliceSnd C * ((sliceFst C).adjugate * (sliceSnd C).adjugate))
      = sliceFst C * sliceSnd C * (sliceFst C).adjugate * (sliceSnd C).adjugate := by
        simp only [mul_assoc]
    _ = torusTarget C * (sliceSnd C * (sliceFst C * (sliceFst C).adjugate) *
          (sliceSnd C).adjugate) := by
        rw [h]
        simp only [mul_assoc]
    _ = torusTarget C := by
        simp [Matrix.mul_adjugate, det_sliceFst hC, det_sliceSnd hC]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E}

/-- The entries of the last pair depend analytically on an analytic product. -/
theorem analyticAt_slice {f : E → Matrix (Fin 2) (Fin 2) ℂ}
    (hf : ∀ i j, AnalyticAt ℂ (fun y => f y i j) x) (hC : f x ∈ sliceDomain) (i j : Fin 2) :
    AnalyticAt ℂ (fun y => sliceFst (f y) i j) x ∧
      AnalyticAt ℂ (fun y => sliceSnd (f y) i j) x := by
  have hadj : ∀ i j, AnalyticAt ℂ (fun y => torusTarget (f y) i j) x := fun i j => by
    fin_cases i <;> fin_cases j <;> simp [torusTarget, Matrix.adjugate_fin_two] <;>
      first | exact hf _ _ | exact (hf _ _).neg
  have hr : AnalyticAt ℂ (fun y => sliceSlope (f y)) x := by
    simp only [sliceSlope, Matrix.trace_fin_two]
    exact ((hadj 1 0).sub (hadj 0 1)).div (analyticAt_const.sub ((hadj 0 0).add (hadj 1 1)))
      (by simpa [Matrix.trace_fin_two] using hC.1)
  have hc : AnalyticAt ℂ (fun y => sliceFactor (f y)) x :=
    (analyticAt_const.add (hr.pow 2)).cpow analyticAt_const (Or.inl hC.2.1)
  have hB : ∀ i j, AnalyticAt ℂ (fun y => sliceSnd (f y) i j) x := fun i j => by
    simp only [sliceSnd, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    exact hc.mul ((hr.mul analyticAt_const).add analyticAt_const)
  have hDB : ∀ i j, AnalyticAt ℂ (fun y => (torusTarget (f y) * sliceSnd (f y)) i j) x := by
    intro i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    exact ((hadj i 0).mul (hB 0 j)).add ((hadj i 1).mul (hB 1 j))
  have hM : ∀ i j, AnalyticAt ℂ (fun y => sliceIntertwiner (f y) i j) x := by
    intro i j
    simp only [sliceIntertwiner, Matrix.mul_apply (N := -(pairFst * pairSnd)),
      Matrix.mul_apply (M := -(pairFst * pairSnd)), Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two]
    exact ((((hDB i 0).sub ((hc.mul hr).mul analyticAt_const)).mul analyticAt_const).add
      (((hDB i 1).sub ((hc.mul hr).mul analyticAt_const)).mul analyticAt_const)).add
        ((analyticAt_const.mul (hc.mul analyticAt_const)).add
          (analyticAt_const.mul (hc.mul analyticAt_const)))
  refine ⟨?_, hB i j⟩
  have hdetM : AnalyticAt ℂ (fun y => (sliceIntertwiner (f y)).det) x := by
    simp only [Matrix.det_fin_two]
    exact ((hM 0 0).mul (hM 1 1)).sub ((hM 0 1).mul (hM 1 0))
  exact (hdetM.cpow analyticAt_const (Or.inl hC.2.2)).mul (hM i j)

end FarTopology.SkeinFloer
