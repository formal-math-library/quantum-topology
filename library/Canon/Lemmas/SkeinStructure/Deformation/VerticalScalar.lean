/-
The eigenvalue of a vertical ray element in finite rank.
-/
import Canon.EllipticHall.MacdonaldRepresentation
import Canon.Lemmas.DAHA.TypeA.Stable.RowSums
import Canon.Lemmas.DAHA.TypeA.Stable.StableValues
import Canon.Lemmas.SkeinStructure.Deformation.RayElement
import Canon.Lemmas.SkeinStructure.Interface.HallRepresentation
import Mathlib.Algebra.Field.GeomSum

/-!
# Vertical eigenvalues in rank `N`

The power sum `∑ Y_j ^ k` with the factor `(r v^n)^k / (r^(-|k|) - r^|k|)` has on the Macdonald
polynomial of `μ` the eigenvalue of `u_(0,k)` plus a multiple of `1 - t^(k N)`, free of `μ`, so at
`t^N = 1` it is that eigenvalue.

## Main results

* `SkeinStructure.Deformation.smul_spectralEval_powerSumVars`: the comparison.
-/

noncomputable section

namespace SkeinStructure.Deformation

open DAHA.TypeA EllipticHall.HallAlgebra

variable {K : Type*} [Field K] {n : ℕ}

/-- The spectral value of a power sum. -/
theorem spectralEval_powerSumVars (q v : Kˣ) (μ : ℕ → ℕ) (k : ℤ) :
    spectralEval q v μ (powerSumVars K n k) = ∑ j ∈ Finset.range (n + 1),
      ((q ^ (-((μ j : ℤ) * k)) * v ^ ((2 * (j : ℤ) - n) * k) : Kˣ) : K) := by
  rw [powerSumVars, map_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [spectralEval_mon]
  simp [spectralScalar, rhoScalar, eps, Pi.single_apply, mul_ite]

/-- **The eigenvalue of a vertical element** is that of `u_(0,k)` plus a term that vanishes at
`t^N = 1`. -/
theorem smul_spectralEval_powerSumVars (r v : Kˣ) {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n + 1)
    {k : ℤ} (hq : (r ^ 2) ^ k ≠ 1) (ht : (v ^ 2) ^ k ≠ 1) :
    ((r ^ k * v ^ ((n : ℤ) * k) : Kˣ) : K) /
          (((r ^ (-(k.natAbs : ℤ)) : Kˣ) : K) - ((r ^ (k.natAbs : ℤ) : Kˣ) : K)) *
        spectralEval (r ^ 2) v μ.rowLen (powerSumVars K n k) =
      verticalEigenvalue ((r : K) ^ 2) ((v : K) ^ 2) μ k +
        (k.sign : K) / ((((r ^ 2) ^ (-k) : Kˣ) : K) - 1) *
          ((1 - (((v ^ 2) ^ ((n + 1 : ℤ) * k) : Kˣ) : K)) /
            (1 - (((v ^ 2) ^ k : Kˣ) : K))) := by
  set Q : K := (((r ^ 2) ^ (-k) : Kˣ) : K) with hQ
  set T : K := (((v ^ 2) ^ k : Kˣ) : K) with hT
  have hQ1 : Q - 1 ≠ 0 := sub_ne_zero.2 fun e => hq (by
    rw [← inv_inv ((r ^ 2) ^ k), ← zpow_neg, show (r ^ 2) ^ (-k) = 1 from Units.ext e, inv_one])
  have hT1 : T ≠ 1 := fun e => ht (Units.ext e)
  set A : K := ((r ^ k : Kˣ) : K) with hA
  have hA0 : A ≠ 0 := Units.ne_zero _
  have hTN : (((v ^ 2) ^ ((n + 1 : ℤ) * k) : Kˣ) : K) = T ^ (n + 1) := by
    rw [hT, ← Units.val_pow_eq_pow_val, ← zpow_natCast ((v ^ 2) ^ k), ← zpow_mul, mul_comm]
    push_cast
    rfl
  have hQA : Q * A ^ 2 = 1 := by
    rw [hQ, hA, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast r, ← zpow_natCast,
      ← zpow_mul, ← zpow_mul, ← zpow_add, show ((2 : ℕ) : ℤ) * -k + k * ((2 : ℕ) : ℤ) = 0 by ring,
      zpow_zero, Units.val_one]
  have hk0 : k ≠ 0 := fun e => hq (by rw [e, zpow_zero])
  have hD : A / (((r ^ (-(k.natAbs : ℤ)) : Kˣ) : K) - ((r ^ (k.natAbs : ℤ) : Kˣ) : K)) =
      (k.sign : K) / (Q - 1) := by
    have e : Q - 1 = (A⁻¹ - A) / A := by
      field_simp
      linear_combination hQA
    have hne : A⁻¹ - A ≠ 0 := fun h => hQ1 (by rw [e, h, zero_div])
    rcases hk0.lt_or_gt with h | h
    · rw [show (k.natAbs : ℤ) = -k by omega, neg_neg, zpow_neg, Units.val_inv_eq_inv_val,
        Int.sign_eq_neg_one_of_neg h, ← hA, e, show A - A⁻¹ = -(A⁻¹ - A) by ring, Int.cast_neg,
        Int.cast_one]
      field_simp
    · rw [show (k.natAbs : ℤ) = k by omega, zpow_neg, Units.val_inv_eq_inv_val,
        Int.sign_eq_one_of_pos h, ← hA, e, Int.cast_one]
      field_simp
  have hval :
      ((v ^ ((n : ℤ) * k) : Kˣ) : K) * spectralEval (r ^ 2) v μ.rowLen (powerSumVars K n k) =
      ∑ j ∈ Finset.range (n + 1), Q ^ μ.rowLen j * T ^ j := by
    rw [spectralEval_powerSumVars, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hQ, hT, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
    congr 1
    simp only [← zpow_natCast, ← zpow_mul]
    rw [mul_comm (v ^ _), mul_assoc, ← zpow_add]
    congr 2 <;> push_cast <;> ring
  have hgeom : ∀ m : ℕ, Q ^ m = 1 + (Q - 1) * ∑ l ∈ Finset.range m, Q ^ l := fun m => by
    rw [mul_comm, geom_sum_mul]
    ring
  have hcells : verticalEigenvalue ((r : K) ^ 2) ((v : K) ^ 2) μ k = (k.sign : K) *
      ∑ j ∈ Finset.range (n + 1), (∑ l ∈ Finset.range (μ.rowLen j), Q ^ l) * T ^ j := by
    rw [verticalEigenvalue_eq, YoungDiagram.sum_cells _ hμ]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hQ, hT, mul_zpow, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val,
      Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, inv_pow, inv_zpow, ← zpow_neg]
    congr 1
    · rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast (((r : K) ^ 2) ^ (-k)), ← zpow_mul]
      congr 1
      ring
    · rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast (((v : K) ^ 2) ^ k), ← zpow_mul, mul_comm]
  have hgeomT : (1 - T ^ (n + 1)) / (1 - T) = ∑ j ∈ Finset.range (n + 1), T ^ j := by
    rw [geom_sum_eq hT1, ← neg_div_neg_eq, neg_sub, neg_sub]
  rw [Units.val_mul, div_mul_eq_mul_div, mul_assoc, hval, ← div_mul_eq_mul_div, ← hA, hD, hcells,
    hTN, hgeomT, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hgeom (μ.rowLen j)]
  field_simp
  ring

end SkeinStructure.Deformation

end
