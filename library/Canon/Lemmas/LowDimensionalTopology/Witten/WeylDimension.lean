/-
Weyl's dimension formula for the characters of a Cartan datum.
-/
import Canon.Lemmas.RootSystem.WeylDimensionFormula
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Weyl's dimension formula

The sum of the coefficients of the Weyl character of `x` is the product over the positive roots
of `(β, x + ρ) / (β, ρ)`, the limit at `q = 1` of the formula for the quantum dimension.

## Main results

* `LowDimensionalTopology.Witten.sum_coeff_weylCharacter_mul_prod_form`
-/

open Filter Topology QuantumGroup

noncomputable section

namespace LowDimensionalTopology.Witten

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- The quotient `(exp (a t) - exp (-a t)) / t` tends to `2 a` at `0`. -/
theorem tendsto_expUnit_zpow_sub_div (a : ℤ) :
    Tendsto (fun t : ℝ => (((Units.mk0 (Real.exp t) (Real.exp_ne_zero t)) ^ a : ℝˣ) : ℝ) / t -
      (((Units.mk0 (Real.exp t) (Real.exp_ne_zero t)) ^ (-a) : ℝˣ) : ℝ) / t)
      (𝓝[≠] 0) (𝓝 (2 * (a : ℝ))) := by
  have h : HasDerivAt (fun t : ℝ => Real.exp ((a : ℝ) * t) - Real.exp (-(a : ℝ) * t))
      (2 * (a : ℝ)) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).const_mul (a : ℝ)).exp
    have h2 := ((hasDerivAt_id (0 : ℝ)).const_mul (-(a : ℝ))).exp
    exact (h1.sub h2).congr_deriv (by simp; ring)
  refine h.tendsto_slope.congr' (Eventually.of_forall fun t => ?_)
  have key : ∀ b : ℤ, (((Units.mk0 (Real.exp t) (Real.exp_ne_zero t)) ^ b : ℝˣ) : ℝ) =
      Real.exp ((b : ℝ) * t) := fun b => by
    rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, ← Real.rpow_intCast, ← Real.exp_mul, mul_comm]
  simp only [slope_def_field, key, Int.cast_neg]
  simp [sub_div]

/-- **Weyl's dimension formula**, with the denominator multiplied out. -/
theorem sum_coeff_weylCharacter_mul_prod_form (hC : C.IsFiniteType) (x : I → ℤ) :
    ((C.weylCharacter x).coeff.sum fun _ a => (a : ℝ)) *
        ∏ β ∈ hC.finite_positiveRoots.toFinset, (C.form β C.rho : ℝ) =
      ∏ β ∈ hC.finite_positiveRoots.toFinset, (C.form β (x + C.rho) : ℝ) := by
  classical
  set S := hC.finite_positiveRoots.toFinset
  let ζ : ℝ → ℝˣ := fun t => Units.mk0 (Real.exp t) (Real.exp_ne_zero t)
  let F : ℝ → ℝ := fun t =>
    (C.weylCharacter x).coeff.sum fun μ a => (a : ℝ) * Real.exp ((C.weight μ C.twoRho : ℝ) * t)
  have hF : Tendsto F (𝓝[≠] 0) (𝓝 ((C.weylCharacter x).coeff.sum fun _ a => (a : ℝ))) := by
    have h0 : Continuous F := continuous_finsetSum _ fun μ _ =>
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have h1 := (h0.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simpa [F] using h1
  let P : (I → ℤ) → ℝ → ℝ := fun y t =>
    ∏ β ∈ S, ((((ζ t) ^ C.form β y : ℝˣ) : ℝ) / t - (((ζ t) ^ (-C.form β y) : ℝˣ) : ℝ) / t)
  have hP : ∀ y, Tendsto (P y) (𝓝[≠] 0) (𝓝 (∏ β ∈ S, 2 * (C.form β y : ℝ))) := fun y =>
    tendsto_finsetProd _ fun β _ => tendsto_expUnit_zpow_sub_div _
  have hq : ∀ (y : I → ℤ) (t : ℝ), C.qWeylProduct (ζ t) y / t ^ S.card = P y t := fun y t => by
    rw [CartanDatum.qWeylProduct, finprod_mem_eq_finite_toFinset_prod _ hC.finite_positiveRoots]
    simp [P, S, ← sub_div, Finset.prod_div_distrib]
  have heq : ∀ t : ℝ, F t * P C.rho t = P (x + C.rho) t := fun t => by
    rw [← hq, ← hq, ← mul_div_assoc]
    congr 1
    rw [← C.finsum_coeff_weylCharacter_mul_qWeylProduct (ζ t) hC x]
    congr 1
    rw [finsum_eq_sum_of_support_subset (s := (C.weylCharacter x).coeff.support)]
    · refine Finset.sum_congr rfl fun μ _ => ?_
      simp [ζ, ← Real.rpow_intCast, ← Real.exp_mul, mul_comm]
    · intro μ hμ
      simp only [Function.mem_support, ne_eq, mul_eq_zero, Int.cast_eq_zero, not_or] at hμ
      exact Finsupp.mem_support_iff.2 hμ.1
  have h := tendsto_nhds_unique ((hF.mul (hP C.rho)).congr heq) (hP (x + C.rho))
  simp only [Finset.prod_mul_distrib, Finset.prod_const] at h
  exact mul_left_cancel₀ (pow_ne_zero S.card two_ne_zero) (by linear_combination h)

end LowDimensionalTopology.Witten
