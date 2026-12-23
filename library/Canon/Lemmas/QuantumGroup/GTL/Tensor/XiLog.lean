/-
The logarithm of `ξ_i(u)` as a convergent series.
-/
import Canon.Lemmas.QuantumGroup.GTL.Operators
import Canon.Lemmas.QuantumGroup.GTL.Tensor.LogCommutator
import Canon.Lemmas.QuantumGroup.GTL.Tensor.LogJet
import Canon.Lemmas.QuantumGroup.GTL.Tensor.RationalValue

/-!
# The logarithm of `ξ_i(u)` near infinity

The series `1 + ħ ∑ ξ_{i,r} u^(-r-1)` converges to `ξ_i(u)` outside the disc of the poles, so
`ξ_i(u)` is the exponential of the series of the coefficients of the logarithm for large `u`.
-/

noncomputable section

open Finset

namespace QuantumGroup.GTL

open Yangian

universe u

variable {I : Type u} {C : CartanDatum I} {ħ : ℂ} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
  {ρ : Yangian C ħ →ₐ[ℂ] A} {P : I → Finset ℂ} {K : ℕ}

/-- **The series of `ξ_i(u)` outside the disc of its poles.** -/
theorem IsPoleBound.hasSum_unitSeries (h : IsPoleBound ρ P K) (i : I) {y : ℂ}
    (hy : ∀ p ∈ P i, ‖p‖ < ‖y‖) :
    HasSum (fun n => y⁻¹ ^ n • unitSeries ħ (xiElt ρ i) n) (xiCartan ρ P K i y) := by
  refine (hasSum_nat_add_iff' 1).1 ?_
  simp only [sum_range_one, pow_zero, one_smul, unitSeries_zero, unitSeries_succ, xiCartan,
    add_sub_cancel_left]
  have hv := (hasSum_value (h.xiElt_adapted i) hy).const_smul ħ
  rw [(h.xiElt_adapted i).value_eq fun hp => lt_irrefl _ (hy y hp), evalSeq_resolvent] at hv
  exact hv.congr_fun fun r => by rw [inv_pow, smul_comm]

variable [FiniteDimensional ℂ A]

/-- **`ξ_i(u)` is the exponential of its logarithm for large `u`.** -/
theorem IsPoleBound.exists_logVal (h : IsPoleBound ρ P K) (i : I) :
    ∃ r D : ℝ, 0 < r ∧
      (∀ q, ‖logCoeff (unitSeries ħ (xiElt ρ i)) (q + 1)‖ ≤ D * r ^ q) ∧
      ∀ y : ℂ, r < ‖y‖ → y ∉ P i ∧ xiCartan ρ P K i y =
        NormedSpace.exp (logVal (fun q => logCoeff (unitSeries ħ (xiElt ρ i)) (q + 1)) y) := by
  set S := unitSeries ħ (xiElt ρ i)
  obtain ⟨B, σ, hB, hσ, hb⟩ := exists_norm_le_of_isGeneratingPoly
    (c := xiElt ρ i) ⟨polesPoly (P i) K, Finset.prod_ne_zero_iff.2 fun p _ =>
      pow_ne_zero _ (Polynomial.X_sub_C_ne_zero p), isGeneratingPoly_iff.2 (h.xiElt_adapted i)⟩
  set C' : ℝ := ‖ħ‖ * B
  have hS : ∀ n, ‖S (n + 1)‖ ≤ C' * σ ^ (n + 1) := fun n => by
    rw [show S (n + 1) = ħ • xiElt ρ i n from unitSeries_succ _ _ n, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hb n).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hσ n.le_succ) hB)) (norm_nonneg _)
  set r₀ : ℝ := (1 + C') * σ
  have hr₀ : 0 < r₀ := mul_pos (by positivity) (by linarith)
  have hlog : ∀ m, ‖logCoeff S m‖ ≤ 1 * r₀ ^ m := fun m => by
    rw [one_mul]
    exact norm_logCoeff_le (by positivity) (by linarith) hS m
  refine ⟨2 * r₀ + ∑ p ∈ P i, ‖p‖, r₀, by positivity, fun q => ?_, fun y hy => ?_⟩
  · refine ((hlog (q + 1)).trans_eq (one_mul _)).trans ?_
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₀.le
      (by linarith [sum_nonneg fun p (_ : p ∈ P i) => norm_nonneg p]) q) hr₀.le
  have hy0 : 2 * r₀ < ‖y‖ := lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hy
  have hyP : ∀ p ∈ P i, ‖p‖ < ‖y‖ := fun p hp => lt_of_le_of_lt
    ((single_le_sum (fun q _ => norm_nonneg q) hp).trans
      (le_add_of_nonneg_left (by positivity))) hy
  refine ⟨fun hp => lt_irrefl _ (hyP y hp), ?_⟩
  have h2 := hasSum_exp (e := logCoeff S) zero_le_one hr₀.le hlog (x := y⁻¹) (by
    rw [norm_inv, ← div_eq_mul_inv, div_lt_one (by linarith)]
    exact hy0)
  simp only [expCoeff_logCoeff (show S 0 = 1 from unitSeries_zero _ _)] at h2
  rw [(h.hasSum_unitSeries i hyP).unique h2]
  simp only [logVal, inv_pow]

end QuantumGroup.GTL
