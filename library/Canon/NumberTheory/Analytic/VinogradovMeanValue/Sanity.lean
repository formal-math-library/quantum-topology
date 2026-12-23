import Canon.NumberTheory.Analytic.VinogradovMeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory Real

namespace VinogradovMeanValue.Sanity

/-- Orthogonality on `[0,1]`: `∫₀¹ e(h x) dx` is `1` for `h = 0` and `0` for every other
integer `h`. -/
theorem integral_exp_two_pi_I_intCast_mul (h : ℤ) :
    ∫ x in (0 : ℝ)..1, Complex.exp (2 * π * Complex.I * (h : ℂ) * x) =
      if h = 0 then 1 else 0 := by
  split_ifs with hh
  · simp [hh]
  · have hc : 2 * π * Complex.I * (h : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero, hh]
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp (2 * π * Complex.I * (h : ℂ) * ((1 : ℝ) : ℂ)) = 1 := by
      rw [Complex.ofReal_one, mul_one, ← Complex.exp_int_mul_two_pi_mul_I h]
      ring_nf
    rw [h1]
    simp

/-- The box `[0,1)^k` has volume one. -/
theorem measureReal_univ_pi_Ico_zero_one (k : ℕ) :
    (volume : Measure (Fin k → ℝ)).real (Set.univ.pi fun _ : Fin k => Set.Ico (0 : ℝ) 1) = 1 := by
  rw [measureReal_def, Real.volume_pi_Ico_toReal]
  · simp
  · exact fun _ => zero_le_one

/-- `J_{1,1}(X) = ⌊X⌋₊`: the only solutions of `x = y` with `1 ≤ x, y ≤ X` are the diagonal
ones. -/
theorem vinogradovMeanValue_one_one (X : ℝ) : vinogradovMeanValue 1 1 X = ⌊X⌋₊ := by
  have H₁ : ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm ⁻¹'
      Set.univ.pi fun _ : Fin 1 => Set.Ico (0 : ℝ) 1) = Set.Ico 0 1 := by
    ext x
    simp [MeasurableEquiv.funUnique]
  have red : ∀ g : (Fin 1 → ℝ) → ℝ,
      ∫ α in Set.univ.pi (fun _ : Fin 1 => Set.Ico (0 : ℝ) 1), g α =
        ∫ x in Set.Ico 0 1, g ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm x) := by
    intro g
    have h := ((volume_preserving_funUnique (Fin 1) ℝ).symm _).setIntegral_preimage_emb
      (MeasurableEquiv.measurableEmbedding _) g (Set.univ.pi fun _ : Fin 1 => Set.Ico (0 : ℝ) 1)
    rw [H₁] at h
    exact h.symm
  have hx : ∀ x : ℝ, (MeasurableEquiv.funUnique (Fin 1) ℝ).symm x = fun _ => x := by
    intro x
    funext i
    exact @uniqueElim_const (Fin 1) ℝ inferInstance x i
  rw [vinogradovMeanValue]
  refine (red _).trans ?_
  simp only [hx, Fin.sum_univ_one, Fin.val_zero, zero_add, pow_one, mul_one]
  generalize ⌊X⌋₊ = N
  have key : ∀ x : ℝ,
      ((‖∑ n ∈ Finset.Icc 1 N, Complex.exp (2 * π * Complex.I * ((x * n : ℝ) : ℂ))‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          Complex.exp (2 * π * Complex.I * (((m : ℤ) - n : ℤ) : ℂ) * x) := by
    intro x
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    push_cast
    ring
  have inner : ∀ m ∈ Finset.Icc 1 N,
      ∫ x in (0 : ℝ)..1, ∑ n ∈ Finset.Icc 1 N,
        Complex.exp (2 * π * Complex.I * (((m : ℤ) - n : ℤ) : ℂ) * x) =
      ∑ n ∈ Finset.Icc 1 N, if m = n then (1 : ℂ) else 0 := by
    intro m _
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun n _ => ?_
      rw [integral_exp_two_pi_I_intCast_mul]
      simp [sub_eq_zero]
    · intro n _
      exact Continuous.intervalIntegrable (by fun_prop) _ _
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  simp_rw [key]
  rw [intervalIntegral.integral_finsetSum, Finset.sum_congr rfl inner]
  · have hcard : ((Finset.Icc 1 N).filter fun x => 1 ≤ x ∧ x ≤ N).card = N := by
      rw [Finset.filter_true_of_mem fun x hx => Finset.mem_Icc.mp hx]
      simp
    simpa using hcard
  · intro m _
    exact (continuous_finsetSum _ fun n _ => by fun_prop).intervalIntegrable _ _

/-- `J_{0,k}(X) = 1`: the zeroth moment is the volume of the unit cube. -/
theorem vinogradovMeanValue_zero_left (k : ℕ) (X : ℝ) : vinogradovMeanValue 0 k X = 1 := by
  simp only [vinogradovMeanValue, mul_zero, pow_zero]
  rw [setIntegral_const, measureReal_univ_pi_Ico_zero_one, smul_eq_mul, mul_one]

/-- `J_{s,0}(X) = ⌊X⌋₊ ^ (2s)`: with no equations every `2s`-tuple in `[1, X]` is a solution. -/
theorem vinogradovMeanValue_zero_dim (s : ℕ) (X : ℝ) :
    vinogradovMeanValue s 0 X = (⌊X⌋₊ : ℝ) ^ (2 * s) := by
  simp only [vinogradovMeanValue, Finset.univ_eq_empty, Finset.sum_empty, Complex.ofReal_zero,
    mul_zero, Complex.exp_zero, Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right,
    nsmul_eq_mul, mul_one, Complex.norm_natCast]
  rw [setIntegral_const, measureReal_univ_pi_Ico_zero_one, smul_eq_mul, one_mul]

end VinogradovMeanValue.Sanity

