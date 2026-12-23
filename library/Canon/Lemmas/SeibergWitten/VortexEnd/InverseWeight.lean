/-
A weighted inequality for the Cauchy-Riemann operator on a cylinder, for bounded weights.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.CylinderWeight

/-!
# Bounded weights on the cylinder

On sections of a flat line bundle over the cylinder with compact support, the operator `∂̄` is
bounded below for the weights `(1 + ρ exp (-(μ s))) ^ (-n)`, with one constant for all `ρ`, if no
number between `0` and the exponent `n μ` lies in the spectrum of the circle. We replace the weight
by another one of the same size whose exponent changes slowly.

## Main result

* `SeibergWitten.VortexEnd.exists_integral_div_pow_le`: the inequality.
-/

open Complex MeasureTheory Set StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff Real

noncomputable section

namespace SeibergWitten.VortexEnd

variable {τ μ θ : ℝ} {n : ℕ}

private theorem integral_period_mono {R : ℝ} {K L : ℂ → ℝ} (hτ : 0 ≤ τ) (hK : Continuous K)
    (hL : Continuous L) (hK0 : ∀ b : ℂ, R ≤ |b.re| → K b = 0)
    (hL0 : ∀ b : ℂ, R ≤ |b.re| → L b = 0) (h : ∀ b, K b ≤ L b) :
    ∫ s : ℝ, ∫ t in (0 : ℝ)..τ, K ⟨s, t⟩ ≤ ∫ s : ℝ, ∫ t in (0 : ℝ)..τ, L ⟨s, t⟩ := by
  rw [integral_period hτ hK hK0, integral_period hτ hL hL0]
  exact integral_mono (integrable_period hK hK0) (integrable_period hL hL0) fun p => h _

/-- All exponents between `0` and `n μ` have a distance from the spectrum of the circle. -/
private theorem exists_le_norm_exp_sub_one_of_mem_Icc
    (h : ∀ x ∈ Icc (0 : ℝ) 1, ∀ N : ℤ, τ * (n * μ * x) ≠ θ + 2 * π * N) :
    ∃ c, 0 < c ∧ ∀ x ∈ Icc (0 : ℝ) 1,
      c ≤ ‖exp (-((n * μ * x : ℝ) * τ * I)) * exp (-((-θ : ℝ) * I)) - 1‖ := by
  refine isCompact_Icc.exists_forall_le' (by fun_prop) fun x hx => ?_
  refine norm_pos_iff.2 (sub_ne_zero.2 fun h1 => ?_)
  rw [← exp_add] at h1
  obtain ⟨N, hN⟩ := exp_eq_one_iff.1 h1
  refine h x hx (-N) ?_
  have h2 : ((τ * (n * μ * x) - θ : ℝ) : ℂ) = (-N * (2 * π) : ℝ) := by
    refine mul_left_cancel₀ (neg_ne_zero.2 I_ne_zero) (Eq.trans ?_ (hN.trans ?_))
    · push_cast
      ring
    · push_cast
      ring
  rw [ofReal_inj] at h2
  push_cast
  linarith

/-- **A weighted inequality on the cylinder** for bounded weights. -/
theorem exists_integral_div_pow_le (hτ : 0 < τ)
    (h : ∀ x ∈ Icc (0 : ℝ) 1, ∀ N : ℤ, τ * (n * μ * x) ≠ θ + 2 * π * N) :
    ∃ K : ℝ, ∀ (ρ : ℝ) (f : ℂ → ℂ), 0 < ρ → ContDiff ℝ ∞ f →
      (∀ b, f (b + τ * I) = exp (-(θ * I)) * f b) → (∃ R : ℝ, ∀ b : ℂ, R ≤ |b.re| → f b = 0) →
        ∫ s : ℝ, ∫ t in (0 : ℝ)..τ, (‖f ⟨s, t⟩‖ / (1 + ρ * Real.exp (-(μ * s))) ^ n) ^ 2 ≤
          K * ∫ s : ℝ, ∫ t in (0 : ℝ)..τ,
            (‖2 * wirtingerBar f ⟨s, t⟩‖ / (1 + ρ * Real.exp (-(μ * s))) ^ n) ^ 2 := by
  obtain ⟨c, hc, h1⟩ := exists_le_norm_exp_sub_one_of_mem_Icc h
  set K := 2 * (τ * (1 / c + 1)) ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * K * (n * μ ^ 2))
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have hN1 : N ≠ 0 := by exact_mod_cast hN0.ne'
  refine ⟨((2 : ℝ) ^ (N - 1)) ^ n * ((2 : ℝ) ^ (N - 1)) ^ n * (2 * K),
    fun ρ f hρ hf hfθ ⟨R, hR⟩ => ?_⟩
  set σ := ρ ^ (N : ℝ)⁻¹
  have hσ : 0 < σ := Real.rpow_pos_of_pos hρ _
  have hσN : σ ^ N = ρ := Real.rpow_inv_natCast_pow hρ.le hN1
  clear_value σ
  let v (s : ℝ) : ℝ := 1 + σ * Real.exp (-(μ / N * s))
  let x (s : ℝ) : ℝ := weightShare (μ / N) σ s
  have hv (s : ℝ) : 1 ≤ v s := le_add_of_nonneg_right (by positivity)
  have hv0 (s : ℝ) : 0 < v s := one_pos.trans_le (hv s)
  have hx (s : ℝ) : x s ∈ Icc 0 1 := weightShare_mem_Icc _ hσ s
  have hvm (m : ℕ) (s : ℝ) : HasDerivAt (fun s => v s ^ m) (-(m * (μ / N * x s)) * v s ^ m) s := by
    simpa using hasDerivAt_weight (fun _ : Fin m => μ / N) hσ s
  have hxc : ContDiff ℝ ∞ x :=
    contDiff_const.sub (ContDiff.inv (by fun_prop) fun s => (hv0 s).ne')
  have hx' (s : ℝ) : HasDerivAt x (-(μ / N * x s) / v s) s := by
    have h2 := ((hvm 1 s).inv (by simpa using (hv0 s).ne')).const_sub 1
    simp only [pow_one, Nat.cast_one, one_mul] at h2
    refine h2.congr_deriv ?_
    have := (hv0 s).ne'
    field_simp
  let w (s : ℝ) : ℝ := (v s ^ (N * n))⁻¹
  let l (s : ℝ) : ℝ := n * μ * x s
  have hw0 (s : ℝ) : 0 < w s := inv_pos.2 (pow_pos (hv0 s) _)
  have hwc : ContDiff ℝ ∞ w := ContDiff.inv (by fun_prop) fun s => (pow_pos (hv0 s) _).ne'
  have hwl (s : ℝ) : HasDerivAt w (l s * w s) s := by
    refine ((hvm (N * n) s).inv (pow_pos (hv0 s) _).ne').congr_deriv ?_
    have := (hv0 s).ne'
    simp only [w, l]
    push_cast
    field_simp
  have hl (s : ℝ) : -(n * μ ^ 2 / N) ≤ deriv l s := by
    have h2 : deriv l s = n * μ * (-(μ / N * x s) / v s) := ((hx' s).const_mul _).deriv
    have h3 : x s / v s ≤ 1 := by
      rw [div_le_one (hv0 s)]
      exact (hx s).2.trans (hv s)
    have h4 : deriv l s = -(n * μ ^ 2 / N * (x s / v s)) := by
      rw [h2]
      ring
    rw [h4]
    exact neg_le_neg (mul_le_of_le_one_right (by positivity) h3)
  have hε : K * (n * μ ^ 2 / N) ≤ 1 / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hN0]
    linarith
  -- the two weights have the same size
  let A (s : ℝ) : ℝ := (1 + ρ * Real.exp (-(μ * s))) ^ n
  have hA0 (s : ℝ) : 0 < A s := by positivity
  have hA (s : ℝ) : 1 + ρ * Real.exp (-(μ * s)) = 1 ^ N + (σ * Real.exp (-(μ / N * s))) ^ N := by
    rw [mul_pow, hσN, ← Real.exp_nat_mul, one_pow]
    congr 3
    field_simp
  have hA1 (s : ℝ) : w s ≤ (A s)⁻¹ := by
    refine inv_anti₀ (hA0 s) ?_
    simp only [A, hA]
    rw [pow_mul]
    gcongr
    exact pow_add_pow_le zero_le_one (by positivity) hN1
  have hA2 (s : ℝ) : (A s)⁻¹ ≤ ((2 : ℝ) ^ (N - 1)) ^ n * w s := by
    have h2 : v s ^ (N * n) ≤ ((2 : ℝ) ^ (N - 1)) ^ n * A s := by
      simp only [A, hA]
      rw [pow_mul, ← mul_pow]
      gcongr
      exact add_pow_le zero_le_one (by positivity) N
    have h3 := mul_le_mul_of_nonneg_right h2 (hw0 s).le
    rw [mul_inv_cancel₀ (pow_pos (hv0 s) _).ne'] at h3
    rw [inv_le_iff_one_le_mul₀' (hA0 s)]
    linarith
  have hAc : Continuous A := by fun_prop
  -- complex conjugation gives the operator `∂`
  let f' (b : ℂ) : ℂ := conj (f b)
  have hf' : ContDiff ℝ ∞ f' := conjCLE.contDiff.comp hf
  have hfθ' (b : ℂ) : f' (b + τ * I) = exp (-((-θ : ℝ) * I)) * f' b := by
    simp only [f', hfθ, map_mul, ← exp_conj]
    simp
  have h2 (b : ℂ) : ‖2 * wirtinger f' b‖ = ‖2 * wirtingerBar f b‖ := by
    rw [(wirtinger_conj (hf.differentiable (by simp) b)).1, norm_mul, norm_mul, norm_conj]
  have h3 := integral_weight_le (n := 0) (L := 0) (R := R) hτ hc le_rfl hw0 hwc hwl
    (contDiff_const.mul hxc) hl hf' hfθ' (fun b hb => by simp [f', hR b hb])
    (fun s => ⟨0, by simp, by simpa [l] using h1 _ (hx s)⟩) (by simp [hK]) hε
  simp only [h2, f', norm_conj] at h3
  have h4 : Continuous (wirtingerBar f) := by
    have h4 (v : ℂ) : Continuous fun b => fderiv ℝ f b v :=
      (hf.continuous_fderiv (by simp)).clm_apply continuous_const
    exact ((h4 1).add (continuous_const.mul (h4 I))).div_const 2
  have h5 (b : ℂ) (hb : R + 1 ≤ |b.re|) : wirtingerBar f b = 0 := by
    simp [wirtingerBar, fderiv_eq_zero_of_lt hR hb]
  have hwc' := hwc.continuous
  have h6 := integral_period_mono (R := R + 1) (K := fun b => (w b.re * ‖2 * wirtingerBar f b‖) ^ 2)
    (L := fun b => (‖2 * wirtingerBar f b‖ / A b.re) ^ 2) hτ.le (by fun_prop)
    (((continuous_const.mul h4).norm.div (hAc.comp continuous_re) fun b => (hA0 _).ne').pow 2)
    (fun b hb => by simp [h5 b hb]) (fun b hb => by simp [h5 b hb]) fun b => by
      rw [div_eq_inv_mul]
      have := hw0 b.re
      gcongr
      exact hA1 _
  have h7 := integral_period_mono (R := R) (K := fun b => (‖f b‖ / A b.re) ^ 2)
    (L := fun b => ((2 : ℝ) ^ (N - 1)) ^ n * ((2 : ℝ) ^ (N - 1)) ^ n * (w b.re * ‖f b‖) ^ 2) hτ.le
    ((hf.continuous.norm.div (hAc.comp continuous_re) fun b => (hA0 _).ne').pow 2)
    (by have := hf.continuous; fun_prop)
    (fun b hb => by simp [hR b hb]) (fun b hb => by simp [hR b hb]) fun b => by
      refine (pow_le_pow_left₀ (by have := hA0 b.re; positivity) (?_ : ‖f b‖ / A b.re ≤
        ((2 : ℝ) ^ (N - 1)) ^ n * w b.re * ‖f b‖) 2).trans_eq (by ring)
      rw [div_eq_inv_mul]
      gcongr
      exact hA2 _
  simp only [intervalIntegral.integral_const_mul, integral_const_mul] at h7
  refine h7.trans ?_
  rw [mul_assoc _ (2 * K)]
  refine mul_le_mul_of_nonneg_left (h3.trans ?_) (by positivity)
  gcongr

end SeibergWitten.VortexEnd
