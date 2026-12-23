/-
Unary theta series of weight 3/2 as cusp forms.
-/
import Canon.Lemmas.EichlerIntegral.QuantumModular
import Canon.NumberTheory.ModularForms.RealWeightCuspForm

/-!
# Unary theta series of weight 3/2 are cusp forms

The transformation operators of the theta series are scalars on a principal congruence subgroup,
and the series of any function tends to `0` at `i∞`, so the series is a cusp form of weight `3/2`.

## Main results

* `EichlerIntegral.tendsto_series_one_atImInfty`: the series tends to `0` at `i∞`.
* `EichlerIntegral.exists_isCuspFormOfRealWeight_series`: it is a cusp form of weight `3/2`.
-/

open Complex Filter Topology UpperHalfPlane
open scoped MatrixGroups Manifold ComplexConjugate

namespace EichlerIntegral

variable {M : ℕ} [NeZero M] {u : ℤ}

/-- The series `∑ n ψ(n) exp (π i n² τ / M)` tends to `0` at `i∞`. -/
theorem tendsto_series_one_atImInfty (ψ : ZMod M → ℂ) :
    Tendsto (fun τ : ℍ => series 1 ψ τ) atImInfty (𝓝 0) := by
  have h : Tendsto (fun τ : ℍ => series 1 ψ τ) atImInfty (𝓝 (∑' _ : ℕ, (0 : ℂ))) := by
    refine tendsto_tsum_of_dominated_convergence (summable_bound 1 ψ one_pos) (fun n => ?_) ?_
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [norm_mul, norm_exp]
      have hk : (0 : ℝ) < Real.pi * (n : ℝ) ^ 2 / M :=
        div_pos (mul_pos Real.pi_pos (pow_pos (Nat.cast_pos.2 hn) 2)) natCast_pos'
      have h1 : Tendsto (fun τ : ℍ => Real.exp (-(Real.pi * (n : ℝ) ^ 2 / M * τ.im))) atImInfty
          (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_comap.const_mul_atTop hk)
      have h2 := h1.const_mul (‖(n : ℂ) ^ 1‖ * ‖ψ n‖)
      rw [mul_zero] at h2
      refine h2.congr fun τ => ?_
      congr 2
      simp only [← ofReal_natCast, ← ofReal_pow, div_ofReal_re]
      simp [sq, Complex.mul_re, Complex.mul_im, UpperHalfPlane.coe_im]
      ring
    · filter_upwards [(atImInfty_mem _).2 ⟨1, fun τ hτ => hτ⟩] with τ (hτ : 1 ≤ τ.im) n
      exact norm_term_le 1 ψ zero_le_one hτ n
  simpa using h

/-- **A unary theta series of weight `3/2` is a cusp form.** The series of a function in the space
of parity `-1` is a cusp form of weight `3/2` on `Γ(2M)`, with some multiplier. -/
theorem exists_isCuspFormOfRealWeight_series (hM : Even M) (hu : (2 * M : ℤ) ∣ u ^ 2 - 1)
    {ψ : ZMod M → ℂ} (hψ : ψ ∈ space M 0 u) :
    ∃ (Γ : Subgroup SL(2, ℤ)) (v : Γ → Circle),
      ModularForm.IsCuspFormOfRealWeight (3 / 2) Γ v (fun τ => series 1 ψ τ) := by
  have : NeZero (2 * M) := ⟨by simp [NeZero.ne M]⟩
  have hden : ∀ (γ : SL(2, ℤ)) (τ : ℍ), moebDen γ (τ : ℂ) = denom γ τ := fun γ τ => by
    simp [moebDen, ModularGroup.denom_apply]
  have hcoe : ∀ (γ : SL(2, ℤ)) (τ : ℍ), ((γ • τ : ℍ) : ℂ) = moeb γ (τ : ℂ) := fun γ τ => by
    rw [coe_specialLinearGroup_apply]
    simp [moeb, moebDen]
  have hne : ∀ (γ : SL(2, ℤ)) (τ : ℍ), moebDen γ (τ : ℂ) ≠ 0 := fun γ τ => by
    rw [hden]
    exact denom_ne_zero _ τ
  have hneconj : ∀ (γ : SL(2, ℤ)) (τ : ℍ), moebDen γ (conj (τ : ℂ)) ≠ 0 := fun γ τ h =>
    hne γ τ (by simpa [moebDen] using congrArg conj h)
  have hsq : ∀ (γ : SL(2, ℤ)) (τ : ℍ),
      conj (halfWeight γ (conj (τ : ℂ))) ^ 2 * denom γ τ = 1 := fun γ τ => by
    rw [← hden]
    have h := congrArg conj (halfWeight_sq_mul γ (hneconj γ τ))
    simpa [moebDen] using h
  have htrans : ∀ γ : SL(2, ℤ), ∃ L, IsTransform (M := M) 0 u γ L := fun γ => by
    obtain ⟨y, hy⟩ : ∃ y : ℝ, moebDen γ y ≠ 0 := by
      by_cases hd : γ 1 1 = 0
      · refine ⟨1, ?_⟩
        have hdet := det_eq γ
        have hc : γ 1 0 ≠ 0 := fun h => by simp [h, hd] at hdet
        simp [moebDen, hd, hc]
      · exact ⟨0, by simp [moebDen, hd]⟩
    obtain ⟨L, hL, -⟩ := exists_isTransform_isRegularAt (j := 0) zero_le_one hM hu γ y hy
    exact ⟨L, hL⟩
  choose L hL using htrans
  choose c hc hLc using fun γ : CongruenceSubgroup.Gamma (2 * M) => (hL γ.1).eq_smul γ.2
  set g : ℍ → ℂ := fun τ => series 1 ψ τ
  have hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    exact (differentiableOn_series 1 ψ).congr fun z hz => by
      simp [g, ofComplex_apply_of_im_pos hz]
  have key : ∀ (γ : SL(2, ℤ)) (τ : ℍ), series 1 ψ τ =
      conj (halfWeight γ (conj (τ : ℂ))) ^ 3 * series 1 (L γ ψ) (γ • τ : ℍ) := fun γ τ => by
    rw [hcoe]
    exact (hL γ).theta ψ hψ τ τ.im_pos
  set r : CongruenceSubgroup.Gamma (2 * M) → ℍ → ℂ := fun γ τ =>
    c γ * conj (halfWeight γ.1 (conj (τ : ℂ))) ^ 3 * denom γ.1 τ ^ ((3 / 2 : ℝ) : ℂ)
  have hd2 : ∀ (γ : SL(2, ℤ)) (τ : ℍ),
      (denom γ τ ^ ((3 / 2 : ℝ) : ℂ)) ^ 2 = denom γ τ ^ 3 := fun γ τ => by
    rw [← cpow_nat_mul, show ((2 : ℕ) : ℂ) * ((3 / 2 : ℝ) : ℂ) = ((3 : ℕ) : ℂ) by norm_num,
      cpow_natCast]
  have hr2 : ∀ γ τ, r γ τ ^ 2 = c γ ^ 2 := fun γ τ => by
    rw [mul_pow, mul_pow, hd2, mul_assoc, ← pow_mul, show 3 * 2 = 2 * 3 from rfl, pow_mul,
      ← mul_pow, hsq, one_pow, mul_one]
  have hcont : ∀ γ, Continuous (r γ) := fun γ => by
    refine ((continuous_const.mul ((continuous_iff_continuousAt.2 fun τ => ?_).pow 3))).mul ?_
    · exact continuous_conj.continuousAt.comp
        ((analyticAt_halfWeight γ.1 (z := conj (τ : ℂ)) (by simpa using τ.im_pos.le)
          (hneconj γ.1 τ)).continuousAt.comp (f := fun σ : ℍ => conj (σ : ℂ))
            (continuous_conj.comp UpperHalfPlane.continuous_coe).continuousAt)
    · rcases eq_or_ne (γ.1 1 0) 0 with hc0 | hc0
      · have e : (fun τ : ℍ => denom γ.1 τ ^ ((3 / 2 : ℝ) : ℂ)) =
            fun _ => ((γ.1 1 1 : ℤ) : ℂ) ^ ((3 / 2 : ℝ) : ℂ) := by
          funext τ
          simp [ModularGroup.denom_apply, hc0]
        rw [e]
        exact continuous_const
      · refine Continuous.cpow ?_ continuous_const fun τ => Or.inr ?_
        · simp only [ModularGroup.denom_apply]
          fun_prop
        · simp [ModularGroup.denom_apply, hc0, τ.im_ne_zero]
  have hconst : ∀ γ τ, r γ τ = r γ UpperHalfPlane.I := fun γ τ =>
    isPreconnected_univ.constant_of_mapsTo
      (Set.toFinite ({c γ, -c γ} : Set ℂ)).isDiscrete (hcont γ).continuousOn
      (fun x _ => by
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hr2 γ x) with h | h <;> simp [h])
      (Set.mem_univ τ) (Set.mem_univ _)
  have hnorm : ∀ γ, ‖(r γ UpperHalfPlane.I)⁻¹‖ = 1 := fun γ => by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hr2 γ UpperHalfPlane.I) with h | h <;>
      simp [h, (hc γ).norm_eq_one]
  refine ⟨CongruenceSubgroup.Gamma (2 * M),
    fun γ => ⟨(r γ UpperHalfPlane.I)⁻¹, mem_sphere_zero_iff_norm.2 (hnorm γ)⟩,
    inferInstance, hg, fun γ τ => ?_, fun γ => ?_⟩
  · show g _ = (r γ UpperHalfPlane.I)⁻¹ * _ * g τ
    have h := key γ.1 τ
    rw [hLc γ, LinearMap.smul_apply, LinearMap.id_apply, series_smul] at h
    have hr0 : r γ τ ≠ 0 := fun h0 => by
      have := hr2 γ τ
      rw [h0, zero_pow two_ne_zero] at this
      exact (hc γ).isUnit.ne_zero (pow_eq_zero_iff two_ne_zero |>.1 this.symm)
    rw [← hconst γ τ, mul_assoc, eq_inv_mul_iff_mul_eq₀ hr0]
    show r γ τ * series 1 ψ (γ.1 • τ : ℍ) = _ * series 1 ψ τ
    rw [h]
    ring
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    refine (tendsto_zero_iff_norm_tendsto_zero.1
      (tendsto_series_one_atImInfty (L γ⁻¹ ψ))).congr fun τ => ?_
    have h := key γ⁻¹ (γ • τ)
    rw [inv_smul_smul] at h
    have hmul : moebDen γ⁻¹ ((γ • τ : ℍ) : ℂ) * moebDen γ (τ : ℂ) = 1 := by
      rw [hcoe, ← moebDen_mul _ _ _ (hne γ τ), inv_mul_cancel]
      simp [moebDen]
    have h2 := congrArg norm (hsq γ⁻¹ (γ • τ))
    rw [← hden, norm_mul, norm_pow, norm_one] at h2
    have h3 := congrArg norm hmul
    rw [norm_mul, norm_one] at h3
    have h4 : ‖conj (halfWeight γ⁻¹ (conj ((γ • τ : ℍ) : ℂ)))‖ ^ 2 = ‖denom γ τ‖ := by
      rw [← hden]
      have hB : ‖moebDen γ⁻¹ ((γ • τ : ℍ) : ℂ)‖ ≠ 0 := left_ne_zero_of_mul (h3.trans_ne one_ne_zero)
      refine mul_right_cancel₀ hB ?_
      rw [h2, mul_comm, h3]
    show _ = ‖_ * series 1 ψ ((γ • τ : ℍ) : ℂ)‖
    rw [h, norm_mul, norm_mul, ← ofReal_neg, norm_cpow_real, norm_pow, ← h4,
      show (3 : ℕ) = 2 + 1 from rfl, ← mul_assoc]
    set a := ‖conj (halfWeight γ⁻¹ (conj ((γ • τ : ℍ) : ℂ)))‖
    have ha : 0 < a := by
      refine lt_of_le_of_ne (norm_nonneg _) fun h0 => ?_
      rw [← h0, zero_pow two_ne_zero, eq_comm, norm_eq_zero] at h4
      exact denom_ne_zero _ τ h4
    rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha.le, ← Real.rpow_natCast a (2 + 1),
      ← Real.rpow_add ha]
    norm_num

end EichlerIntegral
