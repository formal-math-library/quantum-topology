import Canon.NumberTheory.ModularForms.LevelOne.Basic
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing

open Filter Topology Asymptotics UpperHalfPlane CongruenceSubgroup SlashInvariantForm
open scoped MatrixGroups ModularForm Real Manifold

noncomputable section

namespace EisensteinSeries

/-- For `k ≥ 3`, `G_k = 2 ζ(k) E_k`, with `E_k` Mathlib's normalised Eisenstein series. -/
theorem nonnormalizedG_eq_two_mul_riemannZeta_mul_E {k : ℕ} (hk : 3 ≤ k) (z : ℍ) :
    nonnormalizedG k z = 2 * riemannZeta k * ModularForm.E hk z := by
  have h0 : eisSummand k 0 z = 0 := by
    simp only [eisSummand, Pi.zero_apply, Int.cast_zero, zero_mul, add_zero]
    exact zero_zpow _ (by omega)
  have hsupp : Function.support (fun v : Fin 2 → ℤ => eisSummand k v z) ⊆ ({0}ᶜ : Set _) := by
    intro v hv hv0
    exact hv ((Set.mem_singleton_iff.mp hv0) ▸ h0)
  rw [nonnormalizedG, tsum_subtype_eq_of_support_subset hsupp,
    tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk z,
    show ModularForm.E hk z = (1 / 2 : ℂ) • eisensteinSeriesSIF (N := 1) 0 k z from rfl,
    eisensteinSeriesSIF_apply, smul_eq_mul]
  ring

/-- For odd `k`, `G_k = 0`: the terms at `(m, n)` and `(-m, -n)` cancel. -/
theorem nonnormalizedG_of_odd {k : ℕ} (hk : Odd k) (z : ℍ) : nonnormalizedG k z = 0 := by
  obtain ⟨m, rfl⟩ := hk
  have hodd : Odd (-((2 * m + 1 : ℕ) : ℤ)) := ⟨-(m : ℤ) - 1, by push_cast; ring⟩
  let e : ({0}ᶜ : Set (Fin 2 → ℤ)) ≃ ({0}ᶜ : Set (Fin 2 → ℤ)) :=
    (Equiv.neg (Fin 2 → ℤ)).subtypeEquiv fun v => by simp
  have h : nonnormalizedG (2 * m + 1) z = -nonnormalizedG (2 * m + 1) z := by
    conv_lhs => rw [nonnormalizedG, ← e.tsum_eq]
    rw [nonnormalizedG, ← tsum_neg]
    refine tsum_congr fun v => ?_
    have hv : ((e v : Fin 2 → ℤ)) = -(v : Fin 2 → ℤ) := rfl
    rw [hv]
    simp only [eisSummand, Pi.neg_apply, Int.cast_neg, neg_mul, ← neg_add, hodd.neg_zpow]
  linear_combination h / 2

end EisensteinSeries

namespace UpperHalfPlane

/-- `ord_w(z ↦ z - w) = 1`. -/
theorem orderAt_sub_self (w : ℍ) : orderAt (fun z : ℍ => (z : ℂ) - w) w = 1 := by
  have hopen : {z : ℂ | 0 < z.im} ∈ 𝓝 (w : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds w.im_pos
  have hev : ((fun z : ℍ => (z : ℂ) - w) ∘ ofComplex) =ᶠ[𝓝[≠] (w : ℂ)]
      (id ∘ (· - (w : ℂ))) := by
    filter_upwards [nhdsWithin_le_nhds hopen] with z hz
    simp [ofComplex_apply_of_im_pos hz]
  rw [orderAt, meromorphicOrderAt_congr hev,
    meromorphicOrderAt_comp_sub_const_eq_meromorphicOrderAt, sub_self, meromorphicOrderAt_id]

/-- `ord_w(0) = ⊤`. -/
theorem orderAt_zero (w : ℍ) : orderAt 0 w = ⊤ := by
  rw [orderAt, meromorphicOrderAt_eq_top_iff]
  exact Eventually.of_forall fun _ => rfl

/-- Near `q = 0`, the `cuspFunction` (period `1`) of `z ↦ e^{2πiz}` is `q ↦ q`. -/
private lemma cuspFunction_qParam :
    cuspFunction 1 (fun z : ℍ => Function.Periodic.qParam 1 z) =ᶠ[𝓝[≠] 0] id := by
  have hball : Metric.ball (0 : ℂ) 1 ∈ 𝓝[≠] (0 : ℂ) :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 one_pos)
  filter_upwards [hball, self_mem_nhdsWithin] with q hq hq0
  have hq0' : q ≠ 0 := hq0
  have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos (by simpa using hq) hq0'
  rw [cuspFunction, Function.Periodic.cuspFunction_eq_of_nonzero _ _ hq0']
  simp only [Function.comp_apply, ofComplex_apply_of_im_pos him, coe_mk,
    Function.Periodic.qParam_right_inv one_ne_zero hq0', id_eq]

/-- `ord_∞(q) = 1` for `q = e^{2πiz}`. -/
theorem orderAtImInfty_qParam :
    orderAtImInfty (fun z : ℍ => Function.Periodic.qParam 1 z) = 1 := by
  rw [orderAtImInfty, meromorphicOrderAt_congr cuspFunction_qParam, meromorphicOrderAt_id]

/-- `ord_∞(0) = ⊤`. -/
theorem orderAtImInfty_zero : orderAtImInfty 0 = ⊤ := by
  rw [orderAtImInfty, meromorphicOrderAt_eq_top_iff]
  filter_upwards [self_mem_nhdsWithin] with q hq
  rw [cuspFunction, Function.Periodic.cuspFunction_eq_of_nonzero _ _ hq]
  rfl

private lemma const_isBigO_exp {l : Filter ℍ} (c : ℂ) (g : ℍ → ℝ) (hg : ∀ z, 0 ≤ g z) :
    (fun _ : ℍ => c) =O[l] fun z => Real.exp (g z) := by
  refine IsBigO.of_bound ‖c‖ (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, Real.abs_exp]
  exact le_mul_of_one_le_right (norm_nonneg c) (Real.one_le_exp (hg z))

/-- Constant functions have subexponential growth. -/
theorem hasSubexponentialGrowth_const (c : ℂ) : HasSubexponentialGrowth fun _ : ℍ => c where
  isBigO_atImInfty _ hC := const_isBigO_exp c _ fun z => (mul_pos hC z.im_pos).le
  isBigO_im_nhdsGT_zero _ hC := const_isBigO_exp c _ fun z => (div_pos hC z.im_pos).le

/-- `q⁻¹ = e^{-2πiz}` does not have subexponential growth (it is `O(e^{Cy})` only for `C ≥ 2π`). -/
theorem not_hasSubexponentialGrowth_inv_qParam :
    ¬ HasSubexponentialGrowth fun z : ℍ => (Function.Periodic.qParam 1 z)⁻¹ := by
  intro h
  obtain ⟨c, hc⟩ := (h.isBigO_atImInfty π Real.pi_pos).bound
  obtain ⟨A, hA⟩ := (atImInfty_mem _).1 hc
  have ht1 : (1 : ℝ) ≤ max A (max c 1) := le_trans (le_max_right c 1) (le_max_right _ _)
  have htpos : (0 : ℝ) < max A (max c 1) := lt_of_lt_of_le one_pos ht1
  have him : (0 : ℝ) < ((max A (max c 1) : ℝ) * Complex.I : ℂ).im := by simp [htpos]
  have hz := hA ⟨(max A (max c 1) : ℝ) * Complex.I, him⟩ (by
    change A ≤ ((max A (max c 1) : ℝ) * Complex.I : ℂ).im
    simp)
  change ‖(Function.Periodic.qParam 1 ((max A (max c 1) : ℝ) * Complex.I))⁻¹‖ ≤
    c * ‖Real.exp (π * ((max A (max c 1) : ℝ) * Complex.I : ℂ).im)‖ at hz
  set t := max A (max c 1) with ht
  simp only [norm_inv, Function.Periodic.norm_qParam, Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, Complex.ofReal_im, Complex.I_re, mul_one, mul_zero, add_zero, div_one,
    Real.norm_eq_abs, Real.abs_exp] at hz
  have h2 : (Real.exp (-2 * π * t))⁻¹ = Real.exp (π * t) * Real.exp (π * t) := by
    rw [← Real.exp_neg, ← Real.exp_add]
    congr 1
    ring
  rw [h2] at hz
  have h3 : Real.exp (π * t) ≤ c := le_of_mul_le_mul_right hz (Real.exp_pos _)
  have h4 : π * t + 1 < Real.exp (π * t) := Real.add_one_lt_exp (mul_pos Real.pi_pos htpos).ne'
  have h5 : t ≤ π * t := le_mul_of_one_le_left htpos.le (by linarith [Real.two_le_pi])
  have h6 : c ≤ t := le_trans (le_max_left c 1) (le_max_right A _)
  linarith

/-- The trivial subgroup of `GL(2, ℝ)` has no parabolic element, hence no cusp. -/
private lemma not_isCusp_bot (c : OnePoint ℝ) : ¬ IsCusp c (⊥ : Subgroup (GL (Fin 2) ℝ)) := by
  rintro ⟨g, hg, hpar, -⟩
  rw [Subgroup.mem_bot] at hg
  subst hg
  exact hpar.1 ⟨1, by simp⟩

private lemma mdifferentiable_exp_neg_I_mul :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun z : ℍ => Complex.exp (-Complex.I * z) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  intro z hz
  have : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (-Complex.I * w)) z := by fun_prop
  refine this.differentiableWithinAt.congr (fun w hw => ?_) ?_
  · simp [Function.comp_apply, ofComplex_apply_of_im_pos hw]
  · simp [Function.comp_apply, ofComplex_apply_of_im_pos hz]

/-- `z ↦ e^{-iz}` (of size `e^y`) is not of subexponential growth: it is not `O(e^{y/2})`. -/
private lemma not_hasSubexponentialGrowth_exp_neg_I_mul :
    ¬ HasSubexponentialGrowth fun z : ℍ => Complex.exp (-Complex.I * z) := by
  intro h
  obtain ⟨c, hc⟩ := (h.isBigO_atImInfty (1 / 2) (by norm_num)).bound
  obtain ⟨A, hA⟩ := (atImInfty_mem _).1 hc
  set t : ℝ := max (max A 1) (2 * c + 2) with ht_def
  have hAt : A ≤ t := by rw [ht_def]; exact le_trans (le_max_left A 1) (le_max_left _ _)
  have ht : 0 < t := lt_of_lt_of_le one_pos ((le_max_right A 1).trans (le_max_left _ _))
  have hz := hA ⟨Complex.I * t, by simpa using ht⟩ (by
    change A ≤ (Complex.I * (t : ℂ)).im
    simp only [Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero, Complex.I_im,
      Complex.ofReal_re, zero_add]
    linarith)
  change ‖Complex.exp (-Complex.I * (Complex.I * (t : ℂ)))‖ ≤
    c * ‖Real.exp (1 / 2 * (Complex.I * (t : ℂ)).im)‖ at hz
  simp only [Complex.norm_exp, Real.norm_eq_abs, Real.abs_exp] at hz
  simp at hz
  have h2 : Real.exp t = Real.exp (t / 2) * Real.exp (t / 2) := by
    rw [← Real.exp_add]; ring_nf
  have h3 := Real.add_one_le_exp (t / 2)
  have h4 : 2 * c + 2 ≤ t := le_max_right _ _
  have h5 := Real.exp_pos (t / 2)
  rw [h2, show 2⁻¹ * t = t / 2 by ring] at hz
  nlinarith

/-- The carrier `ModularForm (Γ.map toGL) k` is the source's `M_k(Γ)` only for `Γ` of finite
covolume: for the discrete subgroup `Γ = {1}` of `SL(2, ℝ)` (infinite covolume, no cusps),
`z ↦ e^{-iz}` is in `ModularForm ({1}.map toGL) 0` but is not of subexponential growth. -/
theorem exists_modularForm_bot_not_hasSubexponentialGrowth :
    ∃ f : ModularForm ((⊥ : Subgroup SL(2, ℝ)).map Matrix.SpecialLinearGroup.toGL) 0,
      ¬ HasSubexponentialGrowth f :=
  ⟨{ toFun := fun z => Complex.exp (-Complex.I * z)
     slash_action_eq' := fun γ hγ => by
       rw [Subgroup.map_bot, Subgroup.mem_bot] at hγ
       subst hγ
       exact SlashAction.slash_one _ _
     holo' := mdifferentiable_exp_neg_I_mul
     bdd_at_cusps' := fun hc => by
       rw [Subgroup.map_bot] at hc
       exact (not_isCusp_bot _ hc).elim },
    not_hasSubexponentialGrowth_exp_neg_I_mul⟩

end UpperHalfPlane

namespace ModularForm

/-- In `M_*(SL(2, ℤ))`, `Δ = (E₄³ - E₆²)/1728`, with `Δ` in degree `12`. -/
theorem gradedRing_discriminant :
    (DirectSum.of (ModularForm 𝒮ℒ) 12 CuspForm.discriminant : GradedRing 𝒮ℒ) =
      (1 / 1728 : ℂ) • (DirectSum.of (ModularForm 𝒮ℒ) 4 E₄ ^ 3 -
        DirectSum.of (ModularForm 𝒮ℒ) 6 E₆ ^ 2) :=
  discriminant_eq_E₄_cube_sub_E₆_sq_graded

/-- In `M_*(SL(2, ℤ))` weights add: `E₄ · E₆` lies in degree `4 + 6`. -/
theorem gradedRing_of_mul_of :
    (DirectSum.of (ModularForm 𝒮ℒ) 4 E₄ * DirectSum.of (ModularForm 𝒮ℒ) 6 E₆ : GradedRing 𝒮ℒ) =
      DirectSum.of (ModularForm 𝒮ℒ) (4 + 6) (E₄.mul E₆) :=
  DirectSum.of_mul_of _ _

/-- Degenerate case: in `M_*(SL(2, ℤ))` every component of negative weight vanishes. -/
theorem gradedRing_apply_of_neg (x : GradedRing 𝒮ℒ) (k : ℤ) (hk : k < 0) : x k = 0 := by
  ext z
  exact congrFun (ModularFormClass.levelOne_neg_weight_eq_zero hk (x k)) z

/-- `Δ` is a cusp form of weight `12`: `Δ = q + ⋯`, its constant term is `0`. -/
theorem discriminant_qExpansion_coeff_zero_one :
    IsCuspForm (CuspForm.toModularFormₗ CuspForm.discriminant) ∧
      (qExpansion 1 (CuspForm.toModularFormₗ CuspForm.discriminant)).coeff 0 = 0 ∧
      (qExpansion 1 (CuspForm.toModularFormₗ CuspForm.discriminant)).coeff 1 = 1 := by
  have hc := CuspForm.isCuspForm_toModularFormₗ CuspForm.discriminant
  exact ⟨hc, (isCuspForm_iff_coeffZero_eq_zero _).1 hc, discriminant_qExpansion_coeff_one⟩

/-- Every level-one modular form of weight `k ∈ ℕ` is a modular form of weight `k` and multiplier
`i^k` for `Γ₀(1)` (so multiplier `-1`, not `1`, for `k ≡ 2 mod 4`). -/
theorem isModularFormWithMultiplier_of_levelOne {k : ℕ} (f : ModularForm 𝒮ℒ k) :
    IsModularFormWithMultiplier 1 k (Complex.I ^ k) f := by
  have ha := ModularFormClass.analyticAt_cuspFunction_zero f one_pos one_mem_strictPeriods_SL
  refine ⟨ModularFormClass.holo f, fun z => ?_, ⟨⟨one_pos, ?_, ha.meromorphicAt⟩,
    ha.meromorphicOrderAt_nonneg⟩⟩
  · have hf : SlashInvariantFormClass (ModularForm 𝒮ℒ k) Γ(1) k :=
      Gamma_one_coe_eq_SL ▸ (inferInstance : SlashInvariantFormClass (ModularForm 𝒮ℒ k) 𝒮ℒ k)
    have h := slash_action_eqn_SL'' f (mem_Gamma_one ModularGroup.S) z
    simp only [ModularGroup.denom_S] at h
    rw [h, Complex.ofReal_natCast, Complex.cpow_natCast, div_pow, zpow_natCast]
    have hI : Complex.I ^ k ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
    field_simp
  · exact SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_SL

/-- The constant `1` is not a modular form of weight `1` and multiplier `1` for `Γ₀(1)`: at
`z = 2i` the inversion law would read `1 = 2`. -/
theorem not_isModularFormWithMultiplier_const :
    ¬ IsModularFormWithMultiplier 1 1 1 fun _ : ℍ => (1 : ℂ) := by
  intro h
  have h2 := h.apply_S_smul ⟨2 * Complex.I, by simp⟩
  change (1 : ℂ) = 1 * ((2 * Complex.I) / Complex.I) ^ (((1 : ℝ)) : ℂ) * 1 at h2
  rw [mul_div_cancel_right₀ _ Complex.I_ne_zero, Complex.ofReal_one, Complex.cpow_one] at h2
  norm_num at h2

/-- Degenerate case: `0` is a modular form of every weight `k` and multiplier `C` for `Γ₀(λ)`
exactly when `λ > 0` (its `q`-expansion is `0`, of order `⊤`). -/
theorem isModularFormWithMultiplier_zero_iff (lam k : ℝ) (C : ℂ) :
    IsModularFormWithMultiplier lam k C (0 : ℍ → ℂ) ↔ 0 < lam := by
  refine ⟨fun h => h.isHolomorphicAtImInfty.pos, fun hlam => ?_⟩
  have hev : cuspFunction lam (0 : ℍ → ℂ) =ᶠ[𝓝[≠] 0] 0 := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    rw [cuspFunction, Function.Periodic.cuspFunction_eq_of_nonzero _ _ hq]
    rfl
  refine ⟨mdifferentiable_const, fun z => by simp, ⟨⟨hlam, fun _ => rfl, ?_⟩, ?_⟩⟩
  · exact analyticAt_const.meromorphicAt.congr hev.symm
  · rw [meromorphicOrderAt_eq_top_iff.2 hev]
    exact le_top

end ModularForm
