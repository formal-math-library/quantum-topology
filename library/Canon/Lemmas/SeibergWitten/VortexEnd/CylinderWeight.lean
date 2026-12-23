/-
A weighted inequality for the Cauchy-Riemann operator on a cylinder.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.CylinderInequality
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Wirtinger
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A weighted inequality on the cylinder

On sections of a flat line bundle over the cylinder with compact support, the operator `∂` is
bounded below for the weights `∏ (1 + ρ exp (-(μ i s)))`, with one constant for all `ρ`. Off a few
intervals of bounded length each weight is close to an exponential function, and we assume that no
exponent that occurs lies in the spectrum of the circle.

## Main results

* `SeibergWitten.VortexEnd.exists_integral_weight_le`: the inequality.
-/

open Complex Filter MeasureTheory Set StableMappingClass.Moduli
open scoped ContDiff Real

noncomputable section

namespace SeibergWitten.VortexEnd

variable {τ : ℝ} {n : ℕ} {μ : Fin n → ℝ}

/-- The share of the exponential in a factor of the weight. -/
def weightShare (μ ρ s : ℝ) : ℝ := 1 - (1 + ρ * Real.exp (-(μ * s)))⁻¹

/-- The share lies between zero and one. -/
theorem weightShare_mem_Icc (μ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (s : ℝ) : weightShare μ ρ s ∈ Icc 0 1 := by
  have h1 : 1 ≤ 1 + ρ * Real.exp (-(μ * s)) := le_add_of_nonneg_right (by positivity)
  exact ⟨sub_nonneg.2 (inv_le_one_of_one_le₀ h1), sub_le_self _ (by positivity)⟩

/-- The logarithmic derivative of the weight. -/
theorem hasDerivAt_weight (μ : Fin n → ℝ) {ρ : ℝ} (hρ : 0 < ρ) (s : ℝ) :
    HasDerivAt (fun s => ∏ i, (1 + ρ * Real.exp (-(μ i * s))))
      (-(∑ i, μ i * weightShare (μ i) ρ s) * ∏ i, (1 + ρ * Real.exp (-(μ i * s)))) s := by
  have h1 (i : Fin n) : HasDerivAt (fun s => 1 + ρ * Real.exp (-(μ i * s)))
      (-(μ i * weightShare (μ i) ρ s) * (1 + ρ * Real.exp (-(μ i * s)))) s := by
    have h2 := ((((hasDerivAt_id s).const_mul (μ i)).fun_neg).exp.const_mul ρ).const_add 1
    have h3 : 1 + ρ * Real.exp (-(μ i * s)) ≠ 0 := by positivity
    convert! h2 using 1
    rw [weightShare]
    field_simp
    simp
    ring
  convert! HasDerivAt.finsetProd (u := Finset.univ) fun i _ => h1 i using 1
  · ext s
    simp
  · rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    ring

/-- The weight is logarithmically convex. -/
theorem monotone_weightShare (hμ : ∀ i, 0 < μ i) {ρ : ℝ} (hρ : 0 < ρ) :
    Monotone fun s => -∑ i, μ i * weightShare (μ i) ρ s := by
  refine fun s t hst => neg_le_neg (Finset.sum_le_sum fun i _ => ?_)
  have := hμ i
  rw [weightShare, weightShare]
  gcongr

/-- The logarithmic derivative of the weight is smooth. -/
theorem contDiff_weightShare (μ : Fin n → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ContDiff ℝ ∞ fun s => -∑ i, μ i * weightShare (μ i) ρ s := by
  have h1 (i : Fin n) (s : ℝ) : 1 + ρ * Real.exp (-(μ i * s)) ≠ 0 := by positivity
  refine (ContDiff.sum fun i _ => contDiff_const.mul
    (contDiff_const.sub (ContDiff.inv ?_ (h1 i)))).neg
  fun_prop

/-- Among enough translates of a point there is one where each factor of the weight is close to a
constant or to an exponential. -/
theorem exists_weightShare_le (hμ : ∀ i, 0 < μ i) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ ρ s : ℝ, 0 < ρ → ∃ j ∈ Finset.range (n + 1),
      ∀ i, weightShare (μ i) ρ (s + j * L) ≤ δ ∨ 1 - δ ≤ weightShare (μ i) ρ (s + j * L) := by
  have h1 : ∀ᶠ L in atTop, ∀ i, 1 ≤ δ * δ * Real.exp (μ i * L) := by
    refine eventually_all.2 fun i => ?_
    filter_upwards [(Real.tendsto_exp_atTop.comp
      (tendsto_id.const_mul_atTop (hμ i))).eventually_ge_atTop (1 / (δ * δ))] with L hL
    rwa [div_le_iff₀' (by positivity)] at hL
  obtain ⟨L, hL, hL0⟩ := (h1.and (eventually_ge_atTop 0)).exists
  refine ⟨L, hL0, fun ρ s hρ => ?_⟩
  by_contra! h2
  choose f hf hf1 using fun j : Fin (n + 1) => h2 j (Finset.mem_range.2 j.2)
  -- no factor is in between at two translates
  have h3 (j k : Fin (n + 1)) (hjk : j < k) : f j ≠ f k := by
    intro h4
    have h5 := hf1 j
    have h6 := hf k
    rw [← h4] at h6
    have h7 := hL (f j)
    have h8 := hμ (f j)
    rw [weightShare] at h5 h6
    generalize f j = i at *
    have h9 : (j : ℝ) + 1 ≤ k := mod_cast hjk
    set X := ρ * Real.exp (-(μ i * (s + j * L))) with hX
    set Y := ρ * Real.exp (-(μ i * (s + k * L))) with hY
    have hX0 : 0 < X := by positivity
    have hY0 : 0 < Y := by positivity
    have h10 : δ * (1 + X) < 1 := by
      have h11 : δ < (1 + X)⁻¹ := by linarith
      rwa [lt_inv_comm₀ hδ (by positivity), ← one_div, lt_div_iff₀ hδ, mul_comm] at h11
    have h11 : δ < Y := by
      have h12 : (1 + Y)⁻¹ < 1 - δ := by linarith
      rw [inv_lt_iff_one_lt_mul₀ (by positivity)] at h12
      nlinarith
    have h12 : Y * Real.exp (μ i * L) ≤ X := by
      rw [hX, hY, mul_assoc, ← Real.exp_add]
      gcongr
      nlinarith [mul_le_mul_of_nonneg_left h9 (mul_nonneg h8.le hL0)]
    have h13 := mul_le_mul_of_nonneg_right h11.le (Real.exp_pos (μ i * L)).le
    nlinarith
  obtain ⟨j, k, hjk, h4⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  rcases lt_or_gt_of_ne hjk with h5 | h5
  exacts [h3 j k h5 h4, h3 k j h5 h4.symm]

/-- The exponents of the weight avoid the spectrum of the circle at these points. -/
theorem exists_le_norm_exp_sub_one {θ : ℝ} (hτ : 0 < τ) (hμ : ∀ i, 0 < μ i)
    (h : ∀ (A : Finset (Fin n)) (N : ℤ), τ * ∑ i ∈ A, μ i ≠ θ + 2 * π * N) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ x : Fin n → ℝ, (∀ i, x i ∈ Icc 0 1) →
      (∀ i, x i ≤ δ ∨ 1 - δ ≤ x i) →
        c ≤ ‖exp (-((-(∑ i, μ i * x i) : ℝ) * τ * I)) * exp (-(θ * I)) - 1‖ := by
  set p : Finset (Fin n) → ℝ := fun A => ‖exp (I * (τ * ∑ i ∈ A, μ i - θ : ℝ)) - 1‖ with hp
  have hp0 (A : Finset (Fin n)) : 0 < p A := by
    refine norm_pos_iff.2 (sub_ne_zero.2 fun h1 => ?_)
    obtain ⟨N, hN⟩ := exp_eq_one_iff.1 h1
    refine h A N ?_
    have h2 : ((τ * ∑ i ∈ A, μ i - θ : ℝ) : ℂ) = (N * (2 * π) : ℝ) := by
      refine mul_left_cancel₀ I_ne_zero (hN.trans ?_)
      push_cast
      ring
    rw [ofReal_inj] at h2
    linarith
  obtain ⟨A₀, hA₀⟩ := Finite.exists_min p
  set M := τ * ∑ i, μ i with hM
  have hM0 : 0 ≤ M := mul_nonneg hτ.le (Finset.sum_nonneg fun i _ => (hμ i).le)
  have hA0 := hp0 A₀
  refine ⟨p A₀ / 2, p A₀ / 2 / (M + 1), by positivity, by positivity, fun x hx hxδ => ?_⟩
  set δ := p A₀ / 2 / (M + 1) with hδ
  have hMδ : M * δ ≤ p A₀ / 2 := by
    rw [hδ, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  set A := Finset.univ.filter fun i => 1 - δ ≤ x i with hA
  set a := τ * ∑ i, μ i * x i - θ with ha
  set b := τ * ∑ i ∈ A, μ i - θ with hb
  have h1 : |b - a| ≤ M * δ := by
    have h2 : b - a = τ * ∑ i, μ i * ((if 1 - δ ≤ x i then 1 else 0) - x i) := by
      simp only [ha, hb, hA, Finset.sum_filter, mul_sub, mul_ite, mul_one, mul_zero,
        Finset.sum_sub_distrib]
      ring
    rw [h2, abs_mul, abs_of_pos hτ, hM, mul_assoc, Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => ?_)) hτ.le
    rw [abs_mul, abs_of_pos (hμ i)]
    refine mul_le_mul_of_nonneg_left ?_ (hμ i).le
    have h3 := hx i
    split_ifs with h4
    · rw [abs_of_nonneg (by linarith [h3.2])]
      linarith
    · rw [zero_sub, abs_neg, abs_of_nonneg h3.1]
      exact (hxδ i).resolve_right h4
  have h2 : exp (-((-(∑ i, μ i * x i) : ℝ) * τ * I)) * exp (-(θ * I)) = exp (I * a) := by
    rw [← exp_add, ha]
    congr 1
    push_cast
    ring
  have h3 : exp (I * b) - exp (I * a) = exp (I * a) * (exp (I * (b - a : ℝ)) - 1) := by
    rw [mul_sub, mul_one, ← exp_add]
    congr 2
    push_cast
    ring
  have h4 : ‖exp (I * b) - exp (I * a)‖ ≤ |b - a| := by
    rw [h3, norm_mul, norm_exp_I_mul_ofReal, one_mul]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  rw [h2]
  have h5 := norm_sub_le_norm_sub_add_norm_sub (exp (I * b)) (exp (I * a)) 1
  have h6 := hA₀ A
  simp only [hp] at h6 hMδ ⊢
  linarith

/-- A weighted inequality for a weight whose exponents avoid the spectrum of the circle on many
circles and do not decrease faster than `ε`. -/
theorem integral_weight_le {w l : ℝ → ℝ} {f : ℂ → ℂ} {R c L θ ε K : ℝ} (hτ : 0 < τ) (hc : 0 < c)
    (hL : 0 ≤ L) (hw0 : ∀ s, 0 < w s) (hwc : ContDiff ℝ ∞ w) (hwl : ∀ s, HasDerivAt w (l s * w s) s)
    (hlc : ContDiff ℝ ∞ l) (hl : ∀ s, -ε ≤ deriv l s) (hf : ContDiff ℝ ∞ f)
    (hfθ : ∀ b, f (b + τ * I) = exp (-(θ * I)) * f b) (hR : ∀ b : ℂ, R ≤ |b.re| → f b = 0)
    (hs : ∀ s, ∃ j ∈ Finset.range (n + 1),
      c ≤ ‖exp (-(l (s + j * L) * τ * I)) * exp (-(θ * I)) - 1‖)
    (hK : ∑ j ∈ Finset.range (n + 1), (2 * (τ * (1 / c + 1)) ^ 2 + 2 * (j * L) ^ 2) = K)
    (hε : K * ε ≤ 1 / 2) :
    ∫ s : ℝ, ∫ t in (0 : ℝ)..τ, (w s * ‖f ⟨s, t⟩‖) ^ 2 ≤
      2 * K * ∫ s : ℝ, ∫ t in (0 : ℝ)..τ, (w s * ‖2 * wirtinger f ⟨s, t⟩‖) ^ 2 := by
  set F : ℂ → ℂ := fun b => w b.re * f b with hF
  have hFc : ContDiff ℝ ∞ F :=
    (ofRealCLM.contDiff.comp (hwc.comp reCLM.contDiff)).mul hf
  have hF0 (b : ℂ) (hb : R ≤ |b.re|) : F b = 0 := by simp [hF, hR b hb]
  have hFθ (b : ℂ) : F (b + τ * I) = exp (-(θ * I)) * F b := by
    simp only [hF, hfθ]
    simp
    ring
  have hFd : Differentiable ℝ F := hFc.differentiable (by simp)
  have hfd : Differentiable ℝ f := hf.differentiable (by simp)
  have h1 (b : ℂ) : fderiv ℝ F b 1 = l b.re * F b + w b.re * fderiv ℝ f b 1 := by
    refine ((hasDerivAt_re hFd b.re b.im).unique
      ((hwl b.re).ofReal_comp.mul (hasDerivAt_re hfd b.re b.im))).trans ?_
    simp only [hF]
    push_cast
    ring
  have h2 (b : ℂ) : fderiv ℝ F b I = w b.re * fderiv ℝ f b I :=
    (hasDerivAt_im hFd b.re b.im).unique ((hasDerivAt_im hfd b.re b.im).const_mul (w b.re : ℂ))
  set G : ℂ → ℂ := fun b => I * fderiv ℝ F b I + l b.re * F b with hG
  have h3 (b : ℂ) : ‖fderiv ℝ F b 1 - G b‖ = w b.re * ‖2 * wirtinger f b‖ := by
    have h4 : fderiv ℝ F b 1 - G b = w b.re * (2 * wirtinger f b) := by
      simp only [hG, h1, h2, wirtinger]
      ring
    rw [h4, norm_mul, norm_real, Real.norm_of_nonneg (hw0 _).le]
  have hG1 : Continuous fun b => fderiv ℝ F b I :=
    (hFc.continuous_fderiv (by simp)).clm_apply continuous_const
  have hGc : Continuous G := by
    have := hlc.continuous
    have := hFc.continuous
    fun_prop
  have hG0 (b : ℂ) (hb : R + 1 ≤ |b.re|) : G b = 0 := by
    simp [hG, fderiv_eq_zero_of_lt hF0 hb, hF0 b (by linarith)]
  have hu : ‖exp (-(θ * I))‖ = 1 := by simpa using norm_exp_ofReal_mul_I (-θ)
  have h4 := integral_sq_add_integral_sq_le hτ.le hu hFc hF0 hFθ (hlc.of_le (by simp)) hl
  have h5 (s : ℝ) : ∃ j ∈ Finset.range (n + 1), ∫ t in (0 : ℝ)..τ, ‖F ⟨s + j * L, t⟩‖ ^ 2 ≤
      (τ * (1 / c + 1)) ^ 2 * ∫ t in (0 : ℝ)..τ, ‖G ⟨s + j * L, t⟩‖ ^ 2 := by
    obtain ⟨j, hj, hδj⟩ := hs s
    have h6 : F ⟨s + j * L, τ⟩ = exp (-(θ * I)) * F ⟨s + j * L, 0⟩ := by
      rw [← hFθ]
      congr 1
      apply Complex.ext <;> simp
    have h7 := integral_sq_le_of_le_norm (G := fun t => F ⟨s + j * L, t⟩) hτ hc hδj
      (fun t => hasDerivAt_im hFd (s + j * L) t) (continuous_im_line hG1 _) h6
    exact ⟨j, hj, h7⟩
  have h8 := integral_period_sq_le hτ.le (by positivity) hL (hFc.of_le (by simp))
    (fun b hb => hF0 b (by linarith)) hGc hG0 h5
  have h6 (s t : ℝ) : w s * ‖f ⟨s, t⟩‖ = ‖F ⟨s, t⟩‖ := by
    simp only [hF]
    rw [norm_mul, norm_real, Real.norm_of_nonneg (hw0 _).le]
  have h7 (s t : ℝ) : w s * ‖2 * wirtinger f ⟨s, t⟩‖ = ‖fderiv ℝ F ⟨s, t⟩ 1 - G ⟨s, t⟩‖ :=
    (h3 ⟨s, t⟩).symm
  simp_rw [h6, h7]
  have hD : Continuous fun b => fderiv ℝ F b 1 :=
    (hFc.continuous_fderiv (by simp)).clm_apply continuous_const
  rw [integral_period (R := R) (K := fun b => ‖F b‖ ^ 2) hτ.le (hFc.continuous.norm.pow 2)
    fun b hb => by simp [hF0 b hb], integral_period (R := R + 1)
    (K := fun b => ‖fderiv ℝ F b 1 - G b‖ ^ 2) hτ.le ((hD.sub hGc).norm.pow 2)
    fun b hb => by simp [fderiv_eq_zero_of_lt hF0 hb, hG0 b hb]]
  have h9 : 0 ≤ ∫ p, ‖fderiv ℝ F ⟨p.1, p.2⟩ 1‖ ^ 2 ∂periodMeasure τ :=
    integral_nonneg fun p => by positivity
  have h10 : 0 ≤ ∫ p, ‖G ⟨p.1, p.2⟩‖ ^ 2 ∂periodMeasure τ := integral_nonneg fun p => by positivity
  have h11 : ∫ p, ‖F ⟨p.1, p.2⟩‖ ^ 2 ∂periodMeasure τ ≤
      K * ((∫ p, ‖fderiv ℝ F ⟨p.1, p.2⟩ 1 - G ⟨p.1, p.2⟩‖ ^ 2 ∂periodMeasure τ) +
        ε * ∫ p, ‖F ⟨p.1, p.2⟩‖ ^ 2 ∂periodMeasure τ) := by
    refine h8.trans ?_
    rw [← hK, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [add_mul, ← mul_assoc]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity))
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    · exact (le_add_of_nonneg_left h9).trans h4
    · exact (le_add_of_nonneg_right h10).trans h4
  have h12 := mul_le_mul_of_nonneg_right hε
    (integral_nonneg fun p => by positivity : 0 ≤ ∫ p, ‖F ⟨p.1, p.2⟩‖ ^ 2 ∂periodMeasure τ)
  linarith

/-- **A weighted inequality on the cylinder.** The constant does not depend on the size `ρ` of the
exponentials in the weight. -/
theorem exists_integral_weight_le {θ : ℝ} (hτ : 0 < τ) (hμ : ∀ i, 0 < μ i)
    (h : ∀ (A : Finset (Fin n)) (N : ℤ), τ * ∑ i ∈ A, μ i ≠ θ + 2 * π * N) :
    ∃ K : ℝ, ∀ (ρ : ℝ) (f : ℂ → ℂ), 0 < ρ → ContDiff ℝ ∞ f →
      (∀ b, f (b + τ * I) = exp (-(θ * I)) * f b) → (∃ R : ℝ, ∀ b : ℂ, R ≤ |b.re| → f b = 0) →
        ∫ s : ℝ, ∫ t in (0 : ℝ)..τ, ((∏ i, (1 + ρ * Real.exp (-(μ i * s)))) * ‖f ⟨s, t⟩‖) ^ 2 ≤
          K * ∫ s : ℝ, ∫ t in (0 : ℝ)..τ,
            ((∏ i, (1 + ρ * Real.exp (-(μ i * s)))) * ‖2 * wirtinger f ⟨s, t⟩‖) ^ 2 := by
  obtain ⟨c, δ, hc, hδ, hcδ⟩ := exists_le_norm_exp_sub_one hτ hμ h
  obtain ⟨L, hL, hLδ⟩ := exists_weightShare_le hμ hδ
  refine ⟨_, fun ρ f hρ hf hfθ ⟨R, hR⟩ => integral_weight_le (n := n) hτ hc hL
    (fun s => Finset.prod_pos fun i _ => by positivity)
    (contDiff_prod fun i _ => by fun_prop) (hasDerivAt_weight μ hρ) (contDiff_weightShare μ hρ)
    (fun s => neg_zero.trans_le (monotone_weightShare hμ hρ).deriv_nonneg) hf hfθ hR (fun s => ?_)
    rfl (by norm_num)⟩
  obtain ⟨j, hj, hδj⟩ := hLδ ρ s hρ
  exact ⟨j, hj, hcδ _ (fun i => weightShare_mem_Icc (μ i) hρ (s + j * L)) hδj⟩

end SeibergWitten.VortexEnd
