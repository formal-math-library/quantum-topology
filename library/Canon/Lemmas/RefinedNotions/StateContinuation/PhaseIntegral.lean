import Canon.Lemmas.AndersenKashaev.Decay
import Canon.Lemmas.AndersenKashaev.Parameter
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Integrals of a quadratic phase times functions of single variables

On a finite-dimensional real space `E` let `u i` be linear forms without a common zero but the
origin.  A quadratic phase times functions `exp (p i x) * f i (x + i h i)` of `x = u i r` is
integrable over `r` if these functions decay exponentially.  The integral is holomorphic in the
parameters `p`, `h`, and a translation of the contour changes the parameters and multiplies it by an
explicit factor.

## Main definitions

* `RefinedNotions.StateContinuation.HasDecay`: exponential decay on a region of parameters.
* `RefinedNotions.StateContinuation.phaseIntegral`: the integral.

## Main results

* `RefinedNotions.StateContinuation.differentiableAt_phaseIntegral`
* `RefinedNotions.StateContinuation.phaseIntegral_add`
-/

noncomputable section

open Complex MeasureTheory Filter Topology Finset
open scoped Real

namespace RefinedNotions.StateContinuation

/-- The function `exp (p x) f (x + i h)` of a real variable `x`. -/
def factor (f : ℂ → ℂ) (p h : ℂ) (x : ℝ) : ℂ :=
  exp (p * x) * f (x + h * I)

/-- For the real parameters `(p, h)` of the region `D` the function `exp (p x) f (x + i h)` of `x`
decays exponentially, locally uniformly in the parameters, and `f` is holomorphic at the height
`h`. -/
structure HasDecay (D : Set (ℝ × ℝ)) (f : ℂ → ℂ) : Prop where
  isOpen : IsOpen D
  differentiableAt : ∀ d ∈ D, ∀ x : ℝ, DifferentiableAt ℂ f (x + d.2 * I)
  bound : ∀ d₀ ∈ D, ∃ κ C : ℝ, 0 < κ ∧ ∀ᶠ d in 𝓝 d₀, ∀ x : ℝ,
    Real.exp (d.1 * x) * ‖f (x + d.2 * I)‖ ≤ C * Real.exp (-κ * |x|)

variable {f : ℂ → ℂ} {D : Set (ℝ × ℝ)}

/-- The imaginary parts of the parameters give a phase and a translation. -/
theorem norm_factor (f : ℂ → ℂ) (p h : ℂ) (x : ℝ) : ‖factor f p h x‖ =
    Real.exp (p.re * h.im) * (Real.exp (p.re * (x - h.im)) *
      ‖f ((x - h.im : ℝ) + h.re * I)‖) := by
  have e : (x : ℂ) + h * I = (x - h.im : ℝ) + h.re * I := by
    apply Complex.ext <;> simp [sub_eq_add_neg]
  rw [factor, norm_mul, norm_exp, e, ← mul_assoc, ← Real.exp_add]
  congr 2
  simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  ring

/-- Exponential decay, locally uniform in complex parameters. -/
theorem HasDecay.exists_norm_factor_le (hf : HasDecay D f) {p h : ℂ} (hd : (p.re, h.re) ∈ D) :
    ∃ κ C : ℝ, 0 < κ ∧ ∀ᶠ q : ℂ × ℂ in 𝓝 (p, h), ∀ x : ℝ,
      ‖factor f q.1 q.2 x‖ ≤ C * Real.exp (-κ * |x|) := by
  obtain ⟨κ, C, hκ, hC⟩ := hf.bound _ hd
  set A : ℝ := |p.re| + 1
  set B : ℝ := |h.im| + 1
  have hcont : Tendsto (fun q : ℂ × ℂ => (q.1.re, q.2.re)) (𝓝 (p, h)) (𝓝 (p.re, h.re)) :=
    (by fun_prop : Continuous fun q : ℂ × ℂ => (q.1.re, q.2.re)).tendsto _
  have hA : ∀ᶠ q : ℂ × ℂ in 𝓝 (p, h), |q.1.re| < A :=
    (by fun_prop : Continuous fun q : ℂ × ℂ => |q.1.re|).continuousAt.eventually_lt_const
      (lt_add_one _)
  have hB : ∀ᶠ q : ℂ × ℂ in 𝓝 (p, h), |q.2.im| < B :=
    (by fun_prop : Continuous fun q : ℂ × ℂ => |q.2.im|).continuousAt.eventually_lt_const
      (lt_add_one _)
  refine ⟨κ, Real.exp (A * B + κ * B) * C, hκ, ?_⟩
  filter_upwards [hcont.eventually hC, hA, hB] with q h1 h2 h3 x
  have hC0 : 0 ≤ C := by
    have := (by positivity : (0 : ℝ) ≤ _).trans (h1 0)
    simpa using this
  have h4 : q.1.re * q.2.im ≤ A * B := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    gcongr
  have h5 : -κ * |x - q.2.im| ≤ κ * B + -κ * |x| := by
    have h6 : |x| - |q.2.im| ≤ |x - q.2.im| := abs_sub_abs_le_abs_sub _ _
    nlinarith
  calc ‖factor f q.1 q.2 x‖ ≤ Real.exp (A * B) * (C * Real.exp (κ * B + -κ * |x|)) := by
        rw [norm_factor]
        refine mul_le_mul (Real.exp_le_exp.2 h4) ((h1 _).trans ?_) (by positivity)
          (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h5) hC0
    _ = _ := by rw [Real.exp_add, Real.exp_add]; ring

/-- The function is holomorphic in the parameters and the variable. -/
theorem HasDecay.differentiableAt_apply (hf : HasDecay D f) {p h : ℂ} (hd : (p.re, h.re) ∈ D)
    (x : ℝ) : DifferentiableAt ℂ f (x + h * I) := by
  have e : (x : ℂ) + h * I = (x - h.im : ℝ) + h.re * I := by
    apply Complex.ext <;> simp [sub_eq_add_neg]
  rw [e]
  exact hf.differentiableAt _ hd _

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The quadratic phase `exp (i β(r, r))` times the functions of the forms `u i`. -/
def phaseIntegrand (β : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (u : ι → E →ₗ[ℝ] ℝ) (f : ι → ℂ → ℂ) (p h : ι → ℂ)
    (r : E) : ℂ :=
  exp (β r r * I) * ∏ i, factor (f i) (p i) (h i) (u i r)

variable [MeasurableSpace E]

/-- The integral of a quadratic phase times functions of the forms `u i`. -/
def phaseIntegral (μ : Measure E) (β : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (u : ι → E →ₗ[ℝ] ℝ) (f : ι → ℂ → ℂ)
    (p h : ι → ℂ) : ℂ :=
  ∫ r, phaseIntegrand β u f p h r ∂μ

variable [FiniteDimensional ℝ E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  (β : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) {u : ι → E →ₗ[ℝ] ℝ} {f : ι → ℂ → ℂ} {D : ι → Set (ℝ × ℝ)}

/-- Exponential decay in all the forms is integrable. -/
theorem integrable_exp_neg_sum (hu : ∀ r, (∀ i, u i r = 0) → r = 0) {κ : ℝ} (hκ : 0 < κ) :
    Integrable (fun r => Real.exp (-κ * ∑ i, |u i r|)) μ := by
  obtain ⟨c, hc, hle⟩ := AndersenKashaev.exists_mul_norm_le (Φ := fun r : E => ∑ i, |u i r|)
    (continuous_finsetSum _ fun i _ => (u i).continuous_of_finiteDimensional.abs)
    (fun a ha r => by simp [mul_sum, abs_mul, abs_of_nonneg ha]) fun r hr => by
      obtain ⟨i, hi⟩ := not_forall.1 fun h => hr (hu r h)
      exact sum_pos' (fun _ _ => abs_nonneg _) ⟨i, mem_univ i, abs_pos.2 hi⟩
  refine (AndersenKashaev.integrable_exp_neg_mul_norm μ (mul_pos hκ hc)).mono'
    (Continuous.aestronglyMeasurable ?_) (Eventually.of_forall fun r => ?_)
  · have : ∀ i, Continuous (u i) := fun i => (u i).continuous_of_finiteDimensional
    fun_prop
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left (hle r) hκ.le
    linarith

omit [MeasurableSpace E] [BorelSpace E] in
theorem continuous_phaseIntegrand (hf : ∀ i, HasDecay (D i) (f i)) {p h : ι → ℂ}
    (hd : ∀ i, ((p i).re, (h i).re) ∈ D i) : Continuous (phaseIntegrand β u f p h) := by
  have hu : ∀ i, Continuous (u i) := fun i => (u i).continuous_of_finiteDimensional
  have hβ : Continuous fun r => β r r := by
    have h : Continuous (LinearMap.toContinuousLinearMap
        ((LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] E →L[ℝ] ℝ).toLinearMap ∘ₗ β)) :=
      ContinuousLinearMap.continuous _
    exact h.clm_apply continuous_id
  refine Continuous.mul ((continuous_ofReal.comp hβ).mul continuous_const).cexp
    (continuous_finsetProd _ fun i _ => ?_)
  refine Continuous.mul (by fun_prop) (continuous_iff_continuousAt.2 fun r => ?_)
  exact ((hf i).differentiableAt_apply (hd i) (u i r)).continuousAt.comp
    (f := fun r => ((u i r : ℝ) : ℂ) + h i * I) (by fun_prop)

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The integrand decays exponentially, locally uniformly in the parameters. -/
theorem exists_norm_phaseIntegrand_le (hf : ∀ i, HasDecay (D i) (f i)) {p h : ι → ℂ}
    (hd : ∀ i, ((p i).re, (h i).re) ∈ D i) :
    ∃ κ C : ℝ, 0 < κ ∧ ∀ᶠ q : (ι → ℂ) × (ι → ℂ) in 𝓝 (p, h), ∀ r : E,
      ‖phaseIntegrand β u f q.1 q.2 r‖ ≤ C * Real.exp (-κ * ∑ i, |u i r|) := by
  choose κ C hκ hC using fun i => (hf i).exists_norm_factor_le (hd i)
  obtain ⟨m, hm, hmκ⟩ : ∃ m : ℝ, 0 < m ∧ ∀ i, m ≤ κ i := by
    rcases isEmpty_or_nonempty ι with _ | _
    · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_min κ
      exact ⟨κ i₀, hκ i₀, hi₀⟩
  have hev : ∀ᶠ q : (ι → ℂ) × (ι → ℂ) in 𝓝 (p, h), ∀ i, ∀ x : ℝ,
      ‖factor (f i) (q.1 i) (q.2 i) x‖ ≤ C i * Real.exp (-κ i * |x|) :=
    eventually_all.2 fun i => ((by fun_prop : Continuous fun q : (ι → ℂ) × (ι → ℂ) =>
      (q.1 i, q.2 i)).tendsto (p, h)).eventually (hC i)
  refine ⟨m, ∏ i, C i, hm, hev.mono fun q hq r => ?_⟩
  rw [phaseIntegrand, norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_prod, mul_sum, Real.exp_sum,
    ← prod_mul_distrib]
  refine prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => (hq i _).trans ?_
  have hC0 : 0 ≤ C i := by
    have := (norm_nonneg _).trans (hq i 0)
    simpa using this
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC0
  nlinarith [hmκ i, abs_nonneg (u i r)]

/-- The integrand is integrable. -/
theorem integrable_phaseIntegrand (hu : ∀ r, (∀ i, u i r = 0) → r = 0)
    (hf : ∀ i, HasDecay (D i) (f i)) {p h : ι → ℂ} (hd : ∀ i, ((p i).re, (h i).re) ∈ D i) :
    Integrable (phaseIntegrand β u f p h) μ := by
  obtain ⟨κ, C, hκ, hC⟩ := exists_norm_phaseIntegrand_le β (u := u) hf hd
  exact ((integrable_exp_neg_sum μ hu hκ).const_mul C).mono'
    (continuous_phaseIntegrand β hf hd).aestronglyMeasurable (Eventually.of_forall hC.self_of_nhds)

/-- **The integral is holomorphic in the parameters.** -/
theorem differentiableAt_phaseIntegral (hu : ∀ r, (∀ i, u i r = 0) → r = 0)
    (hf : ∀ i, HasDecay (D i) (f i)) {p h : ℂ → ι → ℂ} (hp : Differentiable ℂ p)
    (hh : Differentiable ℂ h) {s : ℂ} (hd : ∀ i, ((p s i).re, (h s i).re) ∈ D i) :
    DifferentiableAt ℂ (fun s => phaseIntegral μ β u f (p s) (h s)) s := by
  obtain ⟨κ, C, hκ, hC⟩ := exists_norm_phaseIntegrand_le β (u := u) hf hd
  have hev : ∀ᶠ s' in 𝓝 s, (∀ i, ((p s' i).re, (h s' i).re) ∈ D i) ∧
      ∀ r : E, ‖phaseIntegrand β u f (p s') (h s') r‖ ≤ C * Real.exp (-κ * ∑ i, |u i r|) := by
    refine (eventually_all.2 fun i => ?_).and
      ((hp.continuous.prodMk hh.continuous).continuousAt.eventually hC)
    have hc : Continuous fun s' => ((p s' i).re, (h s' i).re) := by
      have := hp.continuous
      have := hh.continuous
      fun_prop
    exact hc.continuousAt.eventually ((hf i).isOpen.mem_nhds (hd i))
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine AndersenKashaev.differentiableAt_integral_of_dominated hρ
    (fun s' hs' => (continuous_phaseIntegrand β hf (hball s' hs').1).aestronglyMeasurable)
    ((integrable_exp_neg_sum μ hu hκ).const_mul C) fun r s' hs' => ⟨?_, (hball s' hs').2 r⟩
  have hp' : ∀ i, DifferentiableAt ℂ (fun s => p s i) s' := fun i =>
    differentiableAt_pi.1 (hp s') i
  have hh' : ∀ i, DifferentiableAt ℂ (fun s => h s i) s' := fun i =>
    differentiableAt_pi.1 (hh s') i
  refine DifferentiableAt.const_mul (DifferentiableAt.fun_finsetProd fun i _ => ?_) _
  refine DifferentiableAt.mul ((hp' i).mul_const _).cexp ?_
  exact DifferentiableAt.comp (g := f i) s'
    ((hf i).differentiableAt_apply ((hball s' hs').1 i) (u i r)) (((hh' i).mul_const _).const_add _)

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- A translation of the variable changes the parameters. -/
theorem phaseIntegrand_add_smul {ρ : E} {p' : ι → ℝ}
    (hρ : ∀ r, ∑ i, p' i * u i r = -(β r ρ + β ρ r)) (p h : ι → ℂ) (σ : ℝ) (r : E) :
    phaseIntegrand β u f p h (r + σ • ρ) =
      exp (σ ^ 2 * β ρ ρ * I + σ * ∑ i, p i * u i ρ) *
        phaseIntegrand β u f (fun i => p i - σ * p' i * I) (fun i => h i - σ * u i ρ * I) r := by
  have h1 : ∀ i, factor (f i) (p i) (h i) (u i (r + σ • ρ)) =
      exp (σ * (p i * u i ρ) + σ * (p' i * u i r : ℝ) * I) *
        factor (f i) (p i - σ * p' i * I) (h i - σ * u i ρ * I) (u i r) := fun i => by
    rw [factor, factor, ← mul_assoc, ← exp_add]
    congr 2
    · simp only [map_add, map_smul, smul_eq_mul]
      push_cast
      ring
    · simp only [map_add, map_smul, smul_eq_mul]
      push_cast
      linear_combination (σ * u i ρ : ℂ) * I_sq
  have h2 : β (r + σ • ρ) (r + σ • ρ) = β r r + σ * (β r ρ + β ρ r) + σ ^ 2 * β ρ ρ := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  rw [phaseIntegrand, phaseIntegrand, prod_congr rfl fun i _ => h1 i, prod_mul_distrib, ← exp_sum,
    ← mul_assoc, ← mul_assoc, ← exp_add, ← exp_add, sum_add_distrib, ← mul_sum, ← sum_mul,
    ← mul_sum, ← ofReal_sum, hρ, h2]
  congr 2
  push_cast
  ring

/-- **Translation of the contour.**  An imaginary translation by `ρ` changes the parameters and
multiplies the integral by an explicit factor, if the parameters stay in the regions of decay. -/
theorem phaseIntegral_add (hu : ∀ r, (∀ i, u i r = 0) → r = 0) (hf : ∀ i, HasDecay (D i) (f i))
    (hD : ∀ i, Convex ℝ (D i)) {ρ : E} {p' : ι → ℝ}
    (hρ : ∀ r, ∑ i, p' i * u i r = -(β r ρ + β ρ r)) {p h : ι → ℂ}
    (h0 : ∀ i, ((p i).re, (h i).re) ∈ D i)
    (h1 : ∀ i, ((p i).re + p' i, (h i).re + u i ρ) ∈ D i) :
    phaseIntegral μ β u f p h = exp ((∑ i, p i * u i ρ - β ρ ρ) * I) *
      phaseIntegral μ β u f (fun i => p i + p' i) (fun i => h i + u i ρ) := by
  set P : ℂ → ι → ℂ := fun s i => p i + s * p' i
  set H : ℂ → ι → ℂ := fun s i => h i + s * u i ρ
  set S : Set ℂ := {s | ∀ i, ((P s i).re, (H s i).re) ∈ D i}
  have hre : ∀ s i, ((P s i).re, (H s i).re) =
      ((p i).re, (h i).re) + s.re • ((p' i, u i ρ) : ℝ × ℝ) := fun s i => by
    simp [P, H]
  have hSc : Convex ℝ S := by
    intro s hs t ht a b ha hb hab i
    have e : ((P (a • s + b • t) i).re, (H (a • s + b • t) i).re) =
        a • ((P s i).re, (H s i).re) + b • ((P t i).re, (H t i).re) := by
      rw [hre, hre, hre, smul_add, smul_add, smul_smul, smul_smul, add_add_add_comm, ← add_smul,
        ← add_smul, hab, one_smul]
      simp
    rw [e]
    exact hD i (hs i) (ht i) ha hb hab
  have hSo : IsOpen S := by
    simp only [S, Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun i => (hf i).isOpen.preimage ?_
    simp only [P, H]
    fun_prop
  set F : ℂ → ℂ := fun s => exp ((s * ∑ i, p i * u i ρ - s ^ 2 * β ρ ρ) * I) *
    phaseIntegral μ β u f (P s) (H s) with hF
  have hFS : AnalyticOnNhd ℂ F S := DifferentiableOn.analyticOnNhd (fun s hs => by
    refine DifferentiableAt.differentiableWithinAt (DifferentiableAt.mul (by fun_prop) ?_)
    exact differentiableAt_phaseIntegral μ β hu hf (by simp only [P]; fun_prop)
      (by simp only [H]; fun_prop) hs) hSo
  have hline : ∀ σ : ℝ, F (-σ * I) = F 0 := fun σ => by
    have h2 : ∫ r, phaseIntegrand β u f p h (r + σ • ρ) ∂μ = phaseIntegral μ β u f p h :=
      integral_add_right_eq_self (phaseIntegrand β u f p h) (σ • ρ)
    simp only [phaseIntegrand_add_smul β hρ, integral_const_mul] at h2
    have e1 : P (-σ * I) = fun i => p i - σ * p' i * I := by
      funext i
      simp only [P]
      ring
    have e2 : H (-σ * I) = fun i => h i - σ * u i ρ * I := by
      funext i
      simp only [H]
      ring
    have e3 : F 0 = phaseIntegral μ β u f p h := by simp [hF, P, H]
    rw [e3, ← h2, hF]
    simp only [e1, e2, phaseIntegral]
    congr 2
    linear_combination (-(σ * ∑ i, p i * u i ρ : ℂ) - σ ^ 2 * β ρ ρ * I) * I_sq
  have h0S : (0 : ℂ) ∈ S := fun i => by simpa [hre] using h0 i
  have h1S : (1 : ℂ) ∈ S := fun i => by simpa [hre] using h1 i
  have hfreq : ∃ᶠ s in 𝓝[≠] (0 : ℂ), F s = F 0 := by
    refine Tendsto.frequently (f := fun σ : ℝ => -(σ : ℂ) * I) (l₁ := 𝓝[≠] 0) ?_
      (Eventually.frequently (Eventually.of_forall hline))
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun σ hσ => ?_⟩
    · exact ((by fun_prop : Continuous fun σ : ℝ => -(σ : ℂ) * I).tendsto' 0 0 (by simp)).mono_left
        nhdsWithin_le_nhds
    · simpa using hσ
  have key := hFS.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const hSc.isPreconnected h0S
    hfreq h1S
  simpa [hF, P, H] using key.symm

end RefinedNotions.StateContinuation

end
