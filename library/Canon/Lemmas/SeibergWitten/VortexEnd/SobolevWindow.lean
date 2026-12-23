/-
The inequality of Sobolev along the sheets, on windows.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.FlatSobolev

/-!
# The inequality of Sobolev on windows

Norms with exponent four of functions on an end are taken over windows of bounded length. Their
squares can be integrated over all windows, and bounded by the integral of the equation of Cauchy
and Riemann along the sheets and that of the derivatives along the fibres.

## Main result

* `SeibergWitten.VortexEnd.IsSheets.exists_integral_slow_le`: the inequality for slow functions.
-/

open Complex Filter MeasureTheory Set Topology
open scoped ComplexConjugate ContDiff RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexEnd

variable {τ φ S ρ ς : ℝ} {m : ℕ} {a : Fin m → ℂ → ℂ} {p : ℂ × ℂ}

/-- Integrals over windows, and their integral over all windows. -/
theorem HasEndSupport.integral_window {G : ℂ × ℂ → ℝ} (h : HasEndSupport S G) (hG : Continuous G)
    {k : ℝ → ℝ} (hk : Continuous k) (hk' : HasCompactSupport k) (ς : ℝ) :
    Integrable (fun σ : ℝ => ∫ p in period τ, k (ς * p.1.re - σ) * G p) ∧
      ∫ σ : ℝ, ∫ p in period τ, k (ς * p.1.re - σ) * G p =
        (∫ t, k t) * ∫ p in period τ, G p := by
  have h1 := hk.integrable_of_hasCompactSupport (μ := volume) hk'
  have h2 := h.integrableOn (τ := τ) hG
  have h3 : Integrable (fun q : ℝ × ℂ × ℂ => k (ς * q.2.1.re - q.1) * G q.2)
      (volume.prod (volume.restrict (period τ))) := by
    refine (integrable_prod_iff' (Continuous.aestronglyMeasurable (by fun_prop))).2
      ⟨ae_of_all _ fun p => (h1.comp_sub_left (ς * p.1.re)).mul_const (G p), ?_⟩
    simp only [norm_mul, integral_mul_const]
    have h4 (p : ℂ × ℂ) := integral_sub_left_eq_self (fun t => ‖k t‖) volume (ς * p.1.re)
    simp only [h4]
    exact h2.norm.const_mul _
  refine ⟨h3.integral_prod_left, (integral_integral_swap h3).trans ?_⟩
  have h4 (p : ℂ × ℂ) := integral_sub_left_eq_self k volume (ς * p.1.re)
  simp only [integral_mul_const, h4, integral_const_mul]

/-- The density on a window. -/
theorem density_window_le {s f : ℂ × ℂ → ℂ} {D : ℂ × ℂ → ℝ} (hf : ContDiff ℝ ∞ f) {χ : ℝ → ℝ}
    (hχ : Differentiable ℝ χ) (hς : ς ^ 2 = 1) (σ ρ : ℝ) (p : ℂ × ℂ) :
    alongDensity s D (fun p => (χ (ς * p.1.re - σ) : ℂ) * f p) p ≤
        (2 * χ (ς * p.1.re - σ) ^ 2 + 2 * deriv χ (ς * p.1.re - σ) ^ 2) * alongDensity s D f p ∧
      acrossDensity ρ (fun p => (χ (ς * p.1.re - σ) : ℂ) * f p) p ≤
        (2 * χ (ς * p.1.re - σ) ^ 2 + 2 * deriv χ (ς * p.1.re - σ) ^ 2) * acrossDensity ρ f p := by
  set t := ς * p.1.re - σ with ht
  have h1 (v w : ℂ) : fderiv ℝ (fun p => (χ (ς * p.1.re - σ) : ℂ) * f p) p (v, w) =
      χ t * fderiv ℝ f p (v, w) + deriv χ t * (ς * v.re) * f p := by
    have h2 : HasFDerivAt (fun p : ℂ × ℂ => ς * p.1.re - σ)
        (ς • reCLM ∘L ContinuousLinearMap.fst ℝ ℂ ℂ) p :=
      ((reCLM.hasFDerivAt.comp p hasFDerivAt_fst).const_mul ς).sub_const σ
    have h3 : HasFDerivAt (fun p : ℂ × ℂ => (χ (ς * p.1.re - σ) : ℂ)) _ p :=
      ofRealCLM.hasFDerivAt.comp p ((hχ t).hasDerivAt.comp_hasFDerivAt p h2)
    refine (congrArg (fun L : ℂ × ℂ →L[ℝ] ℂ => L (v, w))
      (h3.fun_mul (hf.differentiable (by simp) p).hasFDerivAt).fderiv).trans ?_
    simp [ht]
    ring
  have h2 : fibreDeriv (fun p => (χ (ς * p.1.re - σ) : ℂ) * f p) p = χ t • fibreDeriv f p := by
    ext w
    refine (h1 0 w).trans ?_
    simp [fibreDeriv]
  have h3 : alongDeriv s (fun p => (χ (ς * p.1.re - σ) : ℂ) * f p) I p =
      χ t * alongDeriv s f I p := by
    refine (h1 I _).trans ?_
    simp [alongDeriv]
  have h4 : ‖alongDeriv s (fun p => (χ (ς * p.1.re - σ) : ℂ) * f p) 1 p‖ ^ 2 ≤
      2 * χ t ^ 2 * ‖alongDeriv s f 1 p‖ ^ 2 + 2 * deriv χ t ^ 2 * ‖f p‖ ^ 2 := by
    have h5 : alongDeriv s (fun p => (χ (ς * p.1.re - σ) : ℂ) * f p) 1 p =
        χ t * alongDeriv s f 1 p + deriv χ t * ς * f p := by
      refine (h1 1 _).trans ?_
      simp [alongDeriv]
    rw [h5]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans (add_sq_le.trans_eq ?_)
    simp only [norm_mul, norm_real, mul_pow, Real.norm_eq_abs, sq_abs, hς]
    ring
  have h5 : 0 ≤ ‖alongDeriv s f 1 p‖ ^ 2 := sq_nonneg _
  have h6 : 0 ≤ ‖alongDeriv s f I p‖ ^ 2 := sq_nonneg _
  have h7 : 0 ≤ (D p * ‖fibreDeriv f p‖) ^ 2 := sq_nonneg _
  have h8 : 0 ≤ ‖f p‖ ^ 2 := sq_nonneg _
  have h9 : 0 ≤ χ t ^ 2 := sq_nonneg _
  have h10 : 0 ≤ deriv χ t ^ 2 := sq_nonneg _
  constructor
  · simp only [alongDensity, h2, h3, norm_mul, norm_smul, norm_real, Real.norm_eq_abs, ← ht]
    simp only [mul_left_comm (D p), mul_pow, sq_abs] at h7 ⊢
    nlinarith [mul_nonneg h9 h6, mul_nonneg h9 h7, mul_nonneg h9 h8, mul_nonneg h10 h5,
      mul_nonneg h10 h6, mul_nonneg h10 h7]
  · simp only [acrossDensity, h2, norm_mul, norm_smul, norm_real, Real.norm_eq_abs, ← ht]
    simp only [mul_left_comm ρ, mul_pow, sq_abs]
    nlinarith [mul_nonneg h9 (sq_nonneg ‖fibreDeriv f p‖),
      mul_nonneg h10 (sq_nonneg ‖fibreDeriv f p‖), mul_nonneg h9 (mul_nonneg (sq_nonneg ρ) h8),
      mul_nonneg h10 (mul_nonneg (sq_nonneg ρ) h8)]

/-- The inequality of Sobolev along the sheets, on windows. -/
theorem IsSheets.exists_integral_window_le (ha : IsSheets τ φ S a) (hτ : 0 < τ)
    (χ : ContDiffBump (1 / 2 : ℝ)) : ∃ C S' : ℝ, 0 ≤ C ∧ S ≤ S' ∧ ∀ {ρ ς l : ℝ} {f : ℂ × ℂ → ℂ}
      {c : ℂ}, 1 ≤ ρ → ς ^ 2 = 1 → 0 < l → HasEndSupport S' f → ContDiff ℝ ∞ f → ‖c‖ = 1 →
      (∀ b z, f (b + τ * I, exp (-(φ * I)) * z) = c * f (b, z)) → ∃ G : ℝ → ℝ, Integrable G ∧
        (∀ σ, √(∫ p in period τ, (χ (ς * p.1.re - σ) * ‖f p‖) ^ 4) ≤ G σ) ∧
          ∫ σ, G σ ≤ C * (l * (∫ p in period τ, alongDensity (fun q => sheetSlope ρ a q.1 q.2)
            (fun q => sheetDistance ρ a q.1 q.2) f p) +
              l⁻¹ * ∫ p in period τ, acrossDensity ρ f p) := by
  obtain ⟨C, S', hC, hS', h⟩ := ha.exists_integral_pow_four_le hτ
  set k : ℝ → ℝ := fun t => 2 * χ t ^ 2 + 2 * deriv χ t ^ 2 with hk
  have hχ : ContDiff ℝ ∞ χ := χ.contDiff
  have k1 : Continuous k := (continuous_const.mul (hχ.continuous.pow 2)).add
    (continuous_const.mul ((hχ.continuous_deriv (by simp)).pow 2))
  have k2 : HasCompactSupport k := by
    refine HasCompactSupport.intro (isCompact_closedBall (1 / 2 : ℝ) χ.rOut) fun t ht => ?_
    have h1 : t ∉ tsupport χ := by rwa [χ.tsupport_eq]
    have h2 := notMem_tsupport_iff_eventuallyEq.1 h1
    simp [hk, h2.deriv_eq, h2.self_of_nhds]
  refine ⟨√C / 2 * ∫ t, k t, S', mul_nonneg (by positivity) (integral_nonneg fun t => by
    simp only [hk]
    positivity), hS', fun {ρ ς l f c} hρ hς hl hf hf' hc hper => ?_⟩
  have s1 := (ha.mono hS').contDiffOn_sheetSlope (one_pos.trans_le hρ)
  have s2 := ((ha.mono hS').contDiffOn_sheetDistance (one_pos.trans_le hρ)).1
  set s : ℂ × ℂ → ℂ := fun q => sheetSlope ρ a q.1 q.2 with hs
  set D : ℂ × ℂ → ℝ := fun q => sheetDistance ρ a q.1 q.2 with hD
  obtain ⟨A1, A2⟩ := (hf.density hf' s1 s2.continuousOn).1
  obtain ⟨B1, B2⟩ := hf.acrossDensity hf' ρ
  obtain ⟨A3, A4⟩ := A1.integral_window (τ := τ) A2 k1 k2 ς
  obtain ⟨B3, B4⟩ := B1.integral_window (τ := τ) B2 k1 k2 ς
  refine ⟨fun σ => √C / 2 * (l * (∫ p in period τ, k (ς * p.1.re - σ) * alongDensity s D f p) +
    l⁻¹ * ∫ p in period τ, k (ς * p.1.re - σ) * acrossDensity ρ f p),
    ((A3.const_mul l).fun_add (B3.const_mul l⁻¹)).const_mul _, fun σ => ?_, ?_⟩
  · set g : ℂ × ℂ → ℂ := fun p => (χ (ς * p.1.re - σ) : ℂ) * f p with hg
    have g1 : HasEndSupport S' g := hf.of_eventuallyEq fun p hp => by simp [hg, hp.self_of_nhds]
    have g2 : ContDiff ℝ ∞ g := (ofRealCLM.contDiff.comp (hχ.comp ((contDiff_const.mul
      (reCLM.contDiff.comp contDiff_fst)).sub contDiff_const))).mul hf'
    have g3 (p : ℂ × ℂ) : ‖g p‖ = χ (ς * p.1.re - σ) * ‖f p‖ := by
      rw [hg, norm_mul, norm_real, Real.norm_of_nonneg χ.nonneg]
    have g4 := h hρ g1 g2 hc fun b z => by
      simp only [hg, hper]
      simp
      ring
    simp only [g3] at g4
    have g5 (p : ℂ × ℂ) := density_window_le (s := s) (D := D) hf' (hχ.differentiable (by simp))
      hς σ ρ p
    have g6 {F G : ℂ × ℂ → ℝ} (h1 : HasEndSupport S' F) (h2 : Continuous F)
        (h3 : HasEndSupport S' G) (h4 : Continuous G)
        (h5 : ∀ p, F p ≤ k (ς * p.1.re - σ) * G p) :
        ∫ p in period τ, F p ≤ ∫ p in period τ, k (ς * p.1.re - σ) * G p :=
      integral_mono (h1.integrableOn h2) (HasEndSupport.integrableOn (S := S')
        (h3.of_eventuallyEq fun p hp => by simp [hp.self_of_nhds])
          ((k1.comp (by fun_prop)).mul h4)) h5
    obtain ⟨g7, g8⟩ := (g1.density g2 s1 s2.continuousOn).1
    obtain ⟨g9, g10⟩ := g1.acrossDensity g2 ρ
    have g11 := g6 g7 g8 A1 A2 fun p => (g5 p).1
    have g12 := g6 g9 g10 B1 B2 fun p => (g5 p).2
    set A := ∫ p in period τ, k (ς * p.1.re - σ) * alongDensity s D f p
    set B := ∫ p in period τ, k (ς * p.1.re - σ) * acrossDensity ρ f p
    have g13 : 0 ≤ ∫ p in period τ, alongDensity s D g p := integral_nonneg fun p => by
      simp only [alongDensity]
      positivity
    have g14 : 0 ≤ ∫ p in period τ, acrossDensity ρ g p := integral_nonneg fun p => by
      simp only [acrossDensity]
      positivity
    have hA : 0 ≤ A := g13.trans g11
    have hB : 0 ≤ B := g14.trans g12
    refine Real.sqrt_le_iff.2 ⟨by positivity, g4.trans ?_⟩
    rw [mul_pow, div_pow, Real.sq_sqrt hC]
    calc _ ≤ C * A * B := by gcongr
      _ = C * ((l * A) * (l⁻¹ * B)) := by field_simp
      _ ≤ C * ((l * A + l⁻¹ * B) ^ 2 / 4) :=
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (l * A - l⁻¹ * B)]) hC
      _ = _ := by ring
  · rw [integral_const_mul, integral_add (A3.const_mul l) (B3.const_mul l⁻¹), integral_const_mul,
      integral_const_mul, A4, B4]
    exact le_of_eq (by ring)

/-- Functions with support in a smaller end. -/
theorem HasEndSupport.mono {V : Type*} [NormedAddCommGroup V] {f : ℂ × ℂ → V} {S S' : ℝ}
    (h : HasEndSupport S' f) (hS : S ≤ S') : HasEndSupport S f := by
  obtain ⟨S₁, R, h1, h2⟩ := h
  exact ⟨S₁, R, hS.trans_lt h1, h2⟩

/-- **The inequality of Sobolev for slow functions**, on windows. -/
theorem IsSheets.exists_integral_slow_le (ha : IsSheets τ φ S a) (hτ : 0 < τ)
    (χ : ContDiffBump (1 / 2 : ℝ)) : ∃ C S' : ℝ, 0 ≤ C ∧ S ≤ S' ∧ ∀ {ρ ς l : ℝ} {f : ℂ × ℂ → ℂ}
      {c : ℂ}, 1 ≤ ρ → ς ^ 2 = 1 → 0 < l → HasEndSupport S' f → ContDiff ℝ ∞ f → ‖c‖ = 1 →
      (∀ b z, f (b + τ * I, exp (-(φ * I)) * z) = c * f (b, z)) → ∃ G : ℝ → ℝ, Integrable G ∧
        (∀ σ, √(∫ p in period τ, (χ (ς * p.1.re - σ) * ‖f p‖) ^ 4) ≤ G σ) ∧
          ∫ σ, G σ ≤ C * (l * (∫ p in period τ, slowDensity (fun q => sheetSlope ρ a q.1 q.2)
            (fun q => sheetDistance ρ a q.1 q.2) f p) +
              l⁻¹ * ∫ p in period τ, acrossDensity ρ f p) := by
  obtain ⟨C, S₁, hC, hS₁, h⟩ := ha.exists_integral_window_le hτ χ
  obtain ⟨K, S₂, hS₂, h2⟩ := ha.exists_norm_sheetSlope_le hτ
  refine ⟨C * (8 * K ^ 2 + 2), max S₁ S₂, by positivity, hS₁.trans (le_max_left _ _),
    fun {ρ ς l f c} hρ hς hl hf hf' hc hper => ?_⟩
  obtain ⟨G, g1, g2, g3⟩ := h hρ hς hl (hf.mono (le_max_left _ _)) hf' hc hper
  have ha' := ha.mono (hS₁.trans (le_max_left S₁ S₂))
  have s1 := ha'.contDiffOn_sheetSlope (one_pos.trans_le hρ)
  have s2 := (ha'.contDiffOn_sheetDistance (one_pos.trans_le hρ)).1
  have h3 := hf.integral_alongDensity_le (K := K) hf' hτ.le hc hper s1 s2.continuousOn
    (fun b z hb => (ha'.sheetSlope_add ρ hb z).1) fun p hp => by
      obtain ⟨-, -, h4, -, h5, -⟩ := h2 ρ p _ hρ ((le_max_right S₁ S₂).trans_lt hp) rfl
      exact ⟨h4, h5⟩
  refine ⟨G, g1, g2, g3.trans ?_⟩
  have h6 : 0 ≤ ∫ p in period τ, acrossDensity ρ f p := integral_nonneg fun p => by
    simp only [acrossDensity]
    positivity
  have h7 := mul_le_mul_of_nonneg_left h3 hl.le
  have h8 : l⁻¹ * ∫ p in period τ, acrossDensity ρ f p ≤
      (8 * K ^ 2 + 2) * (l⁻¹ * ∫ p in period τ, acrossDensity ρ f p) :=
    le_mul_of_one_le_left (by positivity) (by nlinarith [sq_nonneg K])
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  linarith

end SeibergWitten.VortexEnd
