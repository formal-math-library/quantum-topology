/-
The norms of the zero modes along a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.Mode
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveIntegral
import Canon.Lemmas.SeibergWitten.VortexSurface.ModeEntries
import Canon.Lemmas.SeibergWitten.VortexSurface.Norms
import Canon.Lemmas.SeibergWitten.VortexSurface.PathMean
import Canon.Lemmas.SeibergWitten.VortexSurface.RadialIntegral

/-!
# The norms of modes along a curve

The norms in mean square of the modes of both types on the product are, up to a factor that tends to
one, a constant times those of the normal fields and conormal spinors on the curve. The constant is
the norm of the variation of a vortex in the plane under translations.

## Main results

* `SeibergWitten.VortexSurface.exists_abs_pathMean_mode_sub_le`
* `SeibergWitten.VortexSurface.exists_pathMean_mode_le`: bounds with an explicit constant.
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.LargeField SeibergWitten.PlaneVortex SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {κ : ℝ} {g : ℂ → ℝ}

/-- The square of the length of a function that decays exponentially, on the real axis. -/
private theorem exists_norm_sq_le {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {Z : ℝ × ℂ → W} (hZ : ContDiff ℝ ∞ Z) {c : ℝ} (hc : 0 < c)
    (h : ∀ n : ℕ, ∃ C : ℝ, ∀ p, ‖iteratedFDeriv ℝ n Z p‖ ≤ C * Real.exp (-c * ‖p.2‖)) :
    ContDiff ℝ 1 (fun x : ℝ => ‖Z (0, x)‖ ^ 2) ∧
      Tendsto (fun x : ℝ => ‖Z (0, x)‖ ^ 2) atTop (𝓝 0) ∧ ∃ C : ℝ, ∀ x : ℝ, 0 ≤ x →
        ‖Z (0, x)‖ ^ 2 ≤ C * Real.exp (-(c * x)) ∧
        |deriv (fun x : ℝ => ‖Z (0, x)‖ ^ 2) x| ≤ C * Real.exp (-(c * x)) := by
  obtain ⟨C₀, h0⟩ := h 0
  obtain ⟨C₁, h1⟩ := h 1
  simp only [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one] at h0 h1
  have hγ (x : ℝ) : HasDerivAt (fun x : ℝ => ((0 : ℝ), (x : ℂ))) (0, 1) x :=
    (hasDerivAt_const x 0).prodMk (Complex.ofRealCLM.hasDerivAt)
  have hd (x : ℝ) : HasDerivAt (fun x : ℝ => Z (0, x)) (fderiv ℝ Z (0, x) (0, 1)) x :=
    (hZ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt x (hγ x)
  have hs : ContDiff ℝ 1 (fun x : ℝ => Z (0, x)) :=
    (hZ.of_le (by simp)).comp (contDiff_const.prodMk Complex.ofRealCLM.contDiff)
  have hC₀ : 0 ≤ C₀ := by simpa using (norm_nonneg _).trans (h0 (0, 0))
  have hC₁ : 0 ≤ C₁ := by simpa using (norm_nonneg _).trans (h1 (0, 0))
  have he (x : ℝ) (hx : 0 ≤ x) : Real.exp (-c * ‖((x : ℝ) : ℂ)‖) = Real.exp (-(c * x)) := by
    rw [Complex.norm_real, Real.norm_of_nonneg hx, neg_mul]
  have he1 (x : ℝ) (hx : 0 ≤ x) : Real.exp (-(c * x)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hc.le hx))
  have h2 (x : ℝ) (hx : 0 ≤ x) : ‖Z (0, x)‖ ^ 2 ≤ C₀ ^ 2 * Real.exp (-(c * x)) := by
    have h3 := h0 (0, x)
    rw [he x hx] at h3
    refine (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_of_le_one (Real.exp_pos _).le (he1 x hx) two_ne_zero)
      (sq_nonneg _)
  refine ⟨hs.norm_sq ℝ, ?_, C₀ ^ 2 + 2 * (C₀ * C₁), fun x hx => ⟨(h2 x hx).trans ?_, ?_⟩⟩
  · refine squeeze_zero' (.of_forall fun x => sq_nonneg _)
      ((eventually_ge_atTop 0).mono h2) ?_
    rw [← mul_zero (C₀ ^ 2)]
    exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)).const_mul _
  · exact mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hC₀ hC₁]) (Real.exp_pos _).le
  · rw [(hd x).norm_sq.deriv, abs_mul, abs_two]
    have h3 := h0 (0, x)
    have h4 := h1 (0, x)
    rw [he x hx] at h3 h4
    have h5 : ‖fderiv ℝ Z (0, x) (0, 1)‖ ≤ C₁ * Real.exp (-(c * x)) := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [Prod.norm_def, norm_zero, norm_one, max_eq_right zero_le_one, mul_one]
      exact h4
    have h6 := (abs_real_inner_le_norm _ _).trans (mul_le_mul h3 h5 (norm_nonneg _) (by positivity))
    have h7 := mul_le_mul_of_nonneg_left (he1 x hx) (Real.exp_pos (-(c * x))).le
    nlinarith [mul_nonneg hC₀ hC₁, Real.exp_pos (-(c * x)), sq_nonneg C₀]

/-- **The square of the length of a mode** at the distance `x` of its centre. -/
theorem exists_modeDensity (hg : IsProfile κ g) (hκ : 0 < κ) : ∃ F : ℝ → ℝ, ContDiff ℝ 1 F ∧
    Tendsto F atTop (𝓝 0) ∧ (∃ c C : ℝ, 0 < c ∧ ∀ x, 0 ≤ x → F x ≤ C * Real.exp (-(c * x)) ∧
      |deriv F x| ≤ C * Real.exp (-(c * x))) ∧ 0 < ∫ z : ℂ, F ‖z‖ ∧
    ∀ x, 0 ≤ x → F x = (√(κ / 2) * (1 - (x * Real.exp (g x)) ^ 2)) ^ 2 +
      (Real.exp (g x) * (1 + x ^ 2 * slope g x)) ^ 2 := by
  obtain ⟨h1, c, hc, h2⟩ := hg.isDecaying_translationMode hκ
  obtain ⟨h3, h4, C, h5⟩ := exists_norm_sq_le h1 hc h2
  have h6 (z : ℂ) : ‖translationMode κ (realConnection g) (profileSection g) z‖ ^ 2 =
      (√(κ / 2) * (1 - (‖z‖ * Real.exp (g ‖z‖)) ^ 2)) ^ 2 +
        (Real.exp (g ‖z‖) * (1 + ‖z‖ ^ 2 * slope g ‖z‖)) ^ 2 := by
    rw [hg.translationMode_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [← abs_mul, ← abs_mul, sq_abs, sq_abs]
  refine ⟨_, h3, h4, ⟨c, C, hc, h5⟩, ?_, fun x hx => ?_⟩
  · have h7 := hg.isVortex.integral_norm_sq_translationMode_pos hκ (hg.integral_eq hκ)
    refine h7.trans_eq (integral_congr_ae (.of_forall fun z => ?_))
    simp only [h6, Complex.norm_real, norm_norm]
  · simp only [h6, Complex.norm_real, Real.norm_of_nonneg hx]

/-- **The square of the length of the spinor of a mode** at the distance `x` of its centre. -/
theorem exists_spinorDensity (hg : IsProfile κ g) (hκ : 0 < κ) : ∃ F : ℝ → ℝ, ContDiff ℝ 1 F ∧
    Tendsto F atTop (𝓝 0) ∧
    (∃ c C : ℝ, 0 < c ∧ ∀ x, 0 ≤ x → |deriv F x| ≤ C * Real.exp (-(c * x))) ∧
    ∀ x, 0 ≤ x → F x = (Real.exp (g x) * (1 + x ^ 2 * slope g x)) ^ 2 := by
  obtain ⟨c, hc, h1⟩ := (hg.isDecaying_translationMode hκ).apply 1
  obtain ⟨h2, h3, C, h4⟩ := exists_norm_sq_le h1.contDiff hc h1.exists_le
  refine ⟨_, h2, h3, ⟨c, C, hc, fun x hx => (h4 x hx).2⟩, fun x hx => ?_⟩
  simp only [hg.translationMode_eq, Complex.norm_real, Real.norm_of_nonneg hx, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]

/-- The square of the length of the variation of a vortex. -/
theorem norm_modeValue_sq (κ : ℝ) (g : ℂ → ℝ) (ρ r : ℝ) (q w : ℍ[ℝ]) :
    ‖modeValue κ g ρ r q w‖ ^ 2 = ρ ^ 2 *
      ((√(κ / 2) * (1 - (ρ * r * Real.exp (g (ρ * r : ℝ))) ^ 2)) ^ 2 * ‖q‖ ^ 2 +
        (Real.exp (g (ρ * r : ℝ)) * (1 + (ρ * r) ^ 2 * slope g (ρ * r))) ^ 2 * ‖w‖ ^ 2) := by
  rw [modeValue]
  generalize √(κ / 2) * (1 - (ρ * r * Real.exp (g (ρ * r : ℝ))) ^ 2) = a
  generalize Real.exp (g (ρ * r : ℝ)) * (1 + (ρ * r) ^ 2 * slope g (ρ * r)) = b
  rw [norm_smul, mul_pow, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd,
    norm_smul, norm_smul, norm_neg]
  simp only [mul_pow, Real.norm_eq_abs, sq_abs]

/-- The variation of a vortex and its two entries do not vanish in mean square. -/
theorem integral_norm_modeValue_sq_pos (hg : IsProfile κ g) (hκ : 0 < κ) {a b : ℍ[ℝ]}
    (h : a ≠ 0 ∨ b ≠ 0) : 0 < ∫ z : ℂ, ‖modeValue κ g 1 ‖z‖ a b‖ ^ 2 := by
  obtain ⟨F, -, -, -, hF0, hF⟩ := exists_modeDensity hg hκ
  have h1 : Continuous fun x : ℝ => x ^ 2 * slope g x := by
    have h2 : (fun x : ℝ => x ^ 2 * slope g x) = fun x => x * deriv (fun s : ℝ => g s) x := by
      funext x
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      · rw [slope]
        field_simp
    rw [h2]
    exact continuous_id.mul ((hg.contDiff.comp Complex.ofRealCLM.contDiff).continuous_deriv
      (by simp))
  have h2 : Continuous fun x : ℝ => Real.exp (g x) :=
    (hg.contDiff.continuous.comp Complex.continuous_ofReal).rexp
  have h3 : Continuous fun z : ℂ => ‖modeValue κ g 1 ‖z‖ a b‖ ^ 2 := by
    simp only [norm_modeValue_sq, one_pow, one_mul]
    have h4 := h1.comp (continuous_norm (E := ℂ))
    have h5 := h2.comp (continuous_norm (E := ℂ))
    exact (((continuous_const.mul (continuous_const.sub ((continuous_norm.mul h5).pow 2))).pow
      2).mul continuous_const).add (((h5.mul (continuous_const.add h4)).pow 2).mul continuous_const)
  have h4 : Integrable fun z : ℂ => F ‖z‖ := not_imp_comm.1 integral_undef hF0.ne'
  have h5 : Integrable fun z : ℂ => ‖modeValue κ g 1 ‖z‖ a b‖ ^ 2 := by
    refine (h4.mul_const (‖a‖ ^ 2 + ‖b‖ ^ 2)).mono' h3.aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_modeValue_sq, hF _ (norm_nonneg z)]
    simp only [one_pow, one_mul]
    generalize √(κ / 2) * (1 - (‖z‖ * Real.exp (g ‖z‖)) ^ 2) = x
    generalize Real.exp (g ‖z‖) * (1 + ‖z‖ ^ 2 * slope g ‖z‖) = y
    have h6 : 0 ≤ x ^ 2 * ‖b‖ ^ 2 + y ^ 2 * ‖a‖ ^ 2 := by positivity
    linarith
  rw [integral_pos_iff_support_of_nonneg (fun z => sq_nonneg _) h5]
  refine h3.isOpen_support.measure_pos volume ⟨0, ?_⟩
  rw [Function.mem_support, norm_modeValue_sq]
  refine ne_of_gt ?_
  simp only [norm_zero, mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero, add_zero, mul_one, one_pow, one_mul]
  rcases h with h | h
  · positivity
  · positivity

/-- A bound for the products with the radius. -/
theorem mul_exp_neg_le {b : ℝ} (hb : 0 < b) (x : ℝ) :
    x * Real.exp (-(b * x)) ≤ 2 / b * Real.exp (-(b / 2 * x)) := by
  have h1 : Real.exp (-(b * x)) = Real.exp (-(b / 2 * x)) * Real.exp (-(b / 2 * x)) := by
    rw [← Real.exp_add]
    ring_nf
  have h2 : x * Real.exp (-(b / 2 * x)) ≤ 2 / b := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), div_mul_eq_mul_div,
      le_div_iff₀ hb]
    linarith [Real.add_one_le_exp (b / 2 * x)]
  rw [h1, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le

/-- The square of the length of a mode is measurable. -/
theorem measurable_norm_modeValue_sq {X : Type*} [MeasurableSpace X] (hg : Continuous g) (ρ : ℝ)
    {r : X → ℝ} {q η : X → ℍ[ℝ]} (hr : Measurable r) (hq : Measurable fun p => ‖q p‖)
    (hη : Measurable fun p => ‖η p‖) :
    Measurable fun p => ‖modeValue κ g ρ (r p) (q p) (η p)‖ ^ 2 := by
  simp only [norm_modeValue_sq]
  have h1 : Measurable fun x : ℝ => g x := (hg.comp Complex.continuous_ofReal).measurable
  have h2 : Measurable fun p => g (ρ * r p : ℝ) := h1.comp (hr.const_mul ρ)
  have h3 : Measurable fun p => slope g (ρ * r p) :=
    ((measurable_deriv _).div measurable_id).comp (hr.const_mul ρ)
  fun_prop

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {d : ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B)
  (hd : IsRetraction e σ d foot R) (hc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h, ‖h‖ ≤ C *
    (‖R t y h‖ + ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖))

include hσ hd

/-- Functions on the curve that vanish where a spinor does, spread over the normal discs. -/
theorem IsTestField.isCompactPath_spread {w : ℝ → Y → ℍ[ℝ]} (hW : IsTestField Ω (spread σ d foot w))
    {f : ℝ → Y → ℝ} (hf : Continuous fun p : ℝ × Y => f p.1 p.2)
    (hf0 : ∀ t y, w t y = 0 → f t y = 0) : IsCompactPath (spread σ d foot f) ∧
      tsupport (fun p : ℝ × Y => spread σ d foot f p.1 p.2) ⊆ Ω := by
  have hd0 := hd.pos
  have h0 (p : ℝ × Y) (hp : spread σ d foot w p.1 p.2 = 0) : spread σ d foot f p.1 p.2 = 0 := by
    rcases smul_eq_zero.1 hp with h | h
    · rw [spread, h, zero_smul]
    · rw [spread, hf0 _ _ h, smul_zero]
  have h1 : tsupport (fun p : ℝ × Y => spread σ d foot w p.1 p.2) ⊆
      {p : ℝ × Y | ‖σ p.1 p.2‖ < d} := by
    refine (closure_minimal (t := {p : ℝ × Y | ‖σ p.1 p.2‖ ≤ 2 * d / 3}) (fun p hp => ?_)
      (isClosed_le hσ.contMDiff.continuous.norm continuous_const)).trans fun p hp =>
        (show ‖σ p.1 p.2‖ ≤ 2 * d / 3 from hp).trans_lt (by linarith)
    by_contra h
    refine hp (?_ : spread σ d foot w p.1 p.2 = 0)
    rw [spread, tubeCutoff, Real.smoothTransition.zero_of_nonpos, zero_smul]
    rw [sub_nonpos, le_div_iff₀ hd0]
    have h2 : 2 * d / 3 < ‖σ p.1 p.2‖ := not_le.1 h
    linarith
  have h2 : Function.support (fun p : ℝ × Y => spread σ d foot f p.1 p.2) ⊆
      Function.support fun p : ℝ × Y => spread σ d foot w p.1 p.2 := fun p hp h => hp (h0 p h)
  refine ⟨⟨continuous_of_continuousOn_of_compl
    (isOpen_lt hσ.contMDiff.continuous.norm continuous_const) hW.2.1.isCompact h1 ?_ fun p hp =>
      h0 p (image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Y => spread σ d foot w p.1 p.2) hp),
    hW.2.1.mono h2⟩, (closure_mono h2).trans hW.2.2⟩
  have h3 : Continuous fun p : ℝ × Y => tubeCutoff σ d p.1 p.2 :=
    Real.smoothTransition.continuous.comp (continuous_const.sub
      ((hσ.contMDiff.continuous.norm.const_mul 3).div_const d))
  exact h3.continuousOn.smul (hf.comp_continuousOn hd.contMDiffOn.continuousOn)

/-- The square of the length of a spinor on the curve, spread over the normal discs. -/
theorem IsTestField.isCompactPath_spread_norm_sq {w : ℝ → Y → ℍ[ℝ]} (hw : IsTestField univ w)
    (hW : IsTestField Ω (spread σ d foot w)) :
    IsCompactPath (spread σ d foot fun t y => ‖w t y‖ ^ 2) ∧
      tsupport (fun p : ℝ × Y => spread σ d foot (fun t y => ‖w t y‖ ^ 2) p.1 p.2) ⊆ Ω :=
  hW.isCompactPath_spread hσ hd (hw.1.continuous.norm.pow 2) fun t y h => by
    rw [h, norm_zero, zero_pow two_ne_zero]

variable [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

include hn hn1 hv hvl hv1 hc

/-- The mean over the points with `|σ| < r` of a function that is constant on the discs. -/
theorem exists_abs_integral_spread_sub_le : ∃ K, 0 ≤ K ∧ ∀ w : ℝ → Y → ℍ[ℝ], IsTestField univ w →
    IsTestField Ω (spread σ d foot w) → 0 ≤ curveIntegral e σ foot (fun t y => ‖w t y‖ ^ 2) ∧
      ∀ r, 0 < r → |∫ p in {p : ℝ × Y | ‖σ p.1 p.2‖ < r}, ‖spread σ d foot w p.1 p.2‖ ^ 2
          ∂(volume.prod (frameVolume e)) -
            Real.pi * r ^ 2 * curveIntegral e σ foot (fun t y => ‖w t y‖ ^ 2)| ≤
        K * r ^ 3 * curveIntegral e σ foot (fun t y => ‖w t y‖ ^ 2) := by
  obtain ⟨C, r₀, hr₀, h1⟩ :=
    exists_abs_integral_sub_curveIntegral_le hn hn1 hv hvl hv1 hσ hd hc
  obtain ⟨C', ρ₀, h2⟩ := exists_integral_spread_le hn hn1 hv hvl hv1 hσ hd hc one_pos
  have hd0 := hd.pos
  obtain ⟨r₁, hr₁, hr₁d, hr₁0⟩ : ∃ r₁ > 0, r₁ < d / 3 ∧ r₁ < r₀ :=
    (exists_between (lt_min (by positivity : 0 < d / 3) hr₀)).imp fun r hr =>
      ⟨hr.1, hr.2.trans_le (min_le_left _ _), hr.2.trans_le (min_le_right _ _)⟩
  obtain ⟨ρ₁, hρ₁, hρ₁0⟩ : ∃ ρ₁, ρ₀ ≤ ρ₁ ∧ 2 / r₁ ≤ ρ₁ :=
    ⟨max ρ₀ (2 / r₁), le_max_left _ _, le_max_right _ _⟩
  set K₀ := |C'| * ρ₁ ^ 2 * (Real.pi * r₁ ^ 2 + |C| * r₁ ^ 3) with hK₀
  refine ⟨|C| + K₀ / r₁ ^ 3 + Real.pi / r₁, by positivity, fun w hw hW => ?_⟩
  obtain ⟨h3, h4⟩ := hw.isCompactPath_spread_norm_sq hσ hd hW
  obtain ⟨hA, h5⟩ := h1 (fun t y => ‖w t y‖ ^ 2) (hw.1.continuous.norm.pow 2)
    (hw.2.1.mono fun p hp h0 => hp (by simp [show w p.1 p.2 = 0 from h0]))
      (fun t y => sq_nonneg _) h4
  refine ⟨hA, fun r hr => ?_⟩
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  set A := curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2
  have hm : Measurable fun p : ℝ × Y => ‖σ p.1 p.2‖ := hσ.contMDiff.continuous.norm.measurable
  have hm' (r : ℝ) : MeasurableSet {p : ℝ × Y | ‖σ p.1 p.2‖ < r} :=
    measurableSet_lt hm measurable_const
  have hχ (p : ℝ × Y) (hp : ‖σ p.1 p.2‖ ≤ r₁) : tubeCutoff σ d p.1 p.2 = 1 := by
    refine Real.smoothTransition.one_of_one_le ?_
    have h6 : 3 * ‖σ p.1 p.2‖ / d ≤ 1 := (div_le_iff₀ hd0).2 (by linarith)
    linarith
  have h6 (r : ℝ) (hr : r ≤ r₁) : ∫ p in {p : ℝ × Y | ‖σ p.1 p.2‖ < r},
      ‖spread σ d foot w p.1 p.2‖ ^ 2 ∂(volume.prod (frameVolume e)) =
        ∫ p in {p : ℝ × Y | ‖σ p.1 p.2‖ < r}, ‖w (foot p).1 (foot p).2‖ ^ 2
          ∂(volume.prod (frameVolume e)) :=
    setIntegral_congr_fun (hm' r) fun p hp => by
      simp only [spread, hχ p ((le_of_lt hp).trans hr), one_smul]
  rcases le_or_gt r r₁ with hr1 | hr1
  · rw [h6 r hr1]
    refine (h5 r hr (hr1.trans_lt hr₁0)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((le_abs_self C).trans ?_) (pow_nonneg hr.le 3)) hA)
    have h7 : 0 ≤ K₀ / r₁ ^ 3 := by positivity
    have h8 : 0 ≤ Real.pi / r₁ := by positivity
    linarith
  · have i1 := hW.integrable_norm_sq he
    have i2 := memLp_one_iff_integrable.1 (h3.memLp he 1)
    have h7 : ∫ p in {p : ℝ × Y | ‖σ p.1 p.2‖ < r}, ‖spread σ d foot w p.1 p.2‖ ^ 2
        ∂(volume.prod (frameVolume e)) ≤ K₀ * A := by
      refine (setIntegral_le_integral i1 (ae_of_all _ fun p => sq_nonneg _)).trans ?_
      have h8 : ∫ p : ℝ × Y, ‖spread σ d foot w p.1 p.2‖ ^ 2 ∂(volume.prod (frameVolume e)) ≤
          ∫ p : ℝ × Y, spread σ d foot (fun t y => ‖w t y‖ ^ 2) p.1 p.2
            ∂(volume.prod (frameVolume e)) := by
        refine integral_mono i1 i2 fun p => ?_
        simp only [spread, norm_smul, mul_pow, smul_eq_mul]
        have h9 : 0 ≤ tubeCutoff σ d p.1 p.2 := Real.smoothTransition.nonneg _
        rw [Real.norm_of_nonneg h9]
        exact mul_le_mul_of_nonneg_right
          (pow_le_of_le_one h9 (Real.smoothTransition.le_one _) two_ne_zero) (sq_nonneg _)
      have h9 := (h2 ρ₁ hρ₁ _ (hw.1.continuous.norm.pow 2)
        (hw.2.1.mono fun p hp h0 => hp (by simp [show w p.1 p.2 = 0 from h0]))
          (fun t y => sq_nonneg _) h4).2
      have h10 : ∫ p in {p : ℝ × Y | ρ₁ * ‖σ p.1 p.2‖ ≤ 1},
          spread σ d foot (fun t y => ‖w t y‖ ^ 2) p.1 p.2 ∂(volume.prod (frameVolume e)) ≤
            (Real.pi * r₁ ^ 2 + |C| * r₁ ^ 3) * A := by
        have h11 : {p : ℝ × Y | ρ₁ * ‖σ p.1 p.2‖ ≤ 1} ⊆ {p : ℝ × Y | ‖σ p.1 p.2‖ < r₁} :=
          fun p hp => by
            have h12 : 2 / r₁ * ‖σ p.1 p.2‖ ≤ 1 :=
              (mul_le_mul_of_nonneg_right hρ₁0 (norm_nonneg _)).trans hp
            rw [div_mul_eq_mul_div, div_le_one hr₁] at h12
            show ‖σ p.1 p.2‖ < r₁
            linarith
        refine (setIntegral_mono_set i2.integrableOn (ae_of_all _ fun p =>
          mul_nonneg (Real.smoothTransition.nonneg _) (sq_nonneg _)) h11.eventuallyLE).trans ?_
        have h12 : ∫ p in {p : ℝ × Y | ‖σ p.1 p.2‖ < r₁},
            spread σ d foot (fun t y => ‖w t y‖ ^ 2) p.1 p.2 ∂(volume.prod (frameVolume e)) =
              ∫ p in {p : ℝ × Y | ‖σ p.1 p.2‖ < r₁}, ‖w (foot p).1 (foot p).2‖ ^ 2
                ∂(volume.prod (frameVolume e)) :=
          setIntegral_congr_fun (hm' r₁) fun p hp => by
            simp only [spread, hχ p (le_of_lt hp), one_smul]
        have h13 := (abs_le.1 (h5 r₁ hr₁ hr₁0)).2
        have h14 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C)
          (pow_nonneg hr₁.le 3)) hA
        rw [h12]
        linarith
      have h11 : C' * ρ₁ ^ 2 ≤ |C'| * ρ₁ ^ 2 :=
        mul_le_mul_of_nonneg_right (le_abs_self C') (sq_nonneg _)
      refine h8.trans (h9.trans ((mul_le_mul_of_nonneg_right h11 ?_).trans
        ((mul_le_mul_of_nonneg_left h10 (by positivity)).trans_eq (by rw [hK₀]; ring))))
      exact integral_nonneg fun p => mul_nonneg (Real.smoothTransition.nonneg _) (sq_nonneg _)
    have h8 : 0 ≤ ∫ p in {p : ℝ × Y | ‖σ p.1 p.2‖ < r}, ‖spread σ d foot w p.1 p.2‖ ^ 2
        ∂(volume.prod (frameVolume e)) := integral_nonneg fun p => sq_nonneg _
    have h9 : K₀ * A ≤ K₀ / r₁ ^ 3 * r ^ 3 * A := by
      refine mul_le_mul_of_nonneg_right ?_ hA
      rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hr₁ 3)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₁.le hr1.le 3) (by positivity)
    have h10 : Real.pi * r ^ 2 * A ≤ Real.pi / r₁ * r ^ 3 * A := by
      refine mul_le_mul_of_nonneg_right ?_ hA
      rw [div_mul_eq_mul_div, le_div_iff₀ hr₁]
      nlinarith [mul_le_mul_of_nonneg_left hr1.le (mul_nonneg Real.pi_pos.le (sq_nonneg r))]
    have h11 : 0 ≤ |C| * r ^ 3 * A := by positivity
    have h12 : 0 ≤ Real.pi * r ^ 2 * A := by positivity
    have h13 : 0 ≤ K₀ * A := by positivity
    have h14 : (|C| + K₀ / r₁ ^ 3 + Real.pi / r₁) * r ^ 3 * A =
      |C| * r ^ 3 * A + K₀ / r₁ ^ 3 * r ^ 3 * A + Real.pi / r₁ * r ^ 3 * A := by ring
    rw [h14, abs_le]
    constructor <;> linarith

/-- Integrals over the normal discs with an exponential weight. -/
theorem exists_integral_mul_exp_le {b : ℝ} (hb : 0 < b) : ∃ C, 0 ≤ C ∧ ∀ (ρ : ℝ)
    (w : ℝ → Y → ℍ[ℝ]), 1 ≤ ρ → IsTestField univ w → IsTestField Ω (spread σ d foot w) →
      ρ ^ 2 * ∫ p : ℝ × Y, ‖spread σ d foot w p.1 p.2‖ ^ 2 * Real.exp (-(b * (ρ * ‖σ p.1 p.2‖)))
          ∂(volume.prod (frameVolume e)) ≤
        C * curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2 := by
  obtain ⟨K, hK, h1⟩ := exists_abs_integral_spread_sub_le hn hn1 hv hvl hv1 hσ hd hc
  set E : ℝ → ℝ := fun x => Real.exp (-(b * x))
  have hEc : ContDiff ℝ 1 E := Real.contDiff_exp.comp (contDiff_const.mul contDiff_id).neg
  have hE0 : Tendsto E atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop hb)
  have hEd (x : ℝ) (_ : 0 ≤ x) : |deriv E x| ≤ b * Real.exp (-(b * x)) := by
    have h2 : HasDerivAt E (Real.exp (-(b * x)) * -(b * 1)) x :=
      ((hasDerivAt_id x).const_mul b).neg.exp
    rw [h2.deriv, abs_mul, abs_neg, mul_one, abs_of_pos hb, abs_of_pos (Real.exp_pos _), mul_comm]
  set I := ∫ x in Ioi 0, |deriv E x| * x ^ 3
  have hI : 0 ≤ I := setIntegral_nonneg measurableSet_Ioi fun x hx =>
    mul_nonneg (abs_nonneg _) (pow_nonneg (le_of_lt hx) 3)
  have hE : 0 ≤ ∫ z : ℂ, E ‖z‖ := integral_nonneg fun z => (Real.exp_pos _).le
  refine ⟨(∫ z : ℂ, E ‖z‖) + K * I, by positivity, fun ρ w hρ hw hW => ?_⟩
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  obtain ⟨hA, h2⟩ := h1 w hw hW
  have hWc : Continuous fun p : ℝ × Y => ‖spread σ d foot w p.1 p.2‖ ^ 2 :=
    hW.1.continuous.norm.pow 2
  have hsm : Measurable fun p : ℝ × Y => ‖σ p.1 p.2‖ := hσ.contMDiff.continuous.norm.measurable
  have hW0 (p : ℝ × Y) : 0 ≤ ‖spread σ d foot w p.1 p.2‖ ^ 2 := sq_nonneg _
  have := isFiniteMeasure_withDensity_ofReal (hW.integrable_norm_sq he).2
  simp only [← measureReal_withDensity_ofReal hWc.measurable hW0
    (measurableSet_lt hsm measurable_const)] at h2
  have h3 := abs_integral_comp_sub_le hsm (fun p => norm_nonneg _) hEc hE0 hb hEd
    (one_pos.trans_le hρ) h2
  rw [integral_withDensity_ofReal hWc.measurable hW0] at h3
  have h4 : K * I / ρ * curveIntegral e σ foot (fun t y => ‖w t y‖ ^ 2) ≤
      K * I * curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (div_le_self (by positivity) hρ) hA
  linarith [(abs_le.1 h3).2]

variable (hg : IsProfile κ g) (hκ : 0 < κ)

include hg hκ

/-- **The norm of a mode** whose two entries have nearly the length of a spinor on the curve. -/
theorem exists_abs_pathMean_modeValue_sub_le (K : ℝ) : ∃ C : ℝ,
    ∀ (ρ : ℝ) (w q η : ℝ → Y → ℍ[ℝ]), 1 ≤ ρ → IsTestField univ w →
      IsTestField Ω (spread σ d foot w) → Continuous (fun p : ℝ × Y => q p.1 p.2) →
      Continuous (fun p : ℝ × Y => η p.1 p.2) →
      (∀ t y, |‖q t y‖ ^ 2 - ‖spread σ d foot w t y‖ ^ 2| ≤
          K * ‖σ t y‖ * ‖spread σ d foot w t y‖ ^ 2 ∧
        |‖η t y‖ ^ 2 - ‖spread σ d foot w t y‖ ^ 2| ≤
          K * ‖σ t y‖ * ‖spread σ d foot w t y‖ ^ 2) →
      |pathMean e (fun t y => modeValue κ g ρ ‖σ t y‖ (q t y) (η t y)) ^ 2 -
          (∫ z : ℂ, ‖modeValue κ g 1 ‖z‖ 1 1‖ ^ 2) *
            curveIntegral e σ foot (fun t y => ‖w t y‖ ^ 2)| ≤
        C / ρ * curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2 := by
  obtain ⟨K₁, hK₁, h1⟩ := exists_abs_integral_spread_sub_le hn hn1 hv hvl hv1 hσ hd hc
  obtain ⟨F, hF, hF0, ⟨b, C₁, hb, hF1⟩, hFi, hF2⟩ := exists_modeDensity hg hκ
  have hFc : ∫ z : ℂ, ‖modeValue κ g 1 ‖z‖ 1 1‖ ^ 2 = ∫ z : ℂ, F ‖z‖ := by
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [norm_modeValue_sq, hF2 _ (norm_nonneg z), norm_one, one_pow, one_mul, mul_one]
  rw [hFc]
  obtain ⟨K₂, hK₂, hE⟩ := exists_integral_mul_exp_le hn hn1 hv hvl hv1 hσ hd hc (half_pos hb)
  set IF := ∫ x in Ioi 0, |deriv F x| * x ^ 3
  have hC₁ : 0 ≤ C₁ := by
    have h2 := (hF1 0 le_rfl).1
    rw [hF2 0 le_rfl, mul_zero, neg_zero, Real.exp_zero, mul_one] at h2
    exact (by positivity : (0 : ℝ) ≤ _).trans h2
  refine ⟨K₁ * IF + |K| * (C₁ * (2 / b)) * K₂, fun ρ w q η hρ hw hW hq hη h2 => ?_⟩
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  obtain ⟨hA, h3⟩ := h1 w hw hW
  set A := curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have hWc : Continuous fun p : ℝ × Y => ‖spread σ d foot w p.1 p.2‖ ^ 2 :=
    hW.1.continuous.norm.pow 2
  have hsc : Continuous fun p : ℝ × Y => ‖σ p.1 p.2‖ := hσ.contMDiff.continuous.norm
  have hW0 (p : ℝ × Y) : 0 ≤ ‖spread σ d foot w p.1 p.2‖ ^ 2 := sq_nonneg _
  have i1 := hW.integrable_norm_sq he
  have f1 := isFiniteMeasure_withDensity_ofReal i1.2
  have h4 (r : ℝ) (hr : 0 < r) := h3 r hr
  simp only [← measureReal_withDensity_ofReal hWc.measurable hW0
    (measurableSet_lt hsc.measurable measurable_const)] at h4
  have J1 := abs_integral_comp_sub_le hsc.measurable (fun p => norm_nonneg _) hF hF0 hb
    (fun x hx => (hF1 x hx).2) hρ0 h4
  rw [integral_withDensity_ofReal hWc.measurable hW0] at J1
  have J2 := hE ρ w hρ hw hW
  -- the difference at a point
  have h5 (p : ℝ × Y) : |‖modeValue κ g ρ ‖σ p.1 p.2‖ (q p.1 p.2) (η p.1 p.2)‖ ^ 2 -
      ρ ^ 2 * (‖spread σ d foot w p.1 p.2‖ ^ 2 * F (ρ * ‖σ p.1 p.2‖))| ≤
        |K| * (C₁ * (2 / b)) * ρ *
          (‖spread σ d foot w p.1 p.2‖ ^ 2 * Real.exp (-(b / 2 * (ρ * ‖σ p.1 p.2‖)))) := by
    obtain ⟨h6, h7⟩ := h2 p.1 p.2
    have hx : 0 ≤ ρ * ‖σ p.1 p.2‖ := by positivity
    have h8 := (hF1 _ hx).1
    have h9 : ρ * ‖σ p.1 p.2‖ * Real.exp (-(b * (ρ * ‖σ p.1 p.2‖))) ≤
        2 / b * Real.exp (-(b / 2 * (ρ * ‖σ p.1 p.2‖))) := mul_exp_neg_le hb _
    rw [norm_modeValue_sq, hF2 _ hx]
    rw [hF2 _ hx] at h8
    generalize √(κ / 2) * (1 - (ρ * ‖σ p.1 p.2‖ * Real.exp (g (ρ * ‖σ p.1 p.2‖ : ℝ))) ^ 2) = x at *
    generalize Real.exp (g (ρ * ‖σ p.1 p.2‖ : ℝ)) *
      (1 + (ρ * ‖σ p.1 p.2‖) ^ 2 * slope g (ρ * ‖σ p.1 p.2‖)) = y at *
    have h10 : ρ ^ 2 * (x ^ 2 * ‖q p.1 p.2‖ ^ 2 + y ^ 2 * ‖η p.1 p.2‖ ^ 2) -
        ρ ^ 2 * (‖spread σ d foot w p.1 p.2‖ ^ 2 * (x ^ 2 + y ^ 2)) =
          ρ ^ 2 * (x ^ 2 * (‖q p.1 p.2‖ ^ 2 - ‖spread σ d foot w p.1 p.2‖ ^ 2) +
            y ^ 2 * (‖η p.1 p.2‖ ^ 2 - ‖spread σ d foot w p.1 p.2‖ ^ 2)) := by ring
    rw [h10, abs_mul, abs_of_pos (pow_pos hρ0 2)]
    have h11 : |x ^ 2 * (‖q p.1 p.2‖ ^ 2 - ‖spread σ d foot w p.1 p.2‖ ^ 2) +
        y ^ 2 * (‖η p.1 p.2‖ ^ 2 - ‖spread σ d foot w p.1 p.2‖ ^ 2)| ≤
          (x ^ 2 + y ^ 2) * (|K| * ‖σ p.1 p.2‖ * ‖spread σ d foot w p.1 p.2‖ ^ 2) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg x), abs_of_nonneg (sq_nonneg y), add_mul]
      have h12 : K * ‖σ p.1 p.2‖ * ‖spread σ d foot w p.1 p.2‖ ^ 2 ≤
          |K| * ‖σ p.1 p.2‖ * ‖spread σ d foot w p.1 p.2‖ ^ 2 := by gcongr; exact le_abs_self K
      exact add_le_add (mul_le_mul_of_nonneg_left (h6.trans h12) (sq_nonneg x))
        (mul_le_mul_of_nonneg_left (h7.trans h12) (sq_nonneg y))
    calc ρ ^ 2 * _ ≤ ρ ^ 2 * (C₁ * Real.exp (-(b * (ρ * ‖σ p.1 p.2‖))) *
          (|K| * ‖σ p.1 p.2‖ * ‖spread σ d foot w p.1 p.2‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (h11.trans (mul_le_mul_of_nonneg_right h8 (by positivity)))
            (sq_nonneg ρ)
      _ = |K| * C₁ * ρ * ‖spread σ d foot w p.1 p.2‖ ^ 2 *
          (ρ * ‖σ p.1 p.2‖ * Real.exp (-(b * (ρ * ‖σ p.1 p.2‖)))) := by ring
      _ ≤ |K| * C₁ * ρ * ‖spread σ d foot w p.1 p.2‖ ^ 2 *
          (2 / b * Real.exp (-(b / 2 * (ρ * ‖σ p.1 p.2‖)))) :=
          mul_le_mul_of_nonneg_left h9 (by positivity)
      _ = _ := by ring
  -- the integrals
  have i2 : Integrable (fun p : ℝ × Y => ‖spread σ d foot w p.1 p.2‖ ^ 2 * F (ρ * ‖σ p.1 p.2‖))
      (volume.prod (frameVolume e)) :=
    (hW.integrable_mul_norm_sq he (hF.continuous.comp (hsc.const_mul ρ))).congr
      (ae_of_all _ fun p => mul_comm _ _)
  have i3 : Integrable (fun p : ℝ × Y => ‖spread σ d foot w p.1 p.2‖ ^ 2 *
      Real.exp (-(b / 2 * (ρ * ‖σ p.1 p.2‖)))) (volume.prod (frameVolume e)) :=
    (hW.integrable_mul_norm_sq he (Real.continuous_exp.comp
      ((hsc.const_mul ρ).const_mul (b / 2)).neg)).congr (ae_of_all _ fun p => mul_comm _ _)
  have i4 : Integrable (fun p : ℝ × Y =>
      ‖modeValue κ g ρ ‖σ p.1 p.2‖ (q p.1 p.2) (η p.1 p.2)‖ ^ 2) (volume.prod (frameVolume e)) := by
    refine Integrable.mono' ((i2.const_mul (ρ ^ 2)).add (i3.const_mul (|K| * (C₁ * (2 / b)) * ρ)))
      (measurable_norm_modeValue_sq hg.contDiff.continuous ρ hsc.measurable hq.norm.measurable
        hη.norm.measurable).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact sub_le_iff_le_add'.1 ((le_abs_self _).trans (h5 p))
  have h6 := (abs_integral_le_integral_abs.trans (integral_mono
    (i4.sub (i2.const_mul (ρ ^ 2))).abs (i3.const_mul (|K| * (C₁ * (2 / b)) * ρ)) h5))
  rw [integral_sub' i4 (i2.const_mul _), integral_const_mul, integral_const_mul] at h6
  rw [pathMean_sq]
  generalize ∫ p : ℝ × Y, ‖spread σ d foot w p.1 p.2‖ ^ 2 *
    Real.exp (-(b / 2 * (ρ * ‖σ p.1 p.2‖))) ∂(volume.prod (frameVolume e)) = a at *
  have h7 : |K| * (C₁ * (2 / b)) * ρ * a ≤ |K| * (C₁ * (2 / b)) * K₂ / ρ * A := by
    have h8 : |K| * (C₁ * (2 / b)) * ρ * a = |K| * (C₁ * (2 / b)) / ρ * (ρ ^ 2 * a) := by
      field_simp
    rw [h8]
    exact (mul_le_mul_of_nonneg_left J2 (by positivity)).trans_eq (by ring)
  rw [add_div, add_mul, add_comm, mul_comm _ A]
  exact (abs_sub_le _ _ _).trans (add_le_add (h6.trans h7) J1)

/-- **The norms of the modes** of both types. -/
theorem exists_abs_pathMean_mode_sub_le : ∃ C : ℝ, ∀ (ρ : ℝ) (w : ℝ → Y → ℍ[ℝ]),
    1 ≤ ρ → IsTestField univ w → IsTestField Ω (spread σ d foot w) →
      let c := ∫ z : ℂ, ‖modeValue κ g 1 ‖z‖ 1 1‖ ^ 2
      ((∀ t y, imQ (v t y) * w t y = w t y * imQ (direction he u y)) →
        |pathMean e (mode v e κ g ρ σ (normalField he u v σ d foot w)) ^ 2 -
            c * curveIntegral e σ foot (fun t y => ‖w t y‖ ^ 2)| ≤
          C / ρ * curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2) ∧
      (IsConormal he u v σ w →
        |pathMean e (comode he u κ g ρ σ (spread σ d foot w)) ^ 2 -
            c * curveIntegral e σ foot (fun t y => ‖w t y‖ ^ 2)| ≤
          C / ρ * curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2) := by
  have h1 := exists_abs_pathMean_modeValue_sub_le hn hn1 hv hvl hv1 hσ hd hc hg hκ
  obtain ⟨K, h2⟩ := exists_abs_norm_mode_sub_le hn hn1 hv hvl hv1 hσ hd hc
  obtain ⟨K', h3⟩ := exists_abs_norm_comode_sub_le hn hn1 hv hvl hv1 hσ hd hc
  obtain ⟨C, h4⟩ := h1 K
  obtain ⟨C', h5⟩ := h1 |K'|
  obtain ⟨K₁, -, h6⟩ := exists_abs_integral_spread_sub_le hn hn1 hv hvl hv1 hσ hd hc
  refine ⟨max C C', fun ρ w hρ hw hW => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have hA := (h6 w hw hW).1
  have hD (k : Fin 4) : Continuous fun p : ℝ × Y => pathDeriv e σ p.1 p.2 (unit k) :=
    (contMDiff_pathDeriv he hσ.contMDiff (unit k)).continuous
  have hvc : Continuous fun p : ℝ × Y => imQ (v p.1 p.2) := imQCLM.continuous.comp hv.continuous
  have hnc : Continuous fun p : ℝ × Y => imQ (direction he u p.2) :=
    imQCLM.continuous.comp (hn.continuous.comp continuous_snd)
  have hWc := hW.1.continuous
  constructor
  · intro hwv
    have hη : Continuous fun p : ℝ × Y => normalField he u v σ d foot w p.1 p.2 :=
      (hWc.sub ((hvc.mul hWc).mul hnc)).const_smul (1 / 2 : ℝ)
    refine (h4 ρ w _ _ hρ hw hW (Continuous.mul ?_ hvc) hη (h2 w hW hwv)).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_left C C') hρ0.le) hA)
    have hN (k : Fin 4) : Continuous fun p : ℝ × Y => ⟪pathDeriv e σ p.1 p.2 (unit k),
        normalField he u v σ d foot w p.1 p.2⟫ • unit k :=
      Continuous.smul (f := fun p : ℝ × Y => ⟪pathDeriv e σ p.1 p.2 (unit k),
        normalField he u v σ d foot w p.1 p.2⟫) ((hD k).inner hη) continuous_const
    exact continuous_star.comp (continuous_finsetSum _ fun k _ => hN k)
  · intro hwc
    refine (h5 ρ w _ _ hρ hw hW ?_ hWc fun t y => ⟨(h3 w hW hwc t y).trans ?_, ?_⟩).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_right C C') hρ0.le) hA)
    · have hN (k : Fin 4) : Continuous fun p : ℝ × Y => unit k * spread σ d foot w p.1 p.2 *
          imQ (direction he u p.2) * star (pathDeriv e σ p.1 p.2 (unit k)) :=
        ((continuous_const.mul hWc).mul hnc).mul (continuous_star.comp (hD k))
      exact (Quaternion.continuous_im.comp
        (continuous_finsetSum _ fun k _ => hN k)).const_smul (-(1 / 2 : ℝ))
    · gcongr
      exact le_abs_self K'
    · rw [sub_self, abs_zero]
      positivity

/-- **The norms of the modes** of both types are bounded, for a large field by a constant that does
not depend on the curve. -/
theorem exists_pathMean_mode_le : ∃ ρ₀ : ℝ, ∀ (ρ : ℝ) (w : ℝ → Y → ℍ[ℝ]), ρ₀ ≤ ρ →
    IsTestField univ w → IsTestField Ω (spread σ d foot w) →
      let K := √(2 * (∫ z : ℂ, ‖modeValue κ g 1 ‖z‖ 1 1‖ ^ 2)) *
        √(curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2)
      ((∀ t y, imQ (v t y) * w t y = w t y * imQ (direction he u y)) →
        pathMean e (mode v e κ g ρ σ (normalField he u v σ d foot w)) ≤ K) ∧
      (IsConormal he u v σ w → pathMean e (comode he u κ g ρ σ (spread σ d foot w)) ≤ K) := by
  obtain ⟨C, h⟩ := exists_abs_pathMean_mode_sub_le hn hn1 hv hvl hv1 hσ hd hc hg hκ
  obtain ⟨K₁, -, h1⟩ := exists_abs_integral_spread_sub_le hn hn1 hv hvl hv1 hσ hd hc
  have hc0 := integral_norm_modeValue_sq_pos hg hκ (a := 1) (b := 1) (.inl one_ne_zero)
  set c := ∫ z : ℂ, ‖modeValue κ g 1 ‖z‖ 1 1‖ ^ 2
  refine ⟨max 1 (C / c), fun ρ w hρ hw hW => ?_⟩
  have hρ1 : 1 ≤ ρ := (le_max_left _ _).trans hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have h2 := h ρ w hρ1 hw hW
  have hA := (h1 w hw hW).1
  have h3 : C / ρ ≤ c := by
    have h4 : C / c ≤ ρ := (le_max_right _ _).trans hρ
    rw [div_le_iff₀ hc0] at h4
    rw [div_le_iff₀ hρ0]
    linarith
  have h4 {x : ℝ} (hx : |x ^ 2 - c * curveIntegral e σ foot (fun t y => ‖w t y‖ ^ 2)| ≤
      C / ρ * curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2) : x ≤ √(2 * c) *
        √(curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    linarith [le_of_abs_le hx, mul_le_mul_of_nonneg_right h3 hA]
  exact ⟨fun h5 => h4 (h2.1 h5), fun h5 => h4 (h2.2 h5)⟩

end SeibergWitten.VortexSurface
