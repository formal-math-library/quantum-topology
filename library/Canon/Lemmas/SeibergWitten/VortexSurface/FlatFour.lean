/-
The norm with exponent four over a part of a three-manifold with a flat frame.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatIntegral
import Canon.Lemmas.SeibergWitten.VortexSurface.SobolevScales

/-!
# The norm with exponent four over flat regions

In the coordinates of a flat region the inequality of Sobolev is the one on the product of two
planes, so it bounds the norm with exponent four by the product of the derivatives along the two
planes. The first plane contains the time, so a sum over intervals of time gives the same for the
whole cylinder.

## Main result

* `SeibergWitten.VortexSurface.IsFlatRegion.exists_pathFour_sq_le`: the inequality of Sobolev.
-/

open Complex Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The square of the length of a function with compact support, with a weight. -/
private theorem integrable_mul_norm_sq {E : Type*} [NormedAddCommGroup E] {f : ℂ × ℂ → E}
    (hf : Continuous f) (hc : HasCompactSupport f) {g : ℂ × ℂ → ℝ} (hg : Continuous g) :
    Integrable fun p => g p * ‖f p‖ ^ 2 := by
  have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure ℂ).prod volume).IsAddHaarMeasure
  have h1 : Continuous fun p => g p * ‖f p‖ ^ 2 := hg.mul (hf.norm.pow 2)
  refine h1.integrable_of_hasCompactSupport (hc.mono fun p hp hp' => hp ?_)
  simp [show f p = 0 from hp']

/-- Integrals with a weight that moves along the line. -/
private theorem integral_weight {φ : ℝ → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    {E : Type*} [NormedAddCommGroup E] {f : ℂ × ℂ → E} (hf : Continuous f)
    (hc : HasCompactSupport f) : (Integrable fun s : ℝ => ∫ p, φ (p.1.re - s) * ‖f p‖ ^ 2) ∧
      ∫ s : ℝ, ∫ p, φ (p.1.re - s) * ‖f p‖ ^ 2 = (∫ t, φ t) * ∫ b, ∫ z, ‖f (b, z)‖ ^ 2 := by
  have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure ℂ).prod volume).IsAddHaarMeasure
  have hi : Integrable φ := hφ.integrable_of_hasCompactSupport hφc
  have h1 : Integrable (fun q : ℝ × ℂ × ℂ => φ (q.2.1.re - q.1) * ‖f q.2‖ ^ 2)
      ((volume : Measure ℝ).prod (volume : Measure (ℂ × ℂ))) := by
    refine (integrable_prod_iff' (Continuous.aestronglyMeasurable (by fun_prop))).2
      ⟨.of_forall fun p => (hi.comp_sub_left p.1.re).mul_const (‖f p‖ ^ 2), ?_⟩
    have h2 (p : ℂ × ℂ) : ∫ s : ℝ, ‖φ (p.1.re - s) * ‖f p‖ ^ 2‖ = (∫ t, ‖φ t‖) * ‖f p‖ ^ 2 := by
      simp only [norm_mul, norm_pow, norm_norm]
      rw [integral_mul_const, integral_sub_left_eq_self fun t => ‖φ t‖]
    simp only [h2]
    exact integrable_mul_norm_sq hf hc continuous_const
  refine ⟨h1.integral_prod_left, (integral_integral_swap h1).trans ?_⟩
  have h3 : Integrable fun p => ‖f p‖ ^ 2 := by
    simpa using integrable_mul_norm_sq hf hc (continuous_const (y := (1 : ℝ)))
  simp only [integral_mul_const, integral_sub_left_eq_self φ, integral_const_mul]
  exact congrArg _ (integral_prod _ h3)

/-- The derivatives along the two planes. -/
private theorem continuous_fderiv_slice {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : ℂ → ℂ → W} (hG : ContDiff ℝ ∞ fun p : ℂ × ℂ => G p.1 p.2)
    (hc : HasCompactSupport fun p : ℂ × ℂ => G p.1 p.2) :
    ((Continuous fun p : ℂ × ℂ => fderiv ℝ (fun b => G b p.2) p.1) ∧
      HasCompactSupport fun p : ℂ × ℂ => fderiv ℝ (fun b => G b p.2) p.1) ∧
      (Continuous fun p : ℂ × ℂ => fderiv ℝ (G p.1) p.2) ∧
        HasCompactSupport fun p : ℂ × ℂ => fderiv ℝ (G p.1) p.2 := by
  have h1 (p : ℂ × ℂ) := (hG.differentiable (by simp) p).hasFDerivAt
  have h2 (p : ℂ × ℂ) : fderiv ℝ (fun b => G b p.2) p.1 = _ := (HasFDerivAt.comp
    (f := fun b => (b, p.2)) p.1 (h1 p) (hasFDerivAt_prodMk_left p.1 p.2)).fderiv
  have h3 (p : ℂ × ℂ) : fderiv ℝ (G p.1) p.2 = _ := (HasFDerivAt.comp
    (f := fun z => (p.1, z)) p.2 (h1 p) (hasFDerivAt_prodMk_right p.1 p.2)).fderiv
  simp only [h2, h3]
  have h4 (L : ℂ →L[ℝ] ℂ × ℂ) := (hG.continuous_fderiv (by simp)).clm_comp
    (continuous_const (y := L))
  have h5 (L : ℂ →L[ℝ] ℂ × ℂ) : HasCompactSupport fun p =>
      (fderiv ℝ (fun p : ℂ × ℂ => G p.1 p.2) p).comp L := (hc.fderiv ℝ).mono fun p hp hp' => hp
    ((congrArg (·.comp L) hp').trans (ContinuousLinearMap.zero_comp L))
  exact ⟨⟨h4 _, h5 _⟩, h4 _, h5 _⟩

variable (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- The inequality of Sobolev for functions with a cut-off in the time. -/
private theorem exists_integral_cutoff_le (θ : ContDiffBump (1 / 2 : ℝ)) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ G : ℂ → ℂ → W, ContDiff ℝ ∞ (fun p : ℂ × ℂ => G p.1 p.2) →
      HasCompactSupport (fun p : ℂ × ℂ => G p.1 p.2) → ∀ s : ℝ,
        ∫ b, ∫ z, ‖θ (b.re - s) • G b z‖ ^ 4 ≤ C *
          ((∫ p : ℂ × ℂ, θ (p.1.re - s) ^ 2 * ‖fderiv ℝ (fun b => G b p.2) p.1‖ ^ 2) +
            ∫ p : ℂ × ℂ, deriv θ (p.1.re - s) ^ 2 * ‖G p.1 p.2‖ ^ 2) *
          ∫ p : ℂ × ℂ, θ (p.1.re - s) ^ 2 * ‖fderiv ℝ (G p.1) p.2‖ ^ 2 := by
  have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure ℂ).prod volume).IsAddHaarMeasure
  obtain ⟨C, hC⟩ := exists_integral_pow_four_le W
  refine ⟨2 * |C|, by positivity, fun G hG hc s => ?_⟩
  have hθ : ContDiff ℝ ∞ fun b : ℂ => θ (b.re - s) :=
    θ.contDiff.comp (reCLM.contDiff.sub contDiff_const)
  have hθ' : Continuous fun b : ℂ => deriv θ (b.re - s) :=
    (θ.contDiff.continuous_deriv (n := 1) le_rfl).comp (by fun_prop)
  set w : ℂ → ℂ → W := fun b z => θ (b.re - s) • G b z
  have hws : ContDiff ℝ ∞ fun p : ℂ × ℂ => w p.1 p.2 := (hθ.comp contDiff_fst).smul hG
  have hwc : HasCompactSupport fun p : ℂ × ℂ => w p.1 p.2 := hc.smul_left
  have i2 : Continuous fun p : ℂ × ℂ => θ (p.1.re - s) ^ 2 :=
    (hθ.continuous.comp continuous_fst).pow 2
  have i3 : Continuous fun p : ℂ × ℂ => deriv θ (p.1.re - s) ^ 2 :=
    (hθ'.comp continuous_fst).pow 2
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := continuous_fderiv_slice hG hc
  obtain ⟨⟨h5, h6⟩, h7, h8⟩ := continuous_fderiv_slice hws hwc
  have h9 : ∫ b, ∫ z, ‖fderiv ℝ (fun b => w b z) b‖ ^ 2 ≤
      2 * ((∫ p : ℂ × ℂ, θ (p.1.re - s) ^ 2 * ‖fderiv ℝ (fun b => G b p.2) p.1‖ ^ 2) +
        ∫ p : ℂ × ℂ, deriv θ (p.1.re - s) ^ 2 * ‖G p.1 p.2‖ ^ 2) := by
    have i1 := integrable_mul_norm_sq h5 h6 continuous_const (g := fun _ => 1)
    simp only [one_mul] at i1
    have i4 := integrable_mul_norm_sq h1 h2 i2
    have i5 := integrable_mul_norm_sq hG.continuous hc i3
    rw [← integral_add i4 i5, ← integral_const_mul]
    refine (integral_prod _ i1).ge.trans (integral_mono i1 ((i4.add i5).const_mul 2) fun p => ?_)
    have h10 : HasFDerivAt (fun b : ℂ => θ (b.re - s)) (deriv θ (p.1.re - s) • reCLM) p.1 :=
      (θ.contDiff.differentiable (n := 1) (by simp) _).hasDerivAt.comp_hasFDerivAt p.1
        (reCLM.hasFDerivAt.sub_const s)
    have hG' : HasFDerivAt (fun b => G b p.2) (fderiv ℝ (fun b => G b p.2) p.1) p.1 :=
      ((hG.comp (contDiff_prodMk_left p.2)).differentiable (by simp) p.1).hasFDerivAt
    have h11 : HasFDerivAt (fun b => w b p.2) (θ (p.1.re - s) • fderiv ℝ (fun b => G b p.2) p.1 +
        (deriv θ (p.1.re - s) • reCLM).smulRight (G p.1 p.2)) p.1 := h10.smul hG'
    have h12 : ‖fderiv ℝ (fun b => w b p.2) p.1‖ ≤
        |θ (p.1.re - s)| * ‖fderiv ℝ (fun b => G b p.2) p.1‖ +
          |deriv θ (p.1.re - s)| * ‖G p.1 p.2‖ := by
      rw [h11.fderiv]
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, norm_smul, reCLM_norm, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs]
    refine (pow_le_pow_left₀ (norm_nonneg _) h12 2).trans (add_sq_le.trans_eq ?_)
    simp only [mul_pow, sq_abs]
  have h10 : ∫ b, ∫ z, ‖fderiv ℝ (w b) z‖ ^ 2 =
      ∫ p : ℂ × ℂ, θ (p.1.re - s) ^ 2 * ‖fderiv ℝ (G p.1) p.2‖ ^ 2 := by
    refine Eq.trans ?_ (integral_prod _ (integrable_mul_norm_sq h3 h4 i2)).symm
    refine integral_congr_ae (.of_forall fun b => integral_congr_ae (.of_forall fun z => ?_))
    have hG' : HasFDerivAt (G b) (fderiv ℝ (G b) z) z :=
      ((hG.comp (contDiff_prodMk_right b)).differentiable (by simp) z).hasFDerivAt
    have h11 : HasFDerivAt (w b) (θ (b.re - s) • fderiv ℝ (G b) z) z := hG'.const_smul _
    simp only [h11.fderiv, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have h11 := hC w hws hwc
  rw [h10] at h11
  have h12 : 0 ≤ ∫ p : ℂ × ℂ, θ (p.1.re - s) ^ 2 * ‖fderiv ℝ (G p.1) p.2‖ ^ 2 :=
    integral_nonneg fun p => by positivity
  have h13 : 0 ≤ ∫ b, ∫ z, ‖fderiv ℝ (fun b => w b z) b‖ ^ 2 :=
    integral_nonneg fun b => integral_nonneg fun z => by positivity
  refine h11.trans (mul_le_mul_of_nonneg_right ?_ h12)
  refine (mul_le_mul_of_nonneg_right (le_abs_self C) h13).trans ?_
  rw [mul_comm 2, mul_assoc]
  exact mul_le_mul_of_nonneg_left h9 (abs_nonneg C)

/-- The inequality of Cauchy-Schwarz for square roots. -/
private theorem integral_sqrt_mul_sqrt_le {A B : ℝ → ℝ} (hA : Integrable A) (hB : Integrable B)
    (hA0 : ∀ s, 0 ≤ A s) (hB0 : ∀ s, 0 ≤ B s) : (Integrable fun s => √(A s) * √(B s)) ∧
      ∫ s, √(A s) * √(B s) ≤ √(∫ s, A s) * √(∫ s, B s) := by
  have h {A : ℝ → ℝ} (hA : Integrable A) (hA0 : ∀ s, 0 ≤ A s) : MemLp (fun s => √(A s)) 2 := by
    rw [memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable hA.1)]
    exact hA.congr (.of_forall fun s => (Real.sq_sqrt (hA0 s)).symm)
  have h1 := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f := fun s => √(A s)) (g := fun s => √(B s)) (.of_forall fun _ => Real.sqrt_nonneg _)
    (.of_forall fun _ => Real.sqrt_nonneg _) (by simpa using h hA hA0) (by simpa using h hB hB0)
  simp only [Real.rpow_two, Real.sq_sqrt (hA0 _), Real.sq_sqrt (hB0 _), ← Real.sqrt_eq_rpow] at h1
  exact ⟨(h hA hA0).integrable_mul (h hB hB0), h1⟩

private theorem sqrt_mul_sqrt_le {a b P Q R : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hP : 0 ≤ P)
    (hQ : 0 ≤ Q) (hR : 0 ≤ R) :
    √(a * P + b * R) * √(a * Q) ≤ (a + b) * ((√P + √R) * √Q) := by
  have h1 : √(a * P + b * R) ≤ √(a + b) * (√P + √R) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity), add_sq, Real.sq_sqrt hP, Real.sq_sqrt hR]
    nlinarith [mul_nonneg ha hR, mul_nonneg hb hP,
      mul_nonneg (add_nonneg ha hb) (mul_nonneg (Real.sqrt_nonneg P) (Real.sqrt_nonneg R))]
  have h2 : √(a * Q) ≤ √(a + b) * √Q := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (by nlinarith [mul_nonneg hb hQ])
  refine (mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm, Real.mul_self_sqrt (by positivity)]

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y]

/-- **The norm with exponent four** over a flat region. -/
theorem IsFlatRegion.exists_pathFour_sq_le : ∃ C : ℝ,
    ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y},
      IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ → ∀ {v m : Fin 3 → ℝ}
      {D : Set (ℝ × ℂ)} {f : ℝ × ℂ → Y}, IsFlatRegion e v m D f → InjOn f D →
      ∀ (F : ℝ → Y → SpinorPair) (G : ℂ → ℂ → W), Continuous (fun p : ℝ × Y => F p.1 p.2) →
        ContDiff ℝ ∞ (fun p : ℂ × ℂ => G p.1 p.2) →
        HasCompactSupport (fun p : ℂ × ℂ => G p.1 p.2) → (∀ t y, y ∉ f '' D → F t y = 0) →
        (∀ b z : ℂ, (b.im, z) ∈ D → ‖F b.re (f (b.im, z))‖ ≤ ‖G b z‖) →
        pathFour e F ^ 2 ≤ C * (√(∫ b, ∫ z, ‖fderiv ℝ (fun b => G b z) b‖ ^ 2) +
          √(∫ b, ∫ z, ‖G b z‖ ^ 2)) * √(∫ b, ∫ z, ‖fderiv ℝ (G b) z‖ ^ 2) := by
  have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure ℂ).prod volume).IsAddHaarMeasure
  set θ : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2, 3 / 2, by norm_num, by norm_num⟩ with hθ
  obtain ⟨C, hC0, hC⟩ := exists_integral_cutoff_le W θ
  have hθs : Continuous fun t => θ t ^ 2 := θ.continuous.pow 2
  have hθc : HasCompactSupport fun t => θ t ^ 2 :=
    θ.hasCompactSupport.comp_left (g := (· ^ 2)) (by simp)
  have hθs' : Continuous fun t => deriv θ t ^ 2 :=
    (θ.contDiff.continuous_deriv (n := 1) le_rfl).pow 2
  have hθc' : HasCompactSupport fun t => deriv θ t ^ 2 :=
    θ.hasCompactSupport.deriv.comp_left (g := (· ^ 2)) (by simp)
  refine ⟨√C * ((∫ t, θ t ^ 2) + ∫ t, deriv θ t ^ 2),
    fun {e} he {v m D f} hf hi F G hF hG hGc h0 hFG => ?_⟩
  have := isFiniteMeasure_frameVolume he
  -- one interval of time
  have hFc : HasCompactSupport fun p : ℝ × Y => F p.1 p.2 := by
    refine HasCompactSupport.intro ((hGc.isCompact.image (f := fun p : ℂ × ℂ => p.1.re)
      (by fun_prop)).prod isCompact_univ) fun ⟨t, y⟩ hp => ?_
    by_cases hy : y ∈ f '' D
    · obtain ⟨⟨τ, z⟩, hz, rfl⟩ := hy
      refine norm_le_zero_iff.1 ((hFG ⟨t, τ⟩ z hz).trans_eq ?_)
      rw [show G ⟨t, τ⟩ z = 0 from image_eq_zero_of_notMem_tsupport (x := ((⟨t, τ⟩ : ℂ), z))
        (f := fun p : ℂ × ℂ => G p.1 p.2) fun h => hp ⟨⟨_, h, rfl⟩, trivial⟩, norm_zero]
    · exact h0 t y hy
  have hF4 : Integrable (fun p : ℝ × Y => ‖F p.1 p.2‖ ^ 4) (volume.prod (frameVolume e)) :=
    (hF.norm.pow 4).integrable_of_hasCompactSupport
      (hFc.mono fun p hp hp' => hp (by simp [show F p.1 p.2 = 0 from hp']))
  have h1 (s : ℝ) : ∫ p in Icc s (s + 1) ×ˢ univ, ‖F p.1 p.2‖ ^ 4 ∂(volume.prod (frameVolume e)) ≤
      ∫ b, ∫ z, ‖θ (b.re - s) • G b z‖ ^ 4 := by
    have hm : MeasurableSet (Icc s (s + 1) ×ˢ (univ : Set Y)) := measurableSet_Icc.prod .univ
    have hw : Integrable fun p : ℂ × ℂ => ‖θ (p.1.re - s) • G p.1 p.2‖ ^ 4 := by
      have h2 : Continuous fun p : ℂ × ℂ => θ (p.1.re - s) • G p.1 p.2 :=
        (θ.continuous.comp (by fun_prop)).smul hG.continuous
      exact (h2.norm.pow 4).integrable_of_hasCompactSupport
        (hGc.mono fun p hp hp' => hp (by simp [show G p.1 p.2 = 0 from hp']))
    rw [← integral_indicator hm, hf.integral_eq he hi (hF4.indicator hm) fun q hq => by
      simp [indicator, h0 _ _ hq]]
    refine integral_mono_of_nonneg (.of_forall fun b => integral_nonneg fun z =>
      indicator_nonneg (fun _ _ => indicator_nonneg (fun _ _ => by positivity) _) _)
        hw.integral_prod_left ?_
    filter_upwards [hw.prod_right_ae] with b hb
    refine integral_mono_of_nonneg (.of_forall fun z =>
      indicator_nonneg (fun _ _ => indicator_nonneg (fun _ _ => by positivity) _) _) hb
        (.of_forall fun z => ?_)
    by_cases hz : (b.im, z) ∈ D
    · refine (indicator_of_mem hz _).trans_le ?_
      by_cases hs : b.re ∈ Icc s (s + 1)
      · have hs' : (b.re, f (b.im, z)) ∈ Icc s (s + 1) ×ˢ (univ : Set Y) := ⟨hs, trivial⟩
        refine (indicator_of_mem hs' _).trans_le ?_
        have h5 : θ (b.re - s) = 1 := θ.one_of_mem_closedBall (by
          rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
          simp only [hθ]
          exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
        simp only [h5, one_smul]
        exact pow_le_pow_left₀ (norm_nonneg _) (hFG b z hz) 4
      · have hs' : (b.re, f (b.im, z)) ∉ Icc s (s + 1) ×ˢ (univ : Set Y) := fun h => hs h.1
        exact (indicator_of_notMem hs' _).trans_le (by positivity)
    · exact (indicator_of_notMem hz _).trans_le (by positivity)
  -- all intervals
  obtain ⟨⟨p1, p2⟩, p3, p4⟩ := continuous_fderiv_slice hG hGc
  obtain ⟨i1, j1⟩ := integral_weight hθs hθc p1 p2
  obtain ⟨i2, j2⟩ := integral_weight hθs' hθc' hG.continuous hGc
  obtain ⟨i3, j3⟩ := integral_weight hθs hθc p3 p4
  set A : ℝ → ℝ := fun s => (∫ p : ℂ × ℂ, θ (p.1.re - s) ^ 2 *
    ‖fderiv ℝ (fun b => G b p.2) p.1‖ ^ 2) + ∫ p : ℂ × ℂ, deriv θ (p.1.re - s) ^ 2 *
      ‖G p.1 p.2‖ ^ 2
  set B : ℝ → ℝ := fun s => ∫ p : ℂ × ℂ, θ (p.1.re - s) ^ 2 * ‖fderiv ℝ (G p.1) p.2‖ ^ 2
  have hA0 (s : ℝ) : 0 ≤ A s :=
    add_nonneg (integral_nonneg fun _ => by positivity) (integral_nonneg fun _ => by positivity)
  have hB0 (s : ℝ) : 0 ≤ B s := integral_nonneg fun _ => by positivity
  have h2 (s : ℝ) : windowFour e F s ^ 2 ≤ √C * (√(A s) * √(B s)) := by
    have h3 := hC G hG hGc s
    rw [windowFour, Real.sq_sqrt (Real.sqrt_nonneg _), ← Real.sqrt_mul (hA0 s), ← Real.sqrt_mul hC0,
      ← mul_assoc]
    exact Real.sqrt_le_sqrt ((h1 s).trans h3)
  obtain ⟨k1, k2⟩ := integral_sqrt_mul_sqrt_le (i1.fun_add i2) i3 hA0 hB0
  rw [pathFour, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (k1.const_mul √C)
    (.of_forall h2)).trans ?_
  rw [integral_const_mul, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left (k2.trans ?_) (Real.sqrt_nonneg C)
  rw [integral_add i1 i2, j1, j2, j3]
  have h3 {r : ℂ → ℂ → ℝ} : 0 ≤ ∫ b, ∫ z, r b z ^ 2 :=
    integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  exact sqrt_mul_sqrt_le (integral_nonneg fun _ => sq_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _) h3 h3 h3

end SeibergWitten.VortexSurface
