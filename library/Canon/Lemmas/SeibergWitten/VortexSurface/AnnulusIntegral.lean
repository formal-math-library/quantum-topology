/-
Integrals over graphs over the core of a tube.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.PolarPoint
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartOperator
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveSetting
import Canon.Lemmas.SeibergWitten.VortexSurface.TubeAnnulus

/-!
# Integrals over graphs over the core of a tube

Let a part of the zeros of a normal section be a graph over the core of a tube. In logarithmic
coordinates the integral over it is an integral over an annulus, and so one over a cylinder. We
compare them, with constants that depend only on the slope of the graph.

## Main results

* `SeibergWitten.VortexSurface.integral_onAnnulus`: integrals over an annulus.
* `SeibergWitten.VortexSurface.curveIntegral_annulus`: **integrals over the graph**.
* `SeibergWitten.VortexSurface.norm_derivMap_graph`: lengths of normal vectors.
-/

open Complex EmbeddedContact Filter Manifold MeasureTheory Metric
open SeibergWitten.LargeField SeibergWitten.VortexLine SeibergWitten.VortexPosition Set
open scoped ComplexConjugate ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} (T : LinearTube e)

/-- Functions on a cylinder of circumference one in logarithmic coordinates. -/
def onAnnulus {W : Type*} (f : ℝ → ℝ → W) (ζ : ℂ) : W :=
  f ((annulusPoint T ζ).re / T.period) ((annulusPoint T ζ).im / T.period)

theorem annulusPoint_discPoint (z : ℝ × ℝ) : ∃ n : ℤ,
    annulusPoint T (discPoint z) = T.period * (z.1 + (z.2 + n) * I) := by
  obtain ⟨n, hn⟩ := log_exp_exists (-(2 * Real.pi * (z.1 + z.2 * I)))
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  refine ⟨-n, ?_⟩
  rw [annulusPoint, discPoint, hn]
  push_cast
  field_simp
  ring

theorem onAnnulus_discPoint {W : Type*} {f : ℝ → ℝ → W} (hf : ∀ s, Function.Periodic (f s) 1)
    (z : ℝ × ℝ) : onAnnulus T f (discPoint z) = f z.1 z.2 := by
  obtain ⟨n, hn⟩ := annulusPoint_discPoint T z
  have hp := T.period_pos.ne'
  have h1 : (annulusPoint T (discPoint z)).re / T.period = z.1 := by
    rw [hn, re_ofReal_mul, mul_div_cancel_left₀ _ hp]
    simp
  have h2 : (annulusPoint T (discPoint z)).im / T.period = z.2 + n := by
    rw [hn, im_ofReal_mul, mul_div_cancel_left₀ _ hp]
    simp
  rw [onAnnulus, h1, h2]
  simpa using (hf z.1).int_mul n z.2

/-- Functions on a cylinder are smooth functions of a branch of the logarithm. -/
theorem exists_onAnnulus_eq {W : Type*} {f : ℝ → ℝ → W} (hf : ∀ s, Function.Periodic (f s) 1)
    {ζ : ℂ} (hζ : ζ ≠ 0) : ∃ B : ℂ → ℝ × ℝ, ContDiffAt ℝ ∞ B ζ ∧
      onAnnulus T f =ᶠ[𝓝 ζ] fun x => f (B x).1 (B x).2 := by
  obtain ⟨B, U, hU, hζU, hB, -, hBU⟩ := exists_annulusPoint_eq T hζ
  have h1 : ContDiffAt ℝ ∞ B ζ :=
    (((hB.contDiffOn hU).of_le le_top).restrict_scalars ℝ).contDiffAt (hU.mem_nhds hζU)
  refine ⟨fun x => ((B x).re / T.period, (B x).im / T.period),
    ((reCLM.contDiff.contDiffAt.comp ζ h1).div_const _).prodMk
      ((imCLM.contDiff.contDiffAt.comp ζ h1).div_const _), ?_⟩
  filter_upwards [hU.mem_nhds hζU] with x hx
  obtain ⟨n, hn⟩ := (hBU x hx).2.2
  have h2 : (B x).re = (annulusPoint T x).re := by simp [hn]
  have h3 : (B x).im / T.period = (annulusPoint T x).im / T.period + n := by
    rw [hn]
    simp [add_div, T.period_pos.ne']
  simp only [onAnnulus, h2, h3]
  simpa using ((hf _).int_mul n _).symm

/-- Compact intervals give compact annuli. -/
theorem isCompact_annulus (b c : ℝ) :
    IsCompact {ζ | ζ ≠ 0 ∧ (annulusPoint T ζ).re ∈ Icc b c} := by
  have h1 : {ζ | ζ ≠ 0 ∧ (annulusPoint T ζ).re ∈ Icc b c} =
      {ζ | Real.exp (-(2 * Real.pi * (c / T.period))) ≤ ‖ζ‖ ∧
        ‖ζ‖ ≤ Real.exp (-(2 * Real.pi * (b / T.period)))} := by
    refine Set.ext fun ζ => ⟨fun h => ?_, fun h => ?_⟩
    · exact ⟨not_lt.1 fun h1 => h.2.2.not_gt ((lt_annulusPoint_re T h.1 c).1.2 h1),
        not_lt.1 fun h1 => h.2.1.not_gt ((lt_annulusPoint_re T h.1 b).2.2 h1)⟩
    · have h0 : ζ ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans_le h.1)
      exact ⟨h0, not_lt.1 fun h1 => h.2.not_gt ((lt_annulusPoint_re T h0 b).2.1 h1),
        not_lt.1 fun h1 => h.1.not_gt ((lt_annulusPoint_re T h0 c).1.1 h1)⟩
  rw [h1]
  exact (isCompact_closedBall (0 : ℂ) _).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)) fun ζ hζ => by simpa using hζ.2

/-- **Integrals over an annulus** as integrals over a cylinder. -/
theorem integral_onAnnulus {G : ℝ → ℝ → ℝ} (hG : Continuous fun z : ℝ × ℝ => G z.1 z.2)
    (hG1 : ∀ s, Function.Periodic (G s) 1) {b c : ℝ}
    (hG0 : ∀ s t, T.period * s ∉ Icc b c → G s t = 0) :
    ∫ ζ in {ζ | ζ ≠ 0 ∧ (annulusPoint T ζ).re ∈ Icc b c},
        onAnnulus T G ζ * ‖-(T.period / (2 * Real.pi)) / ζ‖ ^ 2 =
      T.period ^ 2 * ∫ s, ∫ t in (0 : ℝ)..1, G s t := by
  have hp := T.period_pos
  have hπ := Real.two_pi_pos
  set K : Set ℂ := {ζ | ζ ≠ 0 ∧ (annulusPoint T ζ).re ∈ Icc b c} with hK
  let X (ζ : ℂ) : ℝ := onAnnulus T G ζ * ‖-(T.period / (2 * Real.pi)) / ζ‖ ^ 2
  have h0 (z : ℝ × ℝ) : discPoint z ≠ 0 := exp_ne_zero _
  have hzK (z : ℝ × ℝ) : discPoint z ∈ K ↔ T.period * z.1 ∈ Icc b c := by
    obtain ⟨n, hn⟩ := annulusPoint_discPoint T z
    have h1 : (annulusPoint T (discPoint z)).re = T.period * z.1 := by
      rw [hn, re_ofReal_mul]
      simp
    rw [hK, mem_ofPred_eq, h1]
    exact and_iff_right (h0 z)
  have hKc : IsCompact K := isCompact_annulus T b c
  obtain ⟨R, hR, hKR⟩ := hKc.isBounded.subset_ball_lt 0 0
  have h1 (z : ℝ × ℝ) : (2 * Real.pi * ‖discPoint z‖) ^ 2 • K.indicator X (discPoint z) =
      T.period ^ 2 * G z.1 z.2 := by
    by_cases hz : T.period * z.1 ∈ Icc b c
    · have h4 : ‖discPoint z‖ ≠ 0 := norm_ne_zero_iff.2 (h0 z)
      rw [indicator_of_mem ((hzK z).2 hz)]
      simp only [X]
      rw [onAnnulus_discPoint T hG1, smul_eq_mul, norm_div, norm_neg, norm_div, norm_mul, norm_real,
        norm_real, Real.norm_of_nonneg hp.le, Real.norm_of_nonneg Real.pi_pos.le,
        Complex.norm_ofNat]
      field_simp
    · rw [indicator_of_notMem (fun h => hz ((hzK z).1 h)), hG0 _ _ hz, smul_zero, mul_zero]
  have h2 := setIntegral_indicator (μ := volume) (s := ball 0 R) (f := X) hKc.measurableSet
  rw [inter_eq_self_of_subset_right hKR, setIntegral_ball_eq_discPoint _ hR 0] at h2
  simp only [h1] at h2
  have h3 {s : ℝ} : s ∈ Icc (b / T.period) (c / T.period) ↔ T.period * s ∈ Icc b c := by
    rw [mem_Icc, mem_Icc, div_le_iff₀' hp, le_div_iff₀' hp]
  have h4 : Icc (b / T.period) (c / T.period) ×ˢ Ico (0 : ℝ) (0 + 1) ⊆
      Ioi (-Real.log R / (2 * Real.pi)) ×ˢ Ico (0 : ℝ) (0 + 1) := by
    refine prod_mono (fun s hs => ?_) Subset.rfl
    have h5 := mem_ball_zero_iff.1 (hKR ((hzK (s, 0)).2 (h3.1 hs)))
    rw [norm_discPoint, ← Real.lt_log_iff_exp_lt hR] at h5
    rw [mem_Ioi, div_lt_iff₀' hπ]
    linarith
  rw [← h2, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (measurableSet_Ioi.prod measurableSet_Ico) h4 fun z hz => by
      rw [hG0 _ _ fun h => hz.2 ⟨h3.2 h, hz.1.2⟩, mul_zero], Measure.volume_eq_prod,
    setIntegral_prod]
  · rw [← integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => by
      simp [hG0 s _ fun h => hs (h3.2 h)]]
    refine integral_congr_ae (.of_forall fun s => ?_)
    simp only []
    rw [integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ico_eq_integral_Ioo, zero_add]
  · exact ((continuous_const.mul hG).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Subset.rfl Ico_subset_Icc_self)

variable {T} {a : ℂ → ℂ} {J : Set ℝ} (hJ : IsOpen J) (ha : ContDiffOn ℝ ∞ a (re ⁻¹' J))
  (hap : ∀ z, a (z + T.period * I) = a z)

include hap in
/-- All points of the graph have logarithmic coordinates. -/
theorem exists_annulusMap_eq {z : ℂ} (hz : ‖a z‖ < T.radius) :
    ∃ ζ, ζ ≠ 0 ∧ (annulusPoint T ζ).re = z.re ∧ annulusMap T a ζ = (z.re, T (z.im, a z)) := by
  have hp := T.period_pos.ne'
  obtain ⟨n, hn⟩ := annulusPoint_discPoint T (z.re / T.period, z.im / T.period)
  have h1 := annulusMap_eq hap (B := fun _ => z)
    (ζ := discPoint (z.re / T.period, z.im / T.period)) hz ⟨-n, by
      rw [hn]
      push_cast
      have hp' : (T.period : ℂ) ≠ 0 := by exact_mod_cast hp
      field_simp
      linear_combination -re_add_im z⟩
  refine ⟨_, exp_ne_zero _, h1.2.1.symm, h1.1.trans ?_⟩
  rw [graphCoordinates, add_zero]

include hap in
theorem graphTilt_periodic (n : ℤ) (z γ : ℂ) :
    graphTilt T a (z + n * (T.period * I)) γ = graphTilt T a z γ := by
  have h1 : Function.Periodic a (n * (T.period * I)) :=
    (show Function.Periodic a (T.period * I) from hap).int_mul n
  have h2 := fderiv_comp_add_right (𝕜 := ℝ) (f := a) (x := z) (n * (T.period * I))
  have h3 : (z + n * (T.period * I)).im = z.im + n * T.period := by simp
  rw [funext h1] at h2
  rw [graphTilt, graphTilt, ← h2, h1, h3,
    (show Function.Periodic T.rotation T.period from T.rotation_add).int_mul n,
    (show Function.Periodic T.shear T.period from T.shear_add).int_mul n]

/-- The area of the surface in logarithmic coordinates. -/
theorem sqrt_pairQuaternion {γ w w' : ℂ} {C : ℝ} (hC : 0 ≤ C) (hw : ‖w‖ ≤ C * ‖γ‖)
    (hw' : ‖w'‖ ≤ C * ‖γ‖) :
    let h := pairQuaternion (γ, w)
    let h' := pairQuaternion (γ * I, w')
    ‖γ‖ ^ 2 ≤ √(‖h‖ ^ 2 * ‖h'‖ ^ 2 - ⟪h, h'⟫ ^ 2) ∧
      √(‖h‖ ^ 2 * ‖h'‖ ^ 2 - ⟪h, h'⟫ ^ 2) ≤ (1 + C) ^ 2 * ‖γ‖ ^ 2 := by
  intro h h'
  have h1 : ⟪h, h'⟫ = w.re * w'.re + w.im * w'.im := by
    have h2 (x y : ℍ[ℝ]) :
        ⟪x, y⟫ = x.re * y.re + x.imI * y.imI + x.imJ * y.imJ + x.imK * y.imK := by
      simp [Quaternion.inner_def]
    obtain ⟨a1, a2, a3, a4⟩ := pairQuaternion_apply (γ, w)
    obtain ⟨b1, b2, b3, b4⟩ := pairQuaternion_apply (γ * I, w')
    rw [h2, a1, a2, a3, a4, b1, b2, b3, b4]
    simp
    ring
  have h2 : ‖h‖ ^ 2 = ‖γ‖ ^ 2 + ‖w‖ ^ 2 := norm_pairQuaternion_sq _
  have h3 : ‖h'‖ ^ 2 = ‖γ‖ ^ 2 + ‖w'‖ ^ 2 := by
    have h4 := norm_pairQuaternion_sq (γ * I, w')
    rwa [norm_mul, norm_I, mul_one] at h4
  have h4 : (w.re * w'.re + w.im * w'.im) ^ 2 ≤ ‖w‖ ^ 2 * ‖w'‖ ^ 2 := by
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    nlinarith [sq_nonneg (w.re * w'.im - w.im * w'.re)]
  have h5 : ‖w‖ ^ 2 ≤ (C * ‖γ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw 2
  have h6 : ‖w'‖ ^ 2 ≤ (C * ‖γ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw' 2
  rw [h1, h2, h3]
  constructor
  · refine Real.le_sqrt_of_sq_le ?_
    nlinarith [mul_nonneg (sq_nonneg ‖γ‖) (sq_nonneg ‖w‖),
      mul_nonneg (sq_nonneg ‖γ‖) (sq_nonneg ‖w'‖)]
  · refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h7 : ‖γ‖ ^ 2 + ‖w‖ ^ 2 ≤ (1 + C) ^ 2 * ‖γ‖ ^ 2 := by
      nlinarith [mul_nonneg hC (sq_nonneg ‖γ‖)]
    have h8 : ‖γ‖ ^ 2 + ‖w'‖ ^ 2 ≤ (1 + C) ^ 2 * ‖γ‖ ^ 2 := by
      nlinarith [mul_nonneg hC (sq_nonneg ‖γ‖)]
    nlinarith [mul_le_mul h7 h8 (by positivity) (by positivity),
      sq_nonneg (w.re * w'.re + w.im * w'.im)]

/-- The tangent vectors in logarithmic coordinates. -/
def annulusVector (T : LinearTube e) (a : ℂ → ℂ) (α ζ : ℂ) : ℍ[ℝ] :=
  let γ := -(T.period / (2 * Real.pi)) / ζ * α
  pairQuaternion (γ, graphTilt T a (annulusPoint T ζ) γ)

include hJ ha hap in
theorem continuousOn_annulusVector (α : ℂ) :
    ContinuousOn (annulusVector T a α) {ζ | ζ ≠ 0 ∧ (annulusPoint T ζ).re ∈ J} := by
  intro ζ hζ
  obtain ⟨B, U, hU, hζU, hB, hBζ, hBU⟩ := exists_annulusPoint_eq T hζ.1
  have h1 : ContinuousAt B ζ := hB.continuousOn.continuousAt (hU.mem_nhds hζU)
  have h2 : ContinuousAt (fun ζ => -(T.period / (2 * Real.pi)) / ζ * α : ℂ → ℂ) ζ :=
    (continuousAt_const.div continuousAt_id hζ.1).mul continuousAt_const
  have h3 : ContDiffAt ℝ ∞ a (B ζ) := by
    rw [hBζ]
    exact ha.contDiffAt ((hJ.preimage continuous_re).mem_nhds hζ.2)
  have h4 : ContinuousAt (fun x => fderiv ℝ a (B x)) ζ :=
    ContinuousAt.comp (g := fderiv ℝ a) (h3.fderiv_right (m := 0) (by simp)).continuousAt h1
  have h5 : ContinuousAt (fun x => a (B x)) ζ := ContinuousAt.comp (g := a) h3.continuousAt h1
  have h6 : ContinuousAt (fun x => (B x).im) ζ := continuous_im.continuousAt.comp h1
  have h7 : ContinuousAt (fun x => flow (T.rotation (B x).im) (T.shear (B x).im) (a (B x))) ζ :=
    ((continuousAt_const.mul (continuous_ofReal.continuousAt.comp
      (T.contDiff_rotation.continuous.continuousAt.comp h6))).mul h5).add
      ((T.contDiff_shear.continuous.continuousAt.comp h6).mul
        (continuous_conj.continuousAt.comp h5))
  have h8 := (h4.clm_apply h2).sub
    ((continuous_ofReal.continuousAt.comp (continuous_im.continuousAt.comp h2)).mul h7)
  refine ContinuousAt.continuousWithinAt ((pairQuaternion.continuous.continuousAt.comp
    (h2.prodMk h8)).congr ?_)
  filter_upwards [hU.mem_nhds hζU] with x hx
  obtain ⟨n, hn⟩ := (hBU x hx).2.2
  simp only [annulusVector]
  rw [← graphTilt_periodic hap n (annulusPoint T x), ← hn]
  rfl

variable [T2Space Y] [CompactSpace Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

include hJ ha hap in
/-- **The integral over a graph** and integrals over the cylinder. -/
theorem curveIntegral_annulus (hS : IsCurveSetting he u v Ω σ P B d foot R)
    (har : ∀ z, z.re ∈ J → ‖a z‖ < T.radius)
    (h0 : ∀ z : ℂ, z.re ∈ J → (z.re, T (z.im, a z)) ∈ interior Ω ∧ σ z.re (T (z.im, a z)) = 0)
    {C : ℝ} (hC : 0 ≤ C) (haC : ∀ z, z.re ∈ J → ∀ γ, ‖graphTilt T a z γ‖ ≤ C * ‖γ‖) {b c : ℝ}
    (hbc : Icc b c ⊆ J) {φ : ℝ → Y → ℝ} (hφ : Continuous fun p : ℝ × Y => φ p.1 p.2)
    (hφ0 : ∀ t y, 0 ≤ φ t y) (hφF : ∀ t y, σ t y = 0 → φ t y ≠ 0 →
      ∃ z : ℂ, z.re ∈ Icc b c ∧ (t, y) = (z.re, T (z.im, a z))) {G : ℝ → ℝ → ℝ}
    (hG : Continuous fun z : ℝ × ℝ => G z.1 z.2) (hG1 : ∀ s, Function.Periodic (G s) 1)
    (hG0 : ∀ s t, T.period * s ∉ Icc b c → G s t = 0) (hG2 : ∀ s t, 0 ≤ G s t) {M : ℝ}
    (hM : 0 ≤ M) :
    ((∀ ζ, ζ ≠ 0 → (annulusPoint T ζ).re ∈ Icc b c →
      φ (annulusMap T a ζ).1 (annulusMap T a ζ).2 ≤ M * onAnnulus T G ζ) →
        curveIntegral e σ foot φ ≤
          (1 + C) ^ 2 * M * (T.period ^ 2 * ∫ s, ∫ t in (0 : ℝ)..1, G s t)) ∧
    ((∀ ζ, ζ ≠ 0 → (annulusPoint T ζ).re ∈ Icc b c →
      onAnnulus T G ζ ≤ M * φ (annulusMap T a ζ).1 (annulusMap T a ζ).2) →
        T.period ^ 2 * ∫ s, ∫ t in (0 : ℝ)..1, G s t ≤ M * curveIntegral e σ foot φ) := by
  set K : Set ℂ := {ζ | ζ ≠ 0 ∧ (annulusPoint T ζ).re ∈ Icc b c} with hK
  set U : Set ℂ := {ζ | ζ ≠ 0 ∧ (annulusPoint T ζ).re ∈ J} with hU
  have hKU : K ⊆ U := fun ζ hζ => ⟨hζ.1, hbc hζ.2⟩
  have hKc : IsCompact K := isCompact_annulus T b c
  have hUo : IsOpen U := isOpen_annulus hJ
  have hF (ζ : ℂ) (hζ : ζ ∈ U) := mfderiv_annulusMap hJ ha hap har hζ.1 hζ.2
  let A (ζ : ℂ) : ℝ := √(‖annulusVector T a 1 ζ‖ ^ 2 * ‖annulusVector T a I ζ‖ ^ 2 -
    ⟪annulusVector T a 1 ζ, annulusVector T a I ζ⟫ ^ 2)
  have hA (ζ : ℂ) (hζ : ζ ∈ U) : ‖-(T.period / (2 * Real.pi)) / ζ‖ ^ 2 ≤ A ζ ∧
      A ζ ≤ (1 + C) ^ 2 * ‖-(T.period / (2 * Real.pi)) / ζ‖ ^ 2 := by
    have h1 := haC _ hζ.2 (-(T.period / (2 * Real.pi)) / ζ * 1)
    have h2 := haC _ hζ.2 (-(T.period / (2 * Real.pi)) / ζ * I)
    rw [mul_one] at h1
    rw [norm_mul _ I, norm_I, mul_one] at h2
    have h3 := sqrt_pairQuaternion hC h1 h2
    simp only [A, annulusVector, mul_one]
    exact h3
  have hAc : ContinuousOn A U := by
    have h1 := continuousOn_annulusVector hJ ha hap 1
    have h2 := continuousOn_annulusVector hJ ha hap I
    exact (((h1.norm.pow 2).mul (h2.norm.pow 2)).sub ((h1.inner h2).pow 2)).sqrt
  have h1 : curveIntegral e σ foot φ =
      ∫ ζ in K, φ (annulusMap T a ζ).1 (annulusMap T a ζ).2 * A ζ := by
    refine curveIntegral_eq_integral hS.contMDiff_field hS.field_ne_zero hS.contMDiff
      hS.dotProduct_self hS.isNormalSection hS.isRetraction hS.exists_norm_le hUo hKc hKU
      (fun ζ hζ => (hF ζ hζ).1.contMDiffWithinAt) (injOn_annulusMap har) (fun ζ hζ => h0 _ hζ.2)
      (fun ζ hζ => ⟨(hF ζ hζ).2 1, (hF ζ hζ).2 I, LinearIndependent.pair_iff.2 fun s t hst => ?_⟩)
      hφ fun t y h1 h2 => ?_
    · rw [← map_smul, ← map_smul, ← map_add] at hst
      have h1 := (norm_le_norm_pairQuaternion _).trans_eq (norm_eq_zero.2 hst)
      have h2 := congrArg Prod.fst (norm_le_zero_iff.1 h1)
      have h3 : -(T.period / (2 * Real.pi)) / ζ * (s + t * I) = 0 := by
        refine Eq.trans ?_ h2
        simp
        ring
      have h4 : s + t * I = 0 := (mul_eq_zero.1 h3).resolve_left
        (div_ne_zero (by simp [T.period_pos.ne']) hζ.1)
      exact ⟨by simpa using congrArg re h4, by simpa using congrArg im h4⟩
    · obtain ⟨z, hz, hzt⟩ := hφF t y h1 h2
      obtain ⟨ζ, h3, h4, h5⟩ := exists_annulusMap_eq hap (har z (hbc hz))
      exact ⟨ζ, ⟨h3, h4 ▸ hz⟩, h5.trans hzt.symm⟩
  have h2 := integral_onAnnulus T hG hG1 hG0
  have hFc : ContinuousOn (annulusMap T a) K :=
    fun ζ hζ => (hF ζ (hKU hζ)).1.continuousAt.continuousWithinAt
  have i1 : IntegrableOn (fun ζ => φ (annulusMap T a ζ).1 (annulusMap T a ζ).2 * A ζ) K :=
    ((hφ.comp_continuousOn hFc).mul (hAc.mono hKU)).integrableOn_compact hKc
  have i2 : IntegrableOn (fun ζ => onAnnulus T G ζ * ‖-(T.period / (2 * Real.pi)) / ζ‖ ^ 2) K := by
    refine ContinuousOn.integrableOn_compact hKc (.mul (fun ζ hζ => ?_) ?_)
    · obtain ⟨B, hB, hBG⟩ := exists_onAnnulus_eq T hG1 hζ.1
      exact ((hG.continuousAt.comp hB.continuousAt).congr hBG.symm).continuousWithinAt
    · exact (continuousOn_const.div continuousOn_id fun ζ hζ => hζ.1).norm.pow 2
  rw [← h2, h1, ← integral_const_mul, ← integral_const_mul]
  refine ⟨fun h => setIntegral_mono_on i1 (i2.const_mul _) hKc.measurableSet fun ζ hζ => ?_,
    fun h => setIntegral_mono_on i2 (i1.const_mul _) hKc.measurableSet fun ζ hζ => ?_⟩
  · refine (mul_le_mul (h ζ hζ.1 hζ.2) (hA ζ (hKU hζ)).2 (Real.sqrt_nonneg _)
      (mul_nonneg hM (hG2 _ _))).trans_eq ?_
    ring
  · refine (mul_le_mul (h ζ hζ.1 hζ.2) (hA ζ (hKU hζ)).1 (sq_nonneg _)
      (mul_nonneg hM (hφ0 _ _))).trans_eq ?_
    ring

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
include hJ ha in
/-- The normal vectors of a graph have the size of their coordinates. -/
theorem norm_derivMap_graph (hS : IsCurveSetting he u v Ω σ P B d foot R)
    (haT : ∀ z, z.re ∈ J → ‖a z‖ < T.radius ∧
      ∀ᶠ p : ℝ × Y in 𝓝 (z.re, T (z.im, a z)), v p.1 p.2 = ![1, 0, 0])
    (h0 : ∀ z : ℂ, z.re ∈ J → (z.re, T (z.im, a z)) ∈ interior Ω ∧ σ z.re (T (z.im, a z)) = 0)
    {C : ℝ} (hC : 0 ≤ C) (haC : ∀ z, z.re ∈ J → ∀ γ, ‖graphTilt T a z γ‖ ≤ C * ‖γ‖) {z : ℂ}
    (hz : z.re ∈ J) (β : ℂ) :
    let w := derivMap e σ (z.re, T (z.im, a z)) (pairQuaternion (0, β))
    ‖β‖ ≤ (1⁻¹ + (1 + C) * (1 + 1)) * ‖w‖ ∧ ‖w‖ ≤ (1⁻¹ + (1 + C) * (1 + 1)) * ‖β‖ := by
  have hO : IsOpen (re ⁻¹' J) := hJ.preimage continuous_re
  obtain ⟨N, hN, hN1, -⟩ := exists_isComplexChart_graph (he := he) hJ ha haT hO
    (differentiable_id (𝕜 := ℂ)).differentiableOn fun z hz => hz
  have hG0 (x : ℂ) : graphCoordinates T a id (x, 0) = (x.re, T (x.im, a x)) := by
    simp only [graphCoordinates, id, add_zero]
  have h1 (x : ℂ × ℂ) : boxQuaternion he (graphCoordinates T a id) (z, 0) x =
      pairQuaternion (1 * x.1, graphTilt T a z x.1 + x.2) := by
    refine injective_tangentVector he (p := graphCoordinates T a id (z, 0)) ?_
    have h2 := mfderiv_graphCoordinates T a id (x := (z, 0)) differentiableAt_id
      ((ha.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)) (by simpa using (haT z hz).1) x
    rw [tangentVector_boxQuaternion, boxDeriv_eq_mfderiv ((hN.contMDiffOn.contMDiffAt
      (hN.isOpen.mem_nhds (hN1 z hz))).mdifferentiableAt (by simp)), h2]
    refine congrArg (fun q => tangentVector e _ (pairQuaternion q)) (Prod.ext ?_ ?_)
    · simp
    · simp [graphTilt]
      ring
  have h2 := (hN.isCurvePoint hS.contMDiff_field hS.field_ne_zero hS.contMDiff hS.dotProduct_self
    hS.isNormalSection (hN1 z hz) (K := 1⁻¹ + (1 + C) * (1 + 1))
      (fun x => ?_) ?_).norm_chartNormal β
  · rw [chartNormal, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply, h1, hG0] at h2
    simpa [graphTilt] using h2
  · rw [h1]
    refine norm_graph_le (α := x.1) (b := x.2) hC one_pos (by simp) (by simp) ?_
    rw [one_mul]
    exact haC z hz _
  · filter_upwards [hO.mem_nhds hz] with x hx
    rw [hG0]
    exact h0 x hx

end SeibergWitten.VortexSurface
