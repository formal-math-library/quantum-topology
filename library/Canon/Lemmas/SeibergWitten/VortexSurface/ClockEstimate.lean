/-
The clock of solutions of the Seiberg-Witten equations near an approximate solution.
-/
import Canon.Lemmas.SeibergWitten.LargeField.VacuumCurvature
import Canon.Lemmas.SeibergWitten.VortexSurface.ClockVariation
import Canon.Lemmas.SeibergWitten.VortexSurface.GaugeVariation
import Canon.Lemmas.SeibergWitten.VortexSurface.SmallSolution

/-!
# The clock of solutions near an approximate solution

Two solutions of the Seiberg-Witten equations on the product of the line with a closed
three-manifold may have the same clock, the mean of their curvatures against a one-form. Then the
difference of their variations from an approximate solution is orthogonal to the field of the clock.
We may add `L* U` to this field, where `L` is the linearised equation, since the difference solves
this equation up to products of variations.

## Main results

* `SeibergWitten.VortexSurface.IsGaugeVariation.curvatureMean_sub`: clocks and variations.
* `SeibergWitten.VortexSurface.IsGaugeVariation.abs_integral_inner_sub_le`: two solutions with the
  same clock.
-/

open Complex Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {A φ A₁ φ₁ A₂ φ₂ : ℝ → Y → ℍ[ℝ]} {θ₁ θ₂ : ℝ → Y → ℝ} {V₁ V₂ : ℝ → Y → SpinorPair}

include hu hu0

omit [T2Space Y] [CompactSpace Y] in
/-- The clock does not depend on the gauge. -/
theorem curvatureMean_eq_of_forall_exists (b : ℝ → ℝ) (η : Y → Fin 3 → ℝ)
    {z z' : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z)
    (h : ∀ t, ∃ g ∈ gaugeGroup Y, gaugeField he u g (z t) = z' t) :
    curvatureMean he u b η z' = curvatureMean he u b η z := by
  have h1 (t : ℝ) : starCurvature he u (z' t).1 = starCurvature he u (z t).1 := by
    obtain ⟨g, hg, h1⟩ := h t
    rw [← h1, starCurvature_gaugeField (contMDiff_direction he u hu hu0)
      (fun y => dotProduct_direction_self he u (hu0 y)) hg (isSmoothField_slice hz t)]
  simp only [curvatureMean, h1]

/-- **The clocks of two pairs** differ by the product of the variations with the field of the clock,
in any gauge. -/
theorem IsGaugeVariation.curvatureMean_sub {b : ℝ → ℝ} (hb : Continuous b)
    (hbc : HasCompactSupport b) {η : Y → Fin 3 → ℝ} (hη : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ η)
    (h₁ : IsGaugeVariation he u A φ A₁ φ₁ θ₁ V₁) (h₂ : IsGaugeVariation he u A φ A₂ φ₂ θ₂ V₂)
    (hs : ∀ X ∈ ({A₁, φ₁, A₂, φ₂} : Set (ℝ → Y → ℍ[ℝ])),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => X p.1 p.2) :
    curvatureMean he u b η (fun t => (fun y => imPart (A₁ t y), φ₁ t)) -
      curvatureMean he u b η (fun t => (fun y => imPart (A₂ t y), φ₂ t)) =
        ∫ p : ℝ × Y, ⟪clockField he b η p.1 p.2, V₁ p.1 p.2 - V₂ p.1 p.2⟫
          ∂(volume.prod (frameVolume e)) := by
  have key {A' φ' : ℝ → Y → ℍ[ℝ]} {θ : ℝ → Y → ℝ} {V : ℝ → Y → SpinorPair}
      (h : IsGaugeVariation he u A φ A' φ' θ V)
      (hA' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A' p.1 p.2)
      (hφ' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ' p.1 p.2) :
      ∃ z : ℝ → MonopoleFloer.Field Y, IsSmoothFamily z ∧ curvatureMean he u b η z =
        curvatureMean he u b η (fun t => (fun y => imPart (A' t y), φ' t)) ∧
          ∀ t y k, (z t).1 y k = imPart (A t y) k + 2 * imPart (V t y).fst k := by
    have h1 : IsSmoothFamily fun t => ((fun y => imPart (A' t y), φ' t) : MonopoleFloer.Field Y) :=
      ⟨imVecCLM.contMDiff.comp hA', hφ'⟩
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × Y => exp (θ p.1 p.2 * I) :=
      (ofRealCLM.contDiff.mul contDiff_const).cexp.comp_contMDiff h.contMDiff_phase
    refine ⟨fun t => gaugeField he u (fun y => exp (θ t y * I)) (fun y => imPart (A' t y), φ' t),
      isSmoothFamily_gaugeField he hu hu0 h1 h2 fun t y => norm_exp_ofReal_mul_I _,
      curvatureMean_eq_of_forall_exists hu hu0 b η h1 fun t => ⟨_, ⟨h2.comp
        (contMDiff_const.prodMk contMDiff_id), fun y => norm_exp_ofReal_mul_I _⟩, rfl⟩,
      fun t y k => ?_⟩
    rw [gaugeField_exp_fst (IsSmoothFunctionFamily.contMDiff h.contMDiff_phase t)]
    exact h.imPart_sub t y k
  obtain ⟨z₁, hz₁, h3, h4⟩ := key h₁ (hs _ (by simp)) (hs _ (by simp))
  obtain ⟨z₂, hz₂, h5, h6⟩ := key h₂ (hs _ (by simp)) (hs _ (by simp))
  rw [← h3, ← h5]
  refine VortexSurface.curvatureMean_sub he hu hu0 hb hbc hη hz₂ hz₁
    (V := fun t y => V₁ t y - V₂ t y) fun t y => funext fun k => ?_
  have h7 (a b : ℍ[ℝ]) : imPart (a - b) k = imPart a k - imPart b k := by
    fin_cases k <;> simp [imPart]
  rw [Pi.sub_apply, h4, h6, Pi.smul_apply, WithLp.sub_fst, h7, smul_eq_mul]
  ring

/-- **The adjoint equation** for variations without compact support. -/
theorem integral_inner_pathHessian_of_isTestField
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
    {U V : ℝ → Y → SpinorPair} (hU : IsTestField univ U)
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => V p.1 p.2) :
    ∫ p : ℝ × Y, ⟪pathHessian he u (-1) A φ U p.1 p.2, V p.1 p.2⟫ ∂(volume.prod (frameVolume e)) =
      ∫ p : ℝ × Y, ⟪U p.1 p.2, pathHessian he u 1 A φ V p.1 p.2⟫
        ∂(volume.prod (frameVolume e)) := by
  obtain ⟨R₁, h1⟩ := hU.exists_forall_eq_zero
  obtain ⟨R₂, h2⟩ := (hU.pathHessian (he := he) hu hu0 hA hφ (-1)).exists_forall_eq_zero
  let c : ContDiffBump (0 : ℝ) := ⟨max 0 (max R₁ R₂) + 1, max 0 (max R₁ R₂) + 2, by positivity,
    by linarith⟩
  have hc (t : ℝ) (ht : ¬max R₁ R₂ < |t|) : c t = 1 ∧ deriv c t = 0 := by
    have h3 : c =ᶠ[𝓝 t] 1 := c.eventuallyEq_one_of_mem_ball (by
      rw [mem_ball_zero_iff, Real.norm_eq_abs]
      exact (not_lt.1 ht).trans_lt (by
        change _ < max 0 (max R₁ R₂) + 1
        linarith [le_max_right 0 (max R₁ R₂)]))
    exact ⟨h3.self_of_nhds, h3.deriv_eq.trans (deriv_const _ _)⟩
  have hcV : IsTestField univ fun t y => c t • V t y :=
    ⟨(c.contDiff.contMDiff.comp contMDiff_fst).smul hV,
      (c.hasCompactSupport.isCompactPath_smul c.continuous hV.continuous).2, subset_univ _⟩
  have h3 := integral_inner_pathHessian (he := he) hu hu0 hA hφ hcV hU 1
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun p => ?_))
    (h3.symm.trans (integral_congr_ae (ae_of_all _ fun p => ?_)))
  · by_cases hp : max R₁ R₂ < |p.1|
    · simp only [h2 p.1 p.2 ((le_max_right _ _).trans_lt hp), inner_zero_left, inner_zero_right]
    · simp only [(hc _ hp).1, one_smul]
      exact real_inner_comm _ _
  · by_cases hp : max R₁ R₂ < |p.1|
    · simp only [h1 p.1 p.2 ((le_max_left _ _).trans_lt hp), inner_zero_left, inner_zero_right]
    · have h4 := pathHessian_smul_time (he := he) (u := u) (A := A) (φ := φ) (s := 1) (y := p.2)
        (c.contDiff.differentiable (n := ∞) (by simp) p.1) (hV.mdifferentiableAt (by simp))
      simp only [h4, (hc _ hp).1, (hc _ hp).2, one_smul]
      rw [real_inner_comm]
      simp [pathSymbol]

omit hu hu0

omit [T2Space Y] in
/-- Continuous functions between two times. -/
private theorem memLp_restrict_Icc
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {f : ℝ × Y → SpinorPair}
    (hf : Continuous f) (K : ℝ) :
    MemLp f 2 ((volume.prod (frameVolume e)).restrict (Icc (-K) K ×ˢ univ)) := by
  have := isFiniteMeasure_frameVolume he
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  have h1 : IsFiniteMeasure ((volume.prod (frameVolume e)).restrict (Icc (-K) K ×ˢ univ)) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
    infer_instance
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
    (s := Icc (-K) K ×ˢ (univ : Set Y)) hf.continuousOn
  exact .of_bound hf.aestronglyMeasurable C
    (ae_restrict_of_forall_mem (measurableSet_Icc.prod .univ) hC)

/-- The inequality of Cauchy and Schwarz between two times. -/
private theorem setIntegral_norm_mul_norm_le
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {f g : ℝ × Y → SpinorPair}
    (hf : Continuous f) (hg : Continuous g) (K : ℝ) :
    IntegrableOn (fun p => ‖f p‖ * ‖g p‖) (Icc (-K) K ×ˢ univ) (volume.prod (frameVolume e)) ∧
    ∫ p in Icc (-K) K ×ˢ univ, ‖f p‖ * ‖g p‖ ∂(volume.prod (frameVolume e)) ≤
      √(∫ p in Icc (-K) K ×ˢ univ, ‖f p‖ ^ 2 ∂(volume.prod (frameVolume e))) *
        √(∫ p in Icc (-K) K ×ˢ univ, ‖g p‖ ^ 2 ∂(volume.prod (frameVolume e))) := by
  have := isFiniteMeasure_frameVolume he
  refine ⟨(hf.norm.mul hg.norm).continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_univ), ?_⟩
  have h1 := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two (f := f) (g := g)
    (by simpa using memLp_restrict_Icc he hf K) (by simpa using memLp_restrict_Icc he hg K)
  simpa [Real.sqrt_eq_rpow] using h1

omit [T2Space Y] in
/-- **The inequality of Minkowski** between two times. -/
theorem sqrt_setIntegral_sub_le (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {f g : ℝ × Y → SpinorPair} (hf : Continuous f) (hg : Continuous g) (K : ℝ) :
    √(∫ p in Icc (-K) K ×ˢ univ, ‖f p - g p‖ ^ 2 ∂(volume.prod (frameVolume e))) ≤
      √(∫ p in Icc (-K) K ×ˢ univ, ‖f p‖ ^ 2 ∂(volume.prod (frameVolume e))) +
        √(∫ p in Icc (-K) K ×ˢ univ, ‖g p‖ ^ 2 ∂(volume.prod (frameVolume e))) := by
  have := isFiniteMeasure_frameVolume he
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  have h1 {f : ℝ × Y → SpinorPair} (hf : Continuous f) :
      √(∫ p in Icc (-K) K ×ˢ univ, ‖f p‖ ^ 2 ∂(volume.prod (frameVolume e))) =
        lpNorm f 2 ((volume.prod (frameVolume e)).restrict (Icc (-K) K ×ˢ univ)) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top
      hf.aestronglyMeasurable, Real.sqrt_eq_rpow]
    norm_num
  rw [h1 hf, h1 hg]
  exact (h1 (hf.sub hg)).trans_le (lpNorm_sub_le (memLp_restrict_Icc he hf K) one_le_two)

/-- The product with a field that is zero outside an interval. -/
theorem abs_integral_inner_le_add (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {K : ℝ} {W : ℝ → Y → SpinorPair} (hW : IsTestField univ W) (h0 : ∀ t y, K ≤ |t| → W t y = 0)
    (hV₁ : Continuous fun p : ℝ × Y => V₁ p.1 p.2) (hV₂ : Continuous fun p : ℝ × Y => V₂ p.1 p.2) :
    |∫ p : ℝ × Y, ⟪W p.1 p.2, V₁ p.1 p.2⟫ ∂(volume.prod (frameVolume e))| ≤
      |∫ p : ℝ × Y, ⟪W p.1 p.2, V₁ p.1 p.2 - V₂ p.1 p.2⟫ ∂(volume.prod (frameVolume e))| +
        pathMean e W *
          √(∫ p in Icc (-K) K ×ˢ univ, ‖V₂ p.1 p.2‖ ^ 2 ∂(volume.prod (frameVolume e))) := by
  have := isFiniteMeasure_frameVolume he
  have hi {Z : ℝ → Y → SpinorPair} (hZ : Continuous fun p : ℝ × Y => Z p.1 p.2) :
      Integrable (fun p : ℝ × Y => ⟪W p.1 p.2, Z p.1 p.2⟫) (volume.prod (frameVolume e)) :=
    (hW.1.continuous.inner hZ).integrable_of_hasCompactSupport (.intro hW.2.1.isCompact
      fun p hp => by rw [image_eq_zero_of_notMem_tsupport hp, inner_zero_left])
  have h1 := hW.isCompactPath.integral_norm_mul_norm_le_of_eq_zero he h0 hV₂
  have h2 : |∫ p : ℝ × Y, ⟪W p.1 p.2, V₂ p.1 p.2⟫ ∂(volume.prod (frameVolume e))| ≤
      ∫ p : ℝ × Y, ‖W p.1 p.2‖ * ‖V₂ p.1 p.2‖ ∂(volume.prod (frameVolume e)) :=
    norm_integral_le_of_norm_le (f := fun p : ℝ × Y => ⟪W p.1 p.2, V₂ p.1 p.2⟫)
      (g := fun p : ℝ × Y => ‖W p.1 p.2‖ * ‖V₂ p.1 p.2‖)
      ((hW.1.continuous.norm.mul hV₂.norm).integrable_of_hasCompactSupport
        (.intro hW.2.1.isCompact fun p hp => by simp [image_eq_zero_of_notMem_tsupport hp]))
      (ae_of_all _ fun p => norm_inner_le_norm _ _)
  have h3 : ∫ p : ℝ × Y, ⟪W p.1 p.2, V₁ p.1 p.2 - V₂ p.1 p.2⟫ ∂(volume.prod (frameVolume e)) =
      (∫ p : ℝ × Y, ⟪W p.1 p.2, V₁ p.1 p.2⟫ ∂(volume.prod (frameVolume e))) -
        ∫ p : ℝ × Y, ⟪W p.1 p.2, V₂ p.1 p.2⟫ ∂(volume.prod (frameVolume e)) := by
    simp only [inner_sub_right]
    exact integral_sub (hi hV₁) (hi hV₂)
  rw [h3]
  linarith [abs_sub_abs_le_abs_sub (∫ p : ℝ × Y, ⟪W p.1 p.2, V₁ p.1 p.2⟫
    ∂(volume.prod (frameVolume e))) (∫ p : ℝ × Y, ⟪W p.1 p.2, V₂ p.1 p.2⟫
      ∂(volume.prod (frameVolume e)))]

include hu hu0

/-- **Two solutions with the same clock.** The difference of their variations is nearly orthogonal
to the field of the clock, even if this field is corrected by `L* U`. -/
theorem IsGaugeVariation.abs_integral_inner_sub_le {K M : ℝ} {w : ℝ → Y → Fin 3 → ℝ}
    {U W : ℝ → Y → SpinorPair} {b : ℝ → ℝ} (hb : Continuous b) (hbc : HasCompactSupport b)
    {η : Y → Fin 3 → ℝ} (hη : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ η)
    (hs : ∀ X ∈ ({A, φ, A₁, φ₁, A₂, φ₂} : Set (ℝ → Y → ℍ[ℝ])),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => X p.1 p.2)
    (h₁ : IsGaugeVariation he u A φ A₁ φ₁ θ₁ V₁) (h₂ : IsGaugeVariation he u A φ A₂ φ₂ θ₂ V₂)
    (hE : ∀ t y, pathError he u w A₁ φ₁ t y = 0 ∧ pathError he u w A₂ φ₂ t y = 0)
    (hc : curvatureMean he u b η (fun t => (fun y => imPart (A₁ t y), φ₁ t)) =
      curvatureMean he u b η (fun t => (fun y => imPart (A₂ t y), φ₂ t)))
    (hU : IsTestField univ U) (hU0 : ∀ t y, (U t y).fst.re = 0)
    (hUM : ∀ t y, ‖U t y‖ ≤ M ∧ (K ≤ |t| → U t y = 0)) (hW : IsTestField univ W)
    (hWU : ∀ t y, W t y = clockField he b η t y - pathHessian he u (-1) A φ U t y) :
    |∫ p : ℝ × Y, ⟪W p.1 p.2, V₁ p.1 p.2 - V₂ p.1 p.2⟫ ∂(volume.prod (frameVolume e))| ≤
      M * (2 * (√(∫ p in Icc (-K) K ×ˢ univ, ‖V₁ p.1 p.2‖ ^ 2 ∂(volume.prod (frameVolume e))) +
        √(∫ p in Icc (-K) K ×ˢ univ, ‖V₂ p.1 p.2‖ ^ 2 ∂(volume.prod (frameVolume e)))) *
          √(∫ p in Icc (-K) K ×ˢ univ, ‖V₁ p.1 p.2 - V₂ p.1 p.2‖ ^ 2
            ∂(volume.prod (frameVolume e)))) := by
  have := isFiniteMeasure_frameVolume he
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨y₀⟩⟩
  · simp [Measure.eq_zero_of_isEmpty (volume.prod (frameVolume e))]
  have hM : 0 ≤ M := (norm_nonneg _).trans (hUM 0 y₀).1
  have hA := hs A (by simp)
  have hφ := hs φ (by simp)
  have hV₁ := h₁.contMDiff_variation
  have hV₂ := h₂.contMDiff_variation
  have h0 := h₁.curvatureMean_sub hu hu0 hb hbc hη h₂ fun X hX => hs X (by
    rcases hX with rfl | rfl | rfl | rfl <;> simp)
  rw [hc, sub_self] at h0
  obtain ⟨D, hD⟩ : ∃ D : ℝ → Y → SpinorPair, D = fun t y => V₁ t y - V₂ t y := ⟨_, rfl⟩
  have hDs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => D p.1 p.2 :=
    hD ▸ hV₁.sub hV₂
  have hD' (p : ℝ × Y) : V₁ p.1 p.2 - V₂ p.1 p.2 = D p.1 p.2 := by rw [hD]
  simp only [hD'] at h0 ⊢
  have hi {X Z : ℝ → Y → SpinorPair} (hX : IsTestField univ X)
      (hZ : Continuous fun p : ℝ × Y => Z p.1 p.2) :
      Integrable (fun p : ℝ × Y => ⟪X p.1 p.2, Z p.1 p.2⟫) (volume.prod (frameVolume e)) :=
    (hX.1.continuous.inner hZ).integrable_of_hasCompactSupport (.intro hX.2.1.isCompact
      fun p hp => by rw [image_eq_zero_of_notMem_tsupport hp, inner_zero_left])
  -- the pairing in terms of the linearised equation
  have h1 : ∫ p : ℝ × Y, ⟪W p.1 p.2, D p.1 p.2⟫ ∂(volume.prod (frameVolume e)) =
      -∫ p : ℝ × Y, ⟪U p.1 p.2, pathHessian he u 1 A φ D p.1 p.2⟫
        ∂(volume.prod (frameVolume e)) := by
    rw [← integral_inner_pathHessian_of_isTestField hu hu0 hA hφ hU hDs, ← add_eq_zero_iff_eq_neg,
      h0, ← integral_add (hi hW hDs.continuous)
        (hi (hU.pathHessian (he := he) hu hu0 hA hφ (-1)) hDs.continuous)]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [hWU, inner_sub_left, sub_add_cancel]
  -- the linearised equation of the difference
  have h2 (t : ℝ) (y : Y) : ‖⟪U t y, pathHessian he u 1 A φ D t y⟫‖ ≤
      M * (2 * (‖V₁ t y‖ * ‖D t y‖ + ‖V₂ t y‖ * ‖D t y‖)) := by
    obtain ⟨r, h3⟩ : ∃ r : ℝ, pathHessian he u 1 A φ D t y = WithLp.toLp 2 ((r : ℍ[ℝ]), 0) -
        (pathQuadratic (direction he u y) (V₁ t y) (D t y) +
          pathQuadratic (direction he u y) (V₂ t y) (D t y)) := by
      have h4 : pathQuadratic (direction he u y) (V₁ t y) (V₂ t y) =
          pathQuadratic (direction he u y) (V₂ t y) (V₁ t y) := by
        rw [pathQuadratic, pathQuadratic, add_comm ((V₁ t y).snd * _ * _),
          add_comm ((V₁ t y).fst * _)]
      have h5 := h₁.pathHessian_add_pathQuadratic hu hu0 hA hφ (hs _ (by simp)) (hs _ (by simp))
        (hE t y).1
      have h6 := h₂.pathHessian_add_pathQuadratic hu hu0 hA hφ (hs _ (by simp)) (hs _ (by simp))
        (hE t y).2
      refine ⟨(pathHessian he u 1 A φ V₁ t y).fst.re - (pathHessian he u 1 A φ V₂ t y).fst.re, ?_⟩
      generalize (pathHessian he u 1 A φ V₁ t y).fst.re = r₁ at h5 ⊢
      generalize (pathHessian he u 1 A φ V₂ t y).fst.re = r₂ at h6 ⊢
      have h7 : (WithLp.toLp 2 (((r₁ - r₂ : ℝ) : ℍ[ℝ]), 0) : SpinorPair) =
          WithLp.toLp 2 ((r₁ : ℍ[ℝ]), 0) - WithLp.toLp 2 ((r₂ : ℍ[ℝ]), 0) := by
        rw [← WithLp.toLp_sub, Prod.mk_sub_mk, sub_zero, Quaternion.coe_sub]
      rw [hD, pathHessian_sub (hV₁.mdifferentiableAt (by simp)) (hV₂.mdifferentiableAt (by simp)),
        eq_sub_of_add_eq h5, eq_sub_of_add_eq h6, h7]
      simp only [← quadraticBilin_apply, map_sub] at h4 ⊢
      rw [h4]
      abel
    have h4 : ⟪U t y, (WithLp.toLp 2 ((r : ℍ[ℝ]), 0) : SpinorPair)⟫ = 0 := by
      rw [WithLp.prod_inner_apply, WithLp.ofLp_toLp, inner_zero_right, add_zero,
        Quaternion.inner_def]
      simp [hU0]
    have hn := dotProduct_direction_self he u (hu0 y)
    rw [h3, inner_sub_right, h4, zero_sub, norm_neg, mul_add]
    refine (norm_inner_le_norm _ _).trans (mul_le_mul (hUM t y).1 ((norm_add_le _ _).trans
      (add_le_add (norm_pathQuadratic_le_mul hn _ _) (norm_pathQuadratic_le_mul hn _ _)))
        (norm_nonneg _) hM)
  obtain ⟨L, hL⟩ : ∃ L, L = pathHessian he u 1 A φ D := ⟨_, rfl⟩
  rw [← hL] at h1 h2
  obtain ⟨i1, h3⟩ := setIntegral_norm_mul_norm_le he hV₁.continuous hDs.continuous K
  obtain ⟨i2, h4⟩ := setIntegral_norm_mul_norm_le he hV₂.continuous hDs.continuous K
  obtain ⟨f, hf⟩ : ∃ f : ℝ × Y → ℝ, f = fun p => ‖V₁ p.1 p.2‖ * ‖D p.1 p.2‖ := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ × Y → ℝ, g = fun p => ‖V₂ p.1 p.2‖ * ‖D p.1 p.2‖ := ⟨_, rfl⟩
  rw [← hf] at i1 h3
  rw [← hg] at i2 h4
  have h5 := norm_integral_le_of_norm_le (f := fun p : ℝ × Y => ⟪U p.1 p.2, L p.1 p.2⟫)
    (g := fun p => M * (2 * (f p + g p))) (((i1.add i2).const_mul 2).const_mul M)
    (ae_of_all _ fun p => by
      rw [hf, hg]
      exact h2 p.1 p.2)
  rw [integral_const_mul, integral_const_mul, integral_add i1 i2,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
      rw [(hUM p.1 p.2).2 (not_lt.1 fun h => hp ⟨abs_le.1 h.le, trivial⟩), inner_zero_left]] at h5
  rw [h1, abs_neg]
  refine h5.trans (mul_le_mul_of_nonneg_left ?_ hM)
  linarith

end SeibergWitten.VortexSurface
