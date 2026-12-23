/-
The inequality of Sobolev with two scales, near a point of a line times a three-manifold.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartBox
import Canon.Lemmas.SeibergWitten.VortexSurface.CoordinateSobolev
import Canon.Lemmas.SeibergWitten.VortexSurface.VectorDerivative

/-!
# The inequality of Sobolev near a point

Let `Z` be a function with complex values on a small box in the product of a line with a
three-manifold, whose derivative is nearly constant and onto. The norm with exponent four of a
function with support in the box is bounded by its derivatives along the vectors where `Z` is
constant, times all its derivatives.

## Main results

* `SeibergWitten.VortexSurface.exists_lintegral_inChart_le`: integrals in a chart.
* `SeibergWitten.VortexSurface.exists_lintegral_pow_four_le_inChart`: the inequality.
-/

open FarFloer.Taubes Filter Manifold Manifold.SobolevEmbedding MeasureTheory Metric Module Set
open scoped ContDiff ENNReal Manifold NNReal Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (x₀ : Y)

include he

/-- **Integrals in a chart.** -/
theorem exists_lintegral_inChart_le {S : Set Y} (hS : IsCompact S)
    (hS' : S ⊆ (extChartAt (𝓡 3) x₀).source) :
    ∃ C : ℝ≥0, ∀ g : ℝ × Y → ℝ, Continuous g → (∀ p : ℝ × Y, p.2 ∉ S → g p = 0) →
      ∫⁻ p, ‖g p‖ₑ ∂(volume.prod (frameVolume e)) ≤ C * ∫⁻ q in univ ×ˢ (extChartAt (𝓡 3) x₀ '' S),
        ‖g (q.1, (extChartAt (𝓡 3) x₀).symm q.2)‖ₑ ∂(volume.prod (finBasis ℝ _).addHaar) ∧
      ∫⁻ q in univ ×ˢ (extChartAt (𝓡 3) x₀ '' S), ‖g (q.1, (extChartAt (𝓡 3) x₀).symm q.2)‖ₑ
        ∂(volume.prod (finBasis ℝ _).addHaar) ≤
          C * ∫⁻ p, ‖g p‖ₑ ∂(volume.prod (frameVolume e)) := by
  have := isFiniteMeasure_frameVolume he
  obtain ⟨C, hC⟩ := exists_eLpNorm_chartExtend (V := ℝ) he x₀ hS
    (by rwa [← extChartAt_source (𝓡 3)]) ENNReal.one_ne_top
  refine ⟨C, fun g hg hg0 => ?_⟩
  set φ := extChartAt (𝓡 3) x₀
  set μ := (finBasis ℝ (EuclideanSpace ℝ (Fin 3))).addHaar
  have hK : IsCompact (φ '' S) := hS.image_of_continuousOn ((continuousOn_extChartAt x₀).mono hS')
  have hKT : φ '' S ⊆ φ.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact φ.map_source (hS' hx)
  have h1 (t : ℝ) : ∫⁻ x, ‖chartExtend (𝓡 3) x₀ (fun y => g (t, y)) x‖ₑ ∂μ =
      ∫⁻ x in φ '' S, ‖g (t, φ.symm x)‖ₑ ∂μ := by
    rw [← lintegral_indicator hK.measurableSet]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ φ '' S
    · rw [indicator_of_mem hx, chartExtend_apply x₀ _ (hKT hx)]
    · rw [indicator_of_notMem hx, chartExtend_eq_zero x₀ (fun y hy => hg0 (t, y) hy) hx, enorm_zero]
  have h2 (t : ℝ) := hC (fun y => g (t, y)) (hg.comp (by fun_prop)).aestronglyMeasurable
    fun y hy => hg0 (t, y) hy
  simp only [eLpNorm_one_eq_lintegral_enorm, μ] at h2
  have h3 : (volume.prod μ).restrict (univ ×ˢ (φ '' S)) =
      (volume : Measure ℝ).prod (μ.restrict (φ '' S)) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have h4 : AEMeasurable (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => ‖g (q.1, φ.symm q.2)‖ₑ)
      ((volume.prod μ).restrict (univ ×ˢ (φ '' S))) := by
    refine ContinuousOn.aemeasurable (hg.enorm.comp_continuousOn (continuousOn_fst.prodMk
      ((continuousOn_extChartAt_symm x₀).comp continuousOn_snd fun q hq => hKT hq.2)))
      (MeasurableSet.univ.prod hK.measurableSet)
  rw [h3] at h4 ⊢
  rw [lintegral_prod _ h4, lintegral_prod _ hg.enorm.measurable.aemeasurable,
    ← lintegral_const_mul' _ _ (by finiteness), ← lintegral_const_mul' _ _ (by finiteness)]
  exact ⟨lintegral_mono fun t => (h2 t).2.2.trans_eq (by rw [h1]),
    lintegral_mono fun t => (h1 t).symm.trans_le (h2 t).2.1⟩

/-- **The inequality of Sobolev with two scales** near a point, for a complex coordinate `Z`. -/
theorem exists_lintegral_pow_four_le_inChart [T2Space Y] (W : Type*)
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {K : ℝ} (hK : 1 ≤ K) :
    ∃ ε > 0, ∃ C : ℝ≥0, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (t : ℝ) (Z : ℝ → Y → ℂ) (S D : ℍ[ℝ] →L[ℝ] ℂ)
      (w : ℝ → Y → W) (a : ℝ × Y → ℝ),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ (fun p : ℝ × Y => Z p.1 p.2) →
      (∀ h, ‖S h‖ ≤ ‖h‖) → (∀ h, ‖D h‖ ≤ K * ‖h‖) → (∀ h, ‖h‖ ≤ K * (‖S h‖ + ‖D h‖)) →
      (∀ p ∈ chartBox x₀ t r, ∀ h, ‖pathDeriv e Z p.1 p.2 h - D h‖ ≤ ε * ‖h‖) →
      IsTestField (chartBox x₀ t r) w → Continuous a → (∀ p, 0 ≤ a p) →
      (∀ p ∉ tsupport (fun p : ℝ × Y => w p.1 p.2), a p = 0) →
      (∀ p ∈ tsupport (fun p : ℝ × Y => w p.1 p.2), ∀ h, pathDeriv e Z p.1 p.2 h = 0 →
        ‖pathDeriv e w p.1 p.2 h‖ ≤ √(a p) * ‖h‖) →
      ∫⁻ p : ℝ × Y, ‖w p.1 p.2‖ₑ ^ 4 ∂(volume.prod (frameVolume e)) ≤
        C * (∫⁻ p, ENNReal.ofReal (a p) ∂(volume.prod (frameVolume e))) * ∫⁻ p : ℝ × Y,
          ENNReal.ofReal (∑ k, ‖pathDeriv e w p.1 p.2 (unit k)‖ ^ 2)
            ∂(volume.prod (frameVolume e)) := by
  obtain ⟨G, hGs, hGi, hG⟩ := exists_tangentVector_inChart he x₀
  set φ := extChartAt (𝓡 3) x₀ with hφ
  set x₁ := φ x₀ with hx₁
  have hx₁T : x₁ ∈ φ.target := mem_extChartAt_target x₀
  have hT : φ.target ∈ 𝓝 x₁ := extChartAt_target_mem_nhds x₀
  set A := (G x₁).inverse with hA
  set k := max 1 (max ‖G x₁‖ ‖A‖) with hk
  set L₀ := 2 * K * k with hL₀
  have hk1 : 1 ≤ k := le_max_left _ _
  have hL1 : 1 ≤ L₀ := by nlinarith
  have hI : ContinuousAt (fun x => (G x).inverse) x₁ :=
    ((hGi _ hx₁T).contDiffAt_map_inverse (n := 0)).continuousAt.comp
      (hGs.continuousOn.continuousAt hT)
  have hI' : ContinuousAt (fun x => ‖(G x).inverse - A‖) x₁ :=
    ContinuousAt.norm (E := ℝ × Space →L[ℝ] ℍ[ℝ]) (hI.sub continuousAt_const)
  obtain ⟨R, hR, h0⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ((eventually_mem_set.2 hT).and
    (hI'.eventually_lt_const (show ‖(G x₁).inverse - A‖ < (4 * K * L₀)⁻¹ by
      rw [hA, sub_self, ContinuousLinearMap.opNorm_zero]
      positivity)))
  have h1 (x : Space) (hx : x ∈ closedBall x₁ R) (h : ℝ × Space) :
      ‖(G x).inverse h - A h‖ ≤ (4 * K * L₀)⁻¹ * ‖h‖ :=
    (ContinuousLinearMap.le_opNorm ((G x).inverse - A) h).trans
      (mul_le_mul_of_nonneg_right (h0 hx).2.le (norm_nonneg h))
  have h2 (h : ℝ × Space) : ‖A h‖ ≤ k * ‖h‖ := (ContinuousLinearMap.le_opNorm A h).trans
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg h))
  have h3 (h : ℝ × Space) : ‖h‖ ≤ k * ‖A h‖ := by
    have h4 : G x₁ (A h) = h := (hGi _ hx₁T).self_apply_inverse h
    have h5 := ContinuousLinearMap.le_opNorm (G x₁) (A h)
    rw [h4] at h5
    exact h5.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
      (norm_nonneg _))
  set S₁ := φ.symm '' closedBall x₁ R with hS₁
  have hBT : closedBall x₁ R ⊆ φ.target := fun x hx => (h0 hx).1
  have hS₁c : IsCompact S₁ := (isCompact_closedBall x₁ R).image_of_continuousOn
    ((continuousOn_extChartAt_symm x₀).mono hBT)
  have hS₁s : S₁ ⊆ φ.source := by
    rintro _ ⟨x, hx, rfl⟩
    exact φ.map_target (hBT hx)
  have hφS : φ '' S₁ = closedBall x₁ R := by
    rw [hS₁, image_image]
    refine (image_congr fun x hx => φ.right_inv (hBT hx)).trans (image_id _)
  obtain ⟨C₁, hC₁⟩ := exists_lintegral_inChart_le he x₀ hS₁c hS₁s
  set μ := (volume : Measure ℝ).prod (finBasis ℝ (EuclideanSpace ℝ (Fin 3))).addHaar with hμ
  have : μ.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨C₀, hC₀⟩ := exists_lintegral_pow_four_le_of_coordinates μ (by simp) W
    (K := L₀.toNNReal) (by rwa [← Real.toNNReal_one, Real.toNNReal_le_toNNReal_iff (by positivity)])
  rw [hφS] at hC₁
  refine ⟨(4 * (k + 1) * L₀)⁻¹, by positivity, C₁ * C₀ * (((k + 1) ^ 2).toNNReal * C₁) ^ 2, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT hR] with r hr t Z S D w a hZ hS hD hSD hZD hw ha ha0 ha1 hwa
  obtain ⟨f, hf, hfc, hfw, hfe⟩ := hw.exists_inChart fun p hp => (hw.2.2 hp).1
  set B := ball (t, x₁) r
  have hB (q : ℝ × Space) (hq : q ∈ B) : q.2 ∈ closedBall x₁ R ∧
      (q.1, φ.symm q.2) ∈ chartBox x₀ t r := by
    have h4 : q.2 ∈ closedBall x₁ R := ((le_max_right _ _).trans_lt (mem_ball.1 hq)).le.trans hr.2
    refine ⟨h4, φ.map_target (hBT h4), ?_⟩
    show (q.1, φ (φ.symm q.2)) ∈ B
    rwa [φ.right_inv (hBT h4)]
  set z : ℝ × Space → ℂ := fun q => Z q.1 (φ.symm q.2)
  have hz (q : ℝ × Space) (hq : q ∈ B) : ContDiffAt ℝ ∞ z q :=
    contDiffAt_inChart x₀ (hBT (hB q hq).1) hZ
  have hz' (q : ℝ × Space) (hq : q ∈ B) (h : ℝ × Space) :
      fderiv ℝ z q h = pathDeriv e Z q.1 (φ.symm q.2) ((G q.2).inverse h) := by
    rw [← fderiv_inChart hG hZ (hBT (hB q hq).1), (hGi _ (hBT (hB q hq).1)).self_apply_inverse]
  set F : ℝ × Space → ℂ × ℂ := fun q => (S (A q), z q)
  set L : ℝ × Space →L[ℝ] ℂ × ℂ := (S ∘L A).prod (D ∘L A)
  have hF (q : ℝ × Space) (hq : q ∈ B) : fderiv ℝ F q = (S ∘L A).prod (fderiv ℝ z q) :=
    ((S ∘L A).hasFDerivAt.prodMk ((hz q hq).differentiableAt (by simp)).hasFDerivAt).fderiv
  have h4 (q : ℝ × Space) (hq : q ∈ B) (h : ℝ × Space) : ‖(G q.2).inverse h‖ ≤ (k + 1) * ‖h‖ := by
    have h5 := norm_le_norm_add_norm_sub' ((G q.2).inverse h) (A h)
    have h6 : (4 * K * L₀)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    nlinarith [h1 q.2 (hB q hq).1 h, h2 h, norm_nonneg h]
  have hf' (q : ℝ × Space) (hq : q ∈ B) (h : ℝ × Space) :
      fderiv ℝ f q h = pathDeriv e w q.1 (φ.symm q.2) ((G q.2).inverse h) := by
    have h5 : f =ᶠ[𝓝 q] fun q => w q.1 (φ.symm q.2) := by
      filter_upwards [isOpen_ball.mem_nhds hq] with z hz using hfe z (hBT (hB z hz).1)
    rw [h5.fderiv_eq, ← fderiv_inChart hG hw.1 (hBT (hB q hq).1),
      (hGi _ (hBT (hB q hq).1)).self_apply_inverse]
  have hft (q : ℝ × Space) (hq : q ∈ B) (h : q ∈ tsupport f) :
      (q.1, φ.symm q.2) ∈ tsupport fun p : ℝ × Y => w p.1 p.2 := by
    obtain ⟨p, hp, rfl⟩ := hfw h
    show (p.1, φ.symm (φ p.2)) ∈ _
    rwa [φ.left_inv (hw.2.2 hp).1]
  have h8 {V V' : Type _} [NormedAddCommGroup V] [NormedAddCommGroup V'] {x : V} {y : V'} {c : ℝ}
      (hc : 0 ≤ c) (h : ‖x‖ ≤ c * ‖y‖) : ‖x‖ₑ ≤ ENNReal.ofReal c * ‖y‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hc]
    exact ENNReal.ofReal_le_ofReal h
  have key := hC₀ B F L f (fun q => ENNReal.ofReal ((k + 1) * √(a (q.1, φ.symm q.2))))
    (fun q => ENNReal.ofReal ((k + 1) * √(∑ k, ‖pathDeriv e w q.1 (φ.symm q.2) (unit k)‖ ^ 2)))
    isOpen_ball (convex_ball _ _) ?_ ?_ ?_ ?_ hf hfc ?_ ?_ ?_
  · have hw0 (p : ℝ × Y) (hp : p.2 ∉ S₁) : p ∉ tsupport fun p : ℝ × Y => w p.1 p.2 := fun h =>
      hp ⟨φ p.2, ((le_max_right _ _).trans_lt (mem_ball.1 (hw.2.2 h).2)).le.trans hr.2,
        φ.left_inv (hw.2.2 h).1⟩
    have h9 (g : ℝ × Y → ℝ) (hg : Continuous g) (hg0 : ∀ p, 0 ≤ g p)
        (hg1 : ∀ p ∉ tsupport (fun p : ℝ × Y => w p.1 p.2), g p = 0) :
        ∫⁻ q in B, ENNReal.ofReal ((k + 1) * √(g (q.1, φ.symm q.2))) ^ 2 ∂μ ≤
          ENNReal.ofReal ((k + 1) ^ 2) * C₁ *
            ∫⁻ p, ENNReal.ofReal (g p) ∂(volume.prod (frameVolume e)) := by
      have h10 := (hC₁ g hg fun p hp => hg1 p (hw0 p hp)).2
      simp only [Real.enorm_of_nonneg (hg0 _)] at h10
      calc _ = ∫⁻ q in B, ENNReal.ofReal ((k + 1) ^ 2) * ENNReal.ofReal (g (q.1, φ.symm q.2)) ∂μ :=
            lintegral_congr fun q => by
              rw [← ENNReal.ofReal_pow (by positivity), mul_pow, Real.sq_sqrt (hg0 _),
                ENNReal.ofReal_mul (by positivity)]
        _ ≤ _ := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc]
            refine mul_le_mul' le_rfl ((lintegral_mono_set fun q hq => ?_).trans h10)
            exact ⟨trivial, (hB q hq).1⟩
    have h10 := (hC₁ (fun p => ‖w p.1 p.2‖ ^ 4) (hw.1.continuous.norm.pow 4) fun p hp => by
      rw [image_eq_zero_of_notMem_tsupport (hw0 p hp)]
      simp).1
    have h11 (x : W) : ‖‖x‖ ^ 4‖ₑ = ‖x‖ₑ ^ 4 := by rw [enorm_pow, enorm_norm]
    simp only [h11] at h10
    have h12 : ∫⁻ q in univ ×ˢ closedBall x₁ R, ‖w q.1 (φ.symm q.2)‖ₑ ^ 4 ∂μ ≤
        ∫⁻ q, ‖f q‖ₑ ^ 4 ∂μ := by
      refine (setLIntegral_mono' (MeasurableSet.univ.prod isClosed_closedBall.measurableSet)
        fun q hq => ?_).trans (setLIntegral_le_lintegral _ _)
      rw [hfe q (hBT hq.2)]
    have h13 (i : Fin 4) := IsTestField.pathDeriv he (Ω := tsupport fun p : ℝ × Y => w p.1 p.2)
      ⟨hw.1, hw.2.1, subset_rfl⟩ (unit i)
    have h14 := h9 (fun p => ∑ k, ‖pathDeriv e w p.1 p.2 (unit k)‖ ^ 2)
      (continuous_finsetSum _ fun i _ => (h13 i).1.continuous.norm.pow 2)
      (fun p => by positivity) fun p hp => Finset.sum_eq_zero fun i _ => by
        rw [image_eq_zero_of_notMem_tsupport
          (f := fun p : ℝ × Y => pathDeriv e w p.1 p.2 (unit i)) fun h => hp ((h13 i).2.2 h)]
        simp
    refine h10.trans ((mul_le_mul' le_rfl (h12.trans (key.trans (mul_le_mul' (mul_le_mul' le_rfl
      (h9 a ha ha0 ha1)) h14)))).trans_eq ?_)
    rw [ENNReal.ofReal]
    push_cast
    ring
  · exact (S ∘L A).contDiff.contDiffOn.prodMk fun q hq => (hz q hq).contDiffWithinAt
  · rw [Real.coe_toNNReal _ (by positivity)]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
    refine max_le ((hS (A h)).trans ?_) ((hD (A h)).trans ?_)
    · nlinarith [h2 h, norm_nonneg h, mul_nonneg (sub_nonneg.2 hK) (mul_nonneg
        (zero_le_one.trans hk1) (norm_nonneg h))]
    · nlinarith [mul_le_mul_of_nonneg_left (h2 h) (zero_le_one.trans hK), mul_nonneg
        (zero_le_one.trans hK) (mul_nonneg (zero_le_one.trans hk1) (norm_nonneg h))]
  · intro h
    rw [Real.coe_toNNReal _ (by positivity)]
    have h5 : ‖S (A h)‖ ≤ ‖L h‖ := le_max_left _ _
    have h6 : ‖D (A h)‖ ≤ ‖L h‖ := le_max_right _ _
    have h7 := mul_le_mul_of_nonneg_left ((hSD (A h)).trans (mul_le_mul_of_nonneg_left
      (add_le_add h5 h6) (zero_le_one.trans hK))) (zero_le_one.trans hk1)
    refine (h3 h).trans (h7.trans_eq ?_)
    ring
  · intro q hq
    have h5 : ((2 * L₀.toNNReal : ℝ≥0)⁻¹ : ℝ≥0) = ((2 * L₀)⁻¹ : ℝ) := by
      push_cast
      rw [Real.coe_toNNReal _ (by positivity)]
    refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_).trans_eq h5.symm
    rw [hF q hq]
    have h6 : ((S ∘L A).prod (fderiv ℝ z q) - L) h =
        (0, pathDeriv e Z q.1 (φ.symm q.2) ((G q.2).inverse h) - D (A h)) := by
      rw [← hz' q hq]
      exact Prod.ext (sub_self _) rfl
    have h7 : ‖D ((G q.2).inverse h) - D (A h)‖ ≤ K * ((4 * K * L₀)⁻¹ * ‖h‖) := by
      rw [← map_sub]
      exact (hD _).trans (mul_le_mul_of_nonneg_left (h1 _ (hB q hq).1 h) (by positivity))
    rw [h6, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (D ((G q.2).inverse h)) _).trans
      ((add_le_add ((hZD _ (hB q hq).2 _).trans (mul_le_mul_of_nonneg_left (h4 q hq h)
        (by positivity))) h7).trans_eq ?_)
    have h9 : k + 1 ≠ 0 := by positivity
    have h10 : L₀ ≠ 0 := by positivity
    field_simp
    ring
  · refine hfw.trans ?_
    rintro _ ⟨p, hp, rfl⟩
    exact (hw.2.2 hp).2
  · intro q hq h hh
    by_cases ht : q ∈ tsupport f
    · refine h8 (by positivity) ?_
      have h9 := hwa _ (hft q hq ht) ((G q.2).inverse h) (by
        rw [hF q hq] at hh
        exact (hz' q hq h).symm.trans hh)
      rw [hf' q hq]
      refine h9.trans ((mul_le_mul_of_nonneg_left (h4 q hq h) (Real.sqrt_nonneg _)).trans_eq ?_)
      ring
    · rw [fderiv_of_notMem_tsupport ℝ ht]
      simp
  · intro q hq
    refine ContinuousLinearMap.opENorm_le_bound _ fun h => h8 (by positivity) ?_
    rw [hf' q hq, pathDeriv_eq_sum]
    refine (norm_sum_inner_smul_le _ _).trans
      ((mul_le_mul_of_nonneg_left (h4 q hq h) (Real.sqrt_nonneg _)).trans_eq ?_)
    ring

end SeibergWitten.VortexSurface
