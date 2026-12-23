/-
Small variations on one piece of the product where the spinor is small on thin sets only.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.QuadraticGauge
import Canon.Lemmas.SeibergWitten.VortexSurface.ThinPiece

/-!
# The estimate on thin pieces

Let the spinor be small on thin sets only. A variation that nearly solves the Seiberg-Witten
equations is small where the spinor is large, since the equations have mass there. Elsewhere it is
bounded by the spinor, on a set of small volume.

## Main results

* `SeibergWitten.VortexSurface.measureReal_inter_Icc_le`: the volume in an interval.
* `SeibergWitten.VortexSurface.pathMean_le_of_thin`: functions that are small off a thin set.
* `SeibergWitten.VortexSurface.exists_hasLocalMeans`: the estimate on thin pieces.
-/

open Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Quaternion

set_option maxSynthPendingDepth 3

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The square of a function at the beginning of an interval of length one. -/
private theorem sq_le_two_mul_integral {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (t : ℝ) :
    b t ^ 2 ≤ 2 * ∫ r in Icc t (t + 1), (b r ^ 2 + deriv b r ^ 2) := by
  have hb0 := hb.continuous
  have hd := hb.continuous_deriv (by simp)
  have h1 (r : ℝ) : HasDerivAt (fun r => (r - (t + 1)) * b r ^ 2)
      (1 * b r ^ 2 + (r - (t + 1)) * (2 * b r * deriv b r)) r := by
    simpa using ((hasDerivAt_id r).sub_const (t + 1)).fun_mul
      ((hb.differentiable (by simp) r).hasDerivAt.fun_pow 2)
  have h2 : b t ^ 2 = ∫ r in t..t + 1, (1 * b r ^ 2 + (r - (t + 1)) * (2 * b r * deriv b r)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => h1 r)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    ring
  rw [h2, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on (by linarith)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun r hr => ?_
  nlinarith [sq_nonneg (b r + deriv b r), sq_nonneg (b r - deriv b r), hr.1, hr.2]

section

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν] {S : Set (ℝ × Y)}
  {k : ℝ}

/-- The volume in an interval is finite. -/
private theorem measure_Icc_ne_top (t : ℝ) (hS : ∀ p ∈ S, p.1 ∈ Icc t (t + 1)) :
    volume.prod ν S ≠ ⊤ := by
  refine ((measure_mono (t := Icc t (t + 1) ×ˢ univ) fun p hp => ⟨hS p hp, trivial⟩).trans_lt ?_).ne
  rw [Measure.prod_prod]
  exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)

/-- The volume in an interval of length one is bounded by the volume at each time. -/
theorem measureReal_inter_Icc_le (hS : MeasurableSet S) (hk : ∀ t, ν.real {y | (t, y) ∈ S} ≤ k)
    (t : ℝ) : (volume.prod ν).real (S ∩ Icc t (t + 1) ×ˢ univ) ≤ k := by
  have hk0 : 0 ≤ k := measureReal_nonneg.trans (hk 0)
  have h1 : MeasurableSet (S ∩ Icc t (t + 1) ×ˢ univ) := hS.inter (measurableSet_Icc.prod .univ)
  refine ENNReal.toReal_le_of_le_ofReal hk0 ?_
  rw [Measure.prod_apply h1]
  refine (lintegral_mono (g := (Icc t (t + 1)).indicator fun _ => ENNReal.ofReal k)
    fun r => ?_).trans ?_
  · by_cases hr : r ∈ Icc t (t + 1)
    · rw [indicator_of_mem hr]
      exact (measure_mono fun y hy => hy.1).trans
        ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hk0).2 (hk r))
    · have h2 : Prod.mk r ⁻¹' (S ∩ Icc t (t + 1) ×ˢ univ) = ∅ :=
        eq_empty_of_forall_notMem fun y hy => hr hy.2.1
      rw [h2, measure_empty]
      exact zero_le
  · rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc]
    simp

/-- The square of a function of the time on a set that has small volume in each interval. -/
private theorem setIntegral_sq_le_of_window {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b)
    (hb0 : HasCompactSupport b)
    (hk : ∀ t, (volume.prod ν).real (S ∩ Icc t (t + 1) ×ˢ univ) ≤ k) :
    ∫ p in S, b p.1 ^ 2 ∂(volume.prod ν) ≤ 2 * k * ∫ t, (b t ^ 2 + deriv b t ^ 2) := by
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun t => b t ^ 2 + deriv b t ^ 2 := ⟨_, rfl⟩
  have hg0 (t : ℝ) : 0 ≤ g t := by rw [hg]; positivity
  have hgc : Continuous g := hg ▸ (hb.continuous.pow 2).add ((hb.continuous_deriv (by simp)).pow 2)
  have hgi : Integrable g := hgc.integrable_of_hasCompactSupport (hg ▸
    (hb0.comp_left (zero_pow two_ne_zero)).add (hb0.deriv.comp_left (zero_pow two_ne_zero)))
  have hk0 : 0 ≤ k := measureReal_nonneg.trans (hk 0)
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ≥0∞, G = fun t => ENNReal.ofReal (g t) := ⟨_, rfl⟩
  have hGm : Measurable G := hG ▸ hgc.measurable.ennreal_ofReal
  obtain ⟨D, hD⟩ : ∃ D : Set ((ℝ × Y) × ℝ), D = {q | q.2 ∈ Icc q.1.1 (q.1.1 + 1)} := ⟨_, rfl⟩
  have hDm : MeasurableSet D := hD ▸ (measurableSet_le measurable_fst.fst measurable_snd).inter
    (measurableSet_le measurable_snd (measurable_fst.fst.add_const 1))
  have h1 (p : ℝ × Y) : ENNReal.ofReal (b p.1 ^ 2) ≤
      2 * ∫⁻ r, D.indicator (fun q => G q.2) (p, r) := by
    have h2 : ∫⁻ r, D.indicator (fun q => G q.2) (p, r) = ∫⁻ r in Icc p.1 (p.1 + 1), G r := by
      rw [← lintegral_indicator measurableSet_Icc, hD]
      rfl
    rw [h2, hG, ← ofReal_integral_eq_lintegral_ofReal hgi.integrableOn (.of_forall hg0),
      ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two, hg]
    exact ENNReal.ofReal_le_ofReal (sq_le_two_mul_integral hb p.1)
  have h2 (r : ℝ) : ∫⁻ p in S, D.indicator (fun q => G q.2) (p, r) ∂(volume.prod ν) ≤
      ENNReal.ofReal k * G r := by
    have h3 : ∫⁻ p in S, D.indicator (fun q => G q.2) (p, r) ∂(volume.prod ν) =
        ∫⁻ p in S, (Icc (r - 1) r ×ˢ univ).indicator (fun _ => G r) p ∂(volume.prod ν) := by
      classical
      refine lintegral_congr fun p => ?_
      have h4 : (p, r) ∈ D ↔ p ∈ Icc (r - 1) r ×ˢ univ := by
        rw [hD]
        exact ⟨fun h => ⟨⟨by linarith [h.2], h.1⟩, trivial⟩,
          fun h => ⟨h.1.2, by linarith [h.1.1]⟩⟩
      simp only [indicator_apply, h4]
    have h4 := hk (r - 1)
    rw [sub_add_cancel] at h4
    rw [h3, lintegral_indicator_const (measurableSet_Icc.prod .univ), mul_comm,
      Measure.restrict_apply (measurableSet_Icc.prod .univ), inter_comm]
    gcongr
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_Icc_ne_top (r - 1) fun p hp => by
      rw [sub_add_cancel]
      exact hp.2.1) hk0).2 h4
  have h3 : ∫⁻ p in S, ENNReal.ofReal (b p.1 ^ 2) ∂(volume.prod ν) ≤
      ENNReal.ofReal (2 * k * ∫ t, g t) := by
    refine (lintegral_mono h1).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_lintegral_swap
      (f := fun p r => D.indicator (fun q => G q.2) (p, r))
      ((hGm.comp measurable_snd).indicator hDm).aemeasurable, mul_assoc,
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    gcongr
    refine (lintegral_mono h2).trans_eq ?_
    rw [lintegral_const_mul _ hGm, ENNReal.ofReal_mul hk0, ofReal_integral_eq_lintegral_ofReal hgi
      (.of_forall hg0), hG]
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun p => sq_nonneg _)
    (by fun_prop), ← hg]
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by positivity) (integral_nonneg hg0)) h3

end

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

omit [T2Space Y] in
/-- The square mean of a function which is small off a set of small volume. -/
theorem pathMean_le_of_thin (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] {f : ℝ → Y → E} {g : ℝ → Y → F}
    {b : ℝ → ℝ} {S : Set (ℝ × Y)} {a c k : ℝ} (hg : IsCompactPath g) (hb : ContDiff ℝ ∞ b)
    (hb0 : HasCompactSupport b) (hS : IsClosed S) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hk : ∀ t, (volume.prod (frameVolume e)).real (S ∩ Icc t (t + 1) ×ˢ univ) ≤ k)
    (h1 : ∀ t y, (t, y) ∉ S → ‖f t y‖ ≤ a * ‖g t y‖)
    (h2 : ∀ t y, (t, y) ∈ S → ‖f t y‖ ≤ c * |b t|) :
    pathMean e f ≤ 2 * c * √(k * ∫ t, (b t ^ 2 + deriv b t ^ 2)) + a * pathMean e g := by
  have := isFiniteMeasure_frameVolume he
  have i1 : Integrable (fun p : ℝ × Y => a ^ 2 * ‖g p.1 p.2‖ ^ 2) (volume.prod (frameVolume e)) :=
    ((hg.memLp he 2).integrable_norm_pow two_ne_zero).const_mul _
  have i2 : Integrable (fun p : ℝ × Y => b p.1 ^ 2) (volume.prod (frameVolume e)) :=
    ((hb.continuous.pow 2).integrable_of_hasCompactSupport
      (hb0.comp_left (zero_pow two_ne_zero))).comp_fst (frameVolume e)
  have i3 := (i2.indicator hS.measurableSet).const_mul (c ^ 2)
  have i4 : ∫ p : ℝ × Y, ‖f p.1 p.2‖ ^ 2 ∂(volume.prod (frameVolume e)) ≤
      c ^ 2 * (2 * k * ∫ t, (b t ^ 2 + deriv b t ^ 2)) + a ^ 2 * pathMean e g ^ 2 := by
    rw [pathMean_sq, ← integral_const_mul (a ^ 2)]
    refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (i3.add i1)
      (.of_forall fun p => ?_)).trans ((integral_add i3 i1).trans_le (add_le_add ?_ le_rfl))
    · by_cases hp : p ∈ S
      · have i5 := pow_le_pow_left₀ (norm_nonneg _) (h2 p.1 p.2 hp) 2
        rw [mul_pow, sq_abs] at i5
        simp only [Pi.add_apply, indicator_of_mem hp]
        exact i5.trans (le_add_of_nonneg_right (by positivity))
      · have i5 := pow_le_pow_left₀ (norm_nonneg _) (h1 p.1 p.2 hp) 2
        rw [mul_pow] at i5
        simp only [Pi.add_apply, indicator_of_notMem hp, mul_zero, zero_add]
        exact i5
    · rw [integral_const_mul, integral_indicator hS.measurableSet]
      exact mul_le_mul_of_nonneg_left (setIntegral_sq_le_of_window hb hb0 hk) (sq_nonneg c)
  obtain ⟨B, hB⟩ : ∃ B, B = k * ∫ t, (b t ^ 2 + deriv b t ^ 2) := ⟨_, rfl⟩
  have i5 : 0 ≤ B := hB ▸ mul_nonneg (measureReal_nonneg.trans (hk 0))
    (integral_nonneg fun _ => by positivity)
  have i6 := mul_nonneg ha (pathMean_nonneg (e := e) g)
  rw [mul_assoc 2, ← hB] at i4
  rw [← hB]
  refine Real.sqrt_le_iff.2 ⟨by positivity, i4.trans ?_⟩
  rw [add_sq, mul_pow, mul_pow, Real.sq_sqrt i5, mul_pow]
  linarith [(by positivity : 0 ≤ 2 * c * √B * (a * pathMean e g)), mul_nonneg (sq_nonneg c) i5]

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

/-- **Small variations on thin pieces.** -/
theorem exists_hasLocalMeans {K : ℝ} (hK : 1 ≤ K) : ∃ C : ℝ,
    ∀ (ρ : ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (ξ : ℝ → Y → ℝ), 1 ≤ ρ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      IsThinPiece he u K ρ A φ ξ → HasLocalMeans he u C 1 ξ (fun _ _ => ρ) A φ := by
  obtain ⟨C₀, N, h0⟩ := IsMassiveWeight.exists_pathMeanOne_smul_le (he := he) hu hu0
  obtain ⟨P, hP⟩ : ∃ P, P = |C₀| * K ^ N := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by linarith
  have hP0 : 0 ≤ P := hP ▸ by positivity
  refine ⟨2 * K + 44 * P * K ^ 2, fun ρ A φ ξ hρ hA hφ hξ b V δ R s hb hb0 hV hδ hKδ hs hVδ hR1 hR2
    hR3 => ?_⟩
  obtain ⟨θ, w, Ω, A', φ', hξs, hθ, hw, hA', hφ', hξΩ, hξK, hm, hΩ, h1⟩ := hξ
  simp only [one_mul] at hR1 ⊢
  have hR : 0 ≤ R := (meanOn_nonneg _).trans hR1
  have hρ0 : 0 < ρ := by linarith
  have hs0 : 0 < s := by linarith
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨V', hV'⟩ : ∃ V', V' = turnVariation he u θ V := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : ℝ → Y → ℝ, f = fun t y => ξ t y * b t := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = fun t y => f t y • V' t y := ⟨_, rfl⟩
  have hVs := contMDiff_turnVariation (he := he) hu0 hu hθ hV
  rw [← hV'] at hVs
  have hVn (t : ℝ) (y : Y) : ‖V' t y‖ = ‖V t y‖ := by rw [hV', norm_turnVariation hu0]
  obtain ⟨h2, h3, -, h4⟩ := pathMean_cutoff_le (he := he) hu hu0 hK hA hφ hA' hφ' hξs
    (fun t y => (hξK t y 0).1) (fun t y j => (hξK t y j).2) hξΩ hθ hb hb0 hV
    (fun t y hp => ⟨(h1 t y hp).2.2.1, (h1 t y hp).2.2.2⟩) hf hV'
    (mul_le_mul_of_nonneg_left hR1 hK0) (hR2.trans (le_mul_of_one_le_left hR hK))
    (hR3.trans (le_mul_of_one_le_left hR hK))
  rw [← hM, ← mul_assoc] at h3 h4
  have hMt : IsTestField Ω M := by
    rw [hM]
    exact h2.bilin (ContinuousLinearMap.lsmul ℝ ℝ) hVs
  have hwM : IsTestField Ω fun t y => w t y • M t y :=
    hMt.bilin (ContinuousLinearMap.lsmul ℝ ℝ).flip hw
  have hLM := hMt.pathHessian (he := he) hu hu0 hA' hφ' 1
  have hQ : IsTestField Ω fun t y => f t y • pathQuadratic (direction he u y) (V' t y) (V' t y) :=
    h2.bilin (ContinuousLinearMap.lsmul ℝ ℝ)
      ((((contMDiff_quadraticBilin hn).comp contMDiff_snd).clm_apply hVs).clm_apply hVs)
  -- the variation is small where the weight is large
  have h5 : pathMean e (fun t y => w t y • pathHessian he u 1 A' φ' M t y) ≤
      K * (11 * K * R) + 2 * δ * (ρ * pathMean e fun t y => w t y • M t y) := by
    refine ((hLM.isCompactPath.add hQ.isCompactPath).norm_le_add he hwM.isCompactPath hK0
      (by positivity : 0 ≤ 2 * δ * ρ) fun t y => ?_).1.trans
        ((add_le_add (mul_le_mul_of_nonneg_left h4 hK0) (mul_assoc _ _ _).le))
    by_cases hp : (t, y) ∈ Ω
    · have k1 := norm_pathQuadratic_le_mul (dotProduct_direction_self he u (hu0 y)) (V' t y)
        (V' t y)
      have k2 : 2 * (‖V' t y‖ * ‖V' t y‖) ≤ 2 * δ * ρ * ‖V' t y‖ := by
        have k3 := mul_le_mul_of_nonneg_right ((hVn t y).trans_le (hVδ t y)) (norm_nonneg (V' t y))
        linarith
      have k3 : ‖w t y • f t y • pathQuadratic (direction he u y) (V' t y) (V' t y)‖ ≤
          2 * δ * ρ * ‖w t y • M t y‖ := by
        rw [hM, smul_smul, smul_smul, norm_smul, norm_smul, mul_left_comm]
        exact mul_le_mul_of_nonneg_left (k1.trans k2) (norm_nonneg _)
      have k4 : ‖w t y • (pathHessian he u 1 A' φ' M t y +
          f t y • pathQuadratic (direction he u y) (V' t y) (V' t y))‖ ≤
          K * ‖pathHessian he u 1 A' φ' M t y +
            f t y • pathQuadratic (direction he u y) (V' t y) (V' t y)‖ := by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hm.abs_le t y 0 hp).1 (norm_nonneg _)
      refine le_trans ?_ (add_le_add k4 k3)
      rw [smul_add]
      exact norm_le_add_norm_add _ _
    · rw [hLM.apply_eq_zero hp, smul_zero, norm_zero]
      positivity
  have h6 : ρ * pathMean e (fun t y => w t y • M t y) ≤ 44 * P * K ^ 2 * R := by
    have k1 := h0 K ρ 1 Ω A' φ' w M hK hρ (.inl rfl) hA' hφ' hw
      (fun t y hp => ⟨(h1 t y hp).1, (h1 t y hp).2.1⟩) hm hMt
    have k2 := pathMeanOne_nonneg (e := e) fun t y => w t y • M t y
    have k3 := pathMean_nonneg (e := e) fun t y => w t y • M t y
    have k4 : C₀ * K ^ N * (pathMean e (fun t y => w t y • pathHessian he u 1 A' φ' M t y) +
        pathMean e M) ≤ P * (K * (11 * K * R) +
          2 * δ * (ρ * pathMean e fun t y => w t y • M t y) + 11 * K * R) := by
      rw [hP]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
        (add_le_add h5 h3) (add_nonneg (pathMean_nonneg _) (pathMean_nonneg _)) (by positivity)
    have k5 : 4 * P * δ ≤ 1 := by
      have l1 : P * 1 ≤ P * K ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hK) hP0
      have l2 := mul_le_mul_of_nonneg_right l1 hδ
      have l3 := mul_nonneg hK0 hδ
      have l4 := mul_nonneg hP0 hδ
      linarith
    have k6 := mul_le_mul_of_nonneg_right k5 (mul_nonneg hρ0.le k3)
    have k7 : P * K * R ≤ P * K ^ 2 * R :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by nlinarith) hP0) hR
    linarith
  -- elsewhere its volume is small
  obtain ⟨T, hT⟩ : ∃ T, T = tsupport fun p : ℝ × Y => ξ p.1 p.2 := ⟨_, rfl⟩
  have hTc : IsClosed T := hT ▸ isClosed_tsupport _
  have h7 := pathMean_le_of_thin he (f := fun t y => (ξ t y * b t) • V t y) (a := ρ / s)
    (c := δ * ρ) (S := {p | p ∈ T ∧ ρ * |w p.1 p.2| ≤ s}) (k := (K * (s / ρ)) ^ 2)
    hwM.isCompactPath hb hb0
    (hTc.inter (isClosed_le (continuous_const.mul hw.continuous.abs) continuous_const))
    (by positivity) (by positivity) (fun t => ?_) (fun t y hp => ?_) (fun t y hp => ?_)
  · refine h7.trans ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    obtain ⟨X, hX⟩ : ∃ X, X = √(∫ t, (b t ^ 2 + deriv b t ^ 2)) := ⟨_, rfl⟩
    have hX0 : 0 ≤ X := hX ▸ Real.sqrt_nonneg _
    rw [← hX]
    have k1 : 2 * (δ * ρ) * (K * (s / ρ) * X) = 2 * K * (s * δ * X) := by
      field_simp
    have k2 : ρ / s * pathMean e (fun t y => w t y • M t y) ≤ 44 * P * K ^ 2 * (R / s) := by
      rw [div_mul_eq_mul_div, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right h6 hs0.le
    have k3 : 0 ≤ 44 * P * K ^ 2 * (s * δ * X) := by positivity
    have k4 : 0 ≤ K * (R / s) := by positivity
    linarith
  · have k1 := isFiniteMeasure_frameVolume he
    refine (measureReal_mono (s₂ := {p | p ∈ Ω ∧ p.1 ∈ Icc t (t + 1) ∧ ρ * |w p.1 p.2| ≤ s})
      (fun p hp => ⟨hξΩ (hT ▸ hp.1.1), hp.2.1, hp.1.2⟩)
      (measure_Icc_ne_top t fun p hp => hp.2.1)).trans ((hΩ t s hs).trans ?_)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  · by_cases hp0 : (t, y) ∈ T
    · have k1 : s ≤ ρ * |w t y| := le_of_not_ge fun k => hp ⟨hp0, k⟩
      rw [hM, norm_smul, norm_smul, norm_smul, hVn, hf, Real.norm_eq_abs (w t y), ← mul_assoc,
        div_mul_eq_mul_div]
      exact le_mul_of_one_le_left (by positivity) ((one_le_div hs0).2 k1)
    · rw [hT] at hp0
      rw [image_eq_zero_of_notMem_tsupport hp0, zero_mul, zero_smul, norm_zero]
      positivity
  · rw [norm_smul, norm_mul, mul_comm, Real.norm_eq_abs (b t)]
    exact mul_le_mul (hVδ t y) (mul_le_of_le_one_left (abs_nonneg _) (hξK t y 0).1) (by positivity)
      (by positivity)

end SeibergWitten.VortexSurface
