/-
Constant paths of fields on the product of the line with a three-manifold.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Adjoint
import Canon.Lemmas.SeibergWitten.VortexSurface.Estimates
import Canon.Lemmas.SeibergWitten.VortexSurface.HessianRules
import Canon.Lemmas.SeibergWitten.VortexSurface.Norms
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowBounds

/-!
# Uniform estimates for constant paths

The uniform estimates for the linearised Seiberg-Witten equations on the product of the line with a
three-manifold are for fields with compact support. If the connection and the spinor do not depend
on the time, then they give estimates on the three-manifold: take the products of its fields with
functions of the time that change slowly.

## Main results

* `SeibergWitten.VortexSurface.exists_slow_cutoff`: functions that change slowly.
* `SeibergWitten.VortexSurface.IsUniformlyOnto.hasSlowBounds`: the estimates on the three-manifold.
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField
open FarTopology.InstantonClosed
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

/-- Cut-off functions on the line with small derivatives. -/
theorem exists_slow_cutoff {ε : ℝ} (hε : 0 < ε) : ∃ (a : ℝ → ℝ) (l S T : ℝ), ContDiff ℝ ∞ a ∧
    HasCompactSupport a ∧ 0 < l ∧ S ≤ T ∧ l ^ 2 ≤ 4 * (T - S) ∧ ∫ t, a t ^ 2 = l ^ 2 ∧
      ∫ t, deriv a t ^ 2 ≤ (ε * l) ^ 2 ∧ ∀ t ∈ Icc S (T + 1), a t = 1 := by
  obtain ⟨b, hb, hbc, hb0, hb1, hb2, hb3⟩ : ∃ b : ℝ → ℝ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧
      (∀ t, 0 ≤ b t) ∧ (∀ t, b t ≤ 1) ∧ (∀ t, |t| ≤ 1 → b t = 1) ∧ ∀ t, 2 ≤ |t| → b t = 0 := by
    let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
    exact ⟨b, b.contDiff, b.hasCompactSupport, fun t => b.nonneg, fun t => b.le_one,
      fun t ht => b.one_of_mem_closedBall (by simpa using ht),
      fun t ht => b.zero_of_le_dist (by simpa using ht)⟩
  have hI : Integrable fun t => b t ^ 2 := (hb.continuous.pow 2).integrable_of_hasCompactSupport
    (hbc.mono fun t ht h => ht (by simp [h]))
  have h1 : 2 ≤ ∫ t, b t ^ 2 := by
    have h := setIntegral_mono_on (s := Icc (-1 : ℝ) 1) (f := fun _ => (1 : ℝ))
      (integrable_const _) hI.integrableOn measurableSet_Icc fun t ht => by
        rw [hb2 t (abs_le.2 ht), one_pow]
    refine le_trans ?_ (h.trans (setIntegral_le_integral hI (.of_forall fun t => sq_nonneg _)))
    norm_num
  have h2 : ∫ t, b t ^ 2 ≤ 4 := by
    have h := integral_mono (f := fun t => b t ^ 2) (g := (Icc (-2 : ℝ) 2).indicator fun _ => 1) hI
      ((integrable_indicator_iff measurableSet_Icc).2 (integrable_const _)) fun t => by
        by_cases ht : t ∈ Icc (-2 : ℝ) 2
        · simpa [ht, abs_of_nonneg (hb0 t)] using hb1 t
        · have h3 := hb3 t (le_of_not_gt fun h => ht (abs_le.1 h.le))
          simp [ht, h3]
    refine h.trans_eq ?_
    rw [integral_indicator_const _ measurableSet_Icc]
    norm_num
  obtain ⟨N, hN⟩ : ∃ N, N = ∫ t, b t ^ 2 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = ∫ t, deriv b t ^ 2 := ⟨_, rfl⟩
  rw [← hN] at h1 h2
  have hK0 : 0 ≤ K := hK ▸ integral_nonneg fun t => sq_nonneg _
  obtain ⟨δ, hδ, hδ1, hδK⟩ : ∃ δ > 0, δ ≤ 1 ∧ δ ^ 2 * K ≤ ε ^ 2 := by
    refine ⟨min 1 (ε / (1 + K)), by positivity, min_le_left _ _, ?_⟩
    calc min 1 (ε / (1 + K)) ^ 2 * K ≤ (ε / (1 + K)) ^ 2 * (1 + K) ^ 2 := by
          gcongr
          · exact min_le_right _ _
          · nlinarith
      _ = ε ^ 2 := by field_simp
  have hδ2 : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).2 hδ1
  have hl : √(δ⁻¹ * N) ^ 2 = δ⁻¹ * N := Real.sq_sqrt (by positivity)
  refine ⟨fun t => b (δ * t), √(δ⁻¹ * N), -δ⁻¹, δ⁻¹ - 1, hb.comp (contDiff_const.mul contDiff_id),
    hbc.comp_homeomorph (Homeomorph.mulLeft₀ δ hδ.ne'), Real.sqrt_pos.2 (by positivity),
    by linarith, ?_, ?_, ?_, fun t ht => hb2 _ ?_⟩
  · rw [hl]
    nlinarith
  · have h := Measure.integral_comp_mul_left (fun t => b t ^ 2) δ
    rw [h, hl, abs_of_pos (by positivity), smul_eq_mul, hN]
  · have h := Measure.integral_comp_mul_left (fun t => (δ * deriv b t) ^ 2) δ
    simp only [deriv_comp_mul_left, smul_eq_mul]
    rw [h, abs_of_pos (by positivity), smul_eq_mul, mul_pow ε, hl]
    simp only [mul_pow, integral_const_mul, ← hK]
    have h3 : ε ^ 2 * 1 ≤ ε ^ 2 * N := by gcongr; linarith
    refine (mul_le_mul_of_nonneg_left (hδK.trans (by linarith)) (by positivity)).trans_eq
      (mul_left_comm δ⁻¹ (ε ^ 2) N)
  · rw [abs_mul, abs_of_pos hδ]
    have h : |t| ≤ δ⁻¹ := abs_le.2 ⟨ht.1, ht.2.trans (by linarith)⟩
    exact (mul_le_mul_of_nonneg_left h hδ.le).trans_eq (mul_inv_cancel₀ hδ.ne')

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
  {W : Type*} [NormedAddCommGroup W]
  [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]

section Norm

include he

/-- The norm in mean square of a constant path on an interval of unit length. -/
theorem windowMean_const {V : Y → W} (hV : Continuous V) (s : ℝ) :
    windowMean e (fun _ => V) s = meanNorm e V := by
  have := isFiniteMeasure_frameVolume he
  have h := setIntegral_prod_mul (μ := volume) (ν := frameVolume e) (fun _ : ℝ => (1 : ℝ))
    (fun y => ‖V y‖ ^ 2) (Set.Icc s (s + 1)) Set.univ
  simp only [one_mul, setIntegral_const, Measure.restrict_univ] at h
  rw [windowMean, h, ← meanNorm_sq he hV]
  simp only [Measure.real, Real.volume_Icc, add_sub_cancel_left, ENNReal.ofReal_one,
    ENNReal.toReal_one, smul_eq_mul, mul_one, one_mul]
  exact Real.sqrt_sq ENNReal.toReal_nonneg

/-- The norm with exponent four of a constant path on an interval of unit length. -/
theorem windowFour_const {V : Y → W} (hV : Continuous V) (s : ℝ) :
    windowFour e (fun _ => V) s = l4Norm e V := by
  have := isFiniteMeasure_frameVolume he
  have h := setIntegral_prod_mul (μ := volume) (ν := frameVolume e) (fun _ : ℝ => (1 : ℝ))
    (fun y => ‖V y‖ ^ 4) (Set.Icc s (s + 1)) Set.univ
  simp only [one_mul, setIntegral_const, Measure.restrict_univ] at h
  rw [windowFour, h, ← l4Norm_pow he hV]
  simp only [Measure.real, Real.volume_Icc, add_sub_cancel_left, ENNReal.ofReal_one,
    ENNReal.toReal_one, smul_eq_mul, mul_one, one_mul]
  rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq (l4Norm_nonneg V)]

variable [NormedSpace ℝ W]

/-- The norm in mean square of the product of a function of the time and one on the manifold. -/
theorem pathMean_smul {V : Y → W} (hV : Continuous V) {a : ℝ → ℝ} {l : ℝ} (hl : 0 ≤ l)
    (h : ∫ t, a t ^ 2 = l ^ 2) : pathMean e (fun t y => a t • V y) = l * meanNorm e V := by
  have := isFiniteMeasure_frameVolume he
  have h1 := integral_prod_mul (μ := volume) (ν := frameVolume e) (fun t : ℝ => a t ^ 2)
    (fun y => ‖V y‖ ^ 2)
  rw [h, ← meanNorm_sq he hV, ← mul_pow] at h1
  have h2 : 0 ≤ l * meanNorm e V := mul_nonneg hl ENNReal.toReal_nonneg
  rw [pathMean, ← Real.sqrt_sq h2, ← h1]
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

variable [T2Space Y]

/-- The norm with exponent four of the product of a cut-off function and a function on the
manifold. -/
theorem le_pathFour_smul {V : Y → W} (hV : Continuous V) {a : ℝ → ℝ} (ha : Continuous a)
    (hac : HasCompactSupport a) {S T : ℝ} (hST : S ≤ T) (h1 : ∀ t ∈ Icc S (T + 1), a t = 1) :
    √(T - S) * l4Norm e V ≤ pathFour e fun t y => a t • V y := by
  have h2 : IsCompactPath fun t y => a t • V y :=
    ⟨(ha.comp continuous_fst).smul (hV.comp continuous_snd), HasCompactSupport.intro
      (hac.isCompact.prod isCompact_univ) fun p hp => by
        show a p.1 • V p.2 = 0
        rw [image_eq_zero_of_notMem_tsupport fun h => hp ⟨h, mem_univ _⟩, zero_smul]⟩
  obtain ⟨h3, h4⟩ := h2.continuous_windowFour he
  have h5 (s : ℝ) (hs : s ∈ Icc S T) : windowFour e (fun t y => a t • V y) s = l4Norm e V := by
    rw [← windowFour_const he hV s, windowFour, windowFour]
    congr 2
    refine setIntegral_congr_fun (measurableSet_Icc.prod MeasurableSet.univ) fun p hp => ?_
    show ‖a p.1 • V p.2‖ ^ 4 = _
    rw [h1 p.1 ⟨hs.1.trans hp.1.1, hp.1.2.trans (by linarith [hs.2])⟩, one_smul]
  have h6 : Integrable fun s => windowFour e (fun t y => a t • V y) s ^ 2 :=
    (h3.pow 2).integrable_of_hasCompactSupport (h4.mono fun s hs h => hs (by simp [h]))
  have h7 := setIntegral_le_integral (s := Icc S T) h6 (.of_forall fun s => sq_nonneg _)
  rw [setIntegral_congr_fun (g := fun _ => l4Norm e V ^ 2) measurableSet_Icc fun s hs => by
    simp only [h5 s hs]] at h7
  rw [pathFour]
  refine Real.le_sqrt_of_sq_le (le_trans (le_of_eq ?_) h7)
  rw [mul_pow, Real.sq_sqrt (by linarith)]
  simp [Measure.real, hST]

end Norm

omit [MeasurableSpace Y] [BorelSpace Y] [IsManifold (𝓡 3) ∞ Y] in
/-- Products of functions of the time and functions on the manifold. -/
theorem isTestField_smul [T2Space Y] [NormedSpace ℝ W] {V : Y → W}
    (hV : ContMDiff (𝓡 3) 𝓘(ℝ, W) ∞ V) {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (hac : HasCompactSupport a) : IsTestField univ fun t y => a t • V y :=
  ⟨(ha.contMDiff.comp contMDiff_fst).smul (hV.comp contMDiff_snd), HasCompactSupport.intro
    (hac.isCompact.prod isCompact_univ) fun p hp => by
      show a p.1 • V p.2 = 0
      rw [image_eq_zero_of_notMem_tsupport fun h => hp ⟨h, mem_univ _⟩, zero_smul],
    subset_univ _⟩

variable {he} [T2Space Y] {u : (y : Y) → TangentSpace (𝓡 3) y} {v m : Y → Fin 3 → ℝ}
  {χ : Y → ℝ} {A φ : Y → ℍ[ℝ]} {V : Y → SpinorPair} {τ ρ s : ℝ}

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] in
/-- The linearised equations on constant paths do not depend on the time. -/
theorem pathHessian_const (t : ℝ) :
    pathHessian he u s (fun _ => A) (fun _ => φ) (fun _ => V) t =
      pathHessian he u s (fun _ => A) (fun _ => φ) (fun _ => V) 0 :=
  funext fun y => by simp only [pathHessian_eq, deriv_const]

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hA : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A) (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ)

include hu hu0 hA hφ

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] in
/-- The linearised equations on constant paths are smooth. -/
theorem contMDiff_pathHessian_const (hV : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ V) :
    ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞
      (pathHessian he u s (fun _ => A) (fun _ => φ) (fun _ => V) 0) :=
  IsSmoothFunctionFamily.contMDiff (contMDiff_pathHessian (he := he) hu hu0 (hA.comp contMDiff_snd)
    (hφ.comp contMDiff_snd) (hV.comp contMDiff_snd) s) 0

/-- The linearised equations on the product of a function of the time and a field. -/
theorem pathMean_pathHessian_const_smul_le (hs : s = 1 ∨ s = -1)
    (hV : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ V) {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (hac : HasCompactSupport a) {l ε : ℝ} (hl : 0 ≤ l) (hε : 0 ≤ ε) (h1 : ∫ t, a t ^ 2 = l ^ 2)
    (h2 : ∫ t, deriv a t ^ 2 ≤ (ε * l) ^ 2) :
    pathMean e (pathHessian he u s (fun _ => A) (fun _ => φ) fun t y => a t • V y) ≤
      l * (meanNorm e (pathHessian he u s (fun _ => A) (fun _ => φ) (fun _ => V) 0) +
        ε * meanNorm e V) := by
  have h3 := contMDiff_pathHessian_const (he := he) (s := s) hu hu0 hA hφ hV
  set H := pathHessian he u s (fun _ => A) (fun _ => φ) (fun _ => V) 0
  have h4 (t : ℝ) (y : Y) :
      ‖pathHessian he u s (fun _ => A) (fun _ => φ) (fun t y => a t • V y) t y‖ ≤
        1 * ‖a t • H y‖ + 1 * ‖deriv a t • V y‖ := by
    have h5 := pathHessian_smul (he := he) (u := u) (s := s) (A := fun _ => A) (φ := fun _ => φ)
      (V := fun _ => V) (f := fun t _ => a t) (t := t) (y := y)
      ((ha.contMDiff.comp contMDiff_fst).mdifferentiableAt (by simp))
      ((hV.comp contMDiff_snd).mdifferentiableAt (by simp))
    have h6 (i : Fin 3) : frameDeriv e i (fun _ : Y => a t) y = 0 := frameDeriv_fun_const e i _ y
    have h7 : pathGradient e (fun t _ => a t) t y = ((deriv a t : ℝ) : ℍ[ℝ]) := by
      simp only [pathGradient_eq, h6]
      ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    rw [h5, h7, pathHessian_const, one_mul, one_mul]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_pathSymbol hs, norm_smul (deriv a t), Quaternion.norm_coe]
  have hd := (contDiff_infty_iff_deriv.1 ha).2
  refine ((isTestField_smul h3 ha hac).pathMean_le_add he (isTestField_smul hV hd hac.deriv)
    zero_le_one zero_le_one h4).trans ?_
  have h5 : 0 ≤ ∫ t, deriv a t ^ 2 := integral_nonneg fun t => sq_nonneg _
  rw [one_mul, one_mul, pathMean_smul he h3.continuous hl h1,
    pathMean_smul he hV.continuous (Real.sqrt_nonneg _) (Real.sq_sqrt h5).symm, mul_add]
  refine add_le_add le_rfl ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
  rw [mul_comm l]
  exact Real.sqrt_le_iff.2 ⟨by positivity, h2⟩

/-- The uniform estimates for constant paths. -/
theorem IsUniformlyOnto.of_const (h : IsUniformlyOnto he u (fun _ => v) (fun _ => m) τ ρ
      (fun _ => χ) (fun _ => A) (fun _ => φ)) (hv : Continuous v) (hρ : 0 ≤ ρ) :
    (∀ F U : Y → SpinorPair, ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ F →
      ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ U → |∫ y, ⟪F y, U y⟫ ∂frameVolume e| ≤
        ρ ^ τ * slowNorm v m (direction he u) χ e (ρ ^ (-1 / 4 : ℝ)) F *
          meanNorm e (pathHessian he u (-1) (fun _ => A) (fun _ => φ) (fun _ => U) 0)) ∧
    ∀ V : Y → SpinorPair, ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ V →
      let H := meanNorm e (pathHessian he u 1 (fun _ => A) (fun _ => φ) (fun _ => V) 0)
      l4Norm e V ^ 2 ≤ 4 * ρ ^ τ * (ρ * meanNorm e V * (meanNorm e V + H) + H ^ 2) ∧
        l4Norm e (fastPart v m (direction he u) χ V) ≤ 2 * ρ ^ τ * (meanNorm e V + H) := by
  have hlim {f : ℝ → ℝ} (hf : Continuous f) {x : ℝ} (h : ∀ ε > 0, x ≤ f ε) : x ≤ f 0 :=
    ge_of_tendsto (hf.continuousWithinAt (s := Ioi 0) (x := 0)) (eventually_mem_nhdsWithin.mono h)
  have hn := (contMDiff_direction he u hu hu0).continuous
  have hm : Continuous m := h.continuous_plane.comp (Continuous.prodMk_right 0)
  have hχ : Continuous χ := h.continuous_cutoff.comp (Continuous.prodMk_right 0)
  have hp : 0 ≤ ρ ^ τ := Real.rpow_nonneg hρ τ
  have h0 (f : Y → SpinorPair) : 0 ≤ meanNorm e f := ENNReal.toReal_nonneg
  refine ⟨fun F U hF hU => ?_, fun V hV => ?_⟩
  · set H := meanNorm e (pathHessian he u (-1) (fun _ => A) (fun _ => φ) (fun _ => U) 0)
    set S : Y → SpinorPair := fun y => χ y • slowValue (v y) (m y) (direction he u y) (F y)
    have hS : Continuous S := hχ.smul (continuous_slowValue hv hm hn hF.continuous)
    refine (hlim (f := fun ε => ρ ^ τ * (meanNorm e S + ρ ^ (-1 / 4 : ℝ) * meanNorm e F) *
      (H + ε * meanNorm e U)) (by fun_prop) fun ε hε => ?_).trans_eq (by simp [slowNorm, S])
    obtain ⟨a, l, S', T, ha, hac, hl, -, -, h1, h2, -⟩ := exists_slow_cutoff hε
    have h3 := h.abs_inner_le (fun t y => a t • F y) (fun t y => a t • U y)
      (isTestField_smul hF ha hac) (isTestField_smul hU ha hac)
    have h4 : (fun t y => χ y • slowValue (v y) (m y) (direction he u y) (a t • F y)) =
        fun t y => a t • S y := by
      funext t y
      rw [(isLinearMap_slowValue _ _ _).map_smul, smul_comm]
    have h5 : ∫ p : ℝ × Y, ⟪a p.1 • F p.2, a p.1 • U p.2⟫ ∂(volume.prod (frameVolume e)) =
        l ^ 2 * ∫ y, ⟪F y, U y⟫ ∂frameVolume e := by
      have := isFiniteMeasure_frameVolume he
      rw [← h1, ← integral_prod_mul]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      simp only [real_inner_smul_left, real_inner_smul_right]
      ring
    have h6 := pathMean_pathHessian_const_smul_le (he := he) hu hu0 hA hφ (.inr rfl) hU ha hac hl.le
      hε.le h1 h2
    rw [h5, h4, pathMean_smul he hS hl.le h1, pathMean_smul he hF.continuous hl.le h1, abs_mul,
      abs_of_pos (by positivity)] at h3
    refine le_of_mul_le_mul_left (h3.trans ?_) (by positivity : 0 < l ^ 2)
    refine (mul_le_mul_of_nonneg_left h6 (mul_nonneg hp (add_nonneg (mul_nonneg hl.le (h0 S))
      (mul_nonneg (Real.rpow_nonneg hρ _) (mul_nonneg hl.le (h0 F)))))).trans_eq ?_
    ring
  · intro H
    set X := fastPart v m (direction he u) χ V with hX
    have hXc : Continuous X :=
      hV.continuous.sub (hχ.smul (continuous_slowPart hv hm hn hV.continuous))
    have key (ε : ℝ) (hε : 0 < ε) :
        l4Norm e V ^ 2 ≤ 4 * ρ ^ τ * (ρ * meanNorm e V * (meanNorm e V + (H + ε * meanNorm e V)) +
          (H + ε * meanNorm e V) ^ 2) ∧
        l4Norm e X ≤ 2 * ρ ^ τ * (meanNorm e V + (H + ε * meanNorm e V)) := by
      obtain ⟨a, l, S, T, ha, hac, hl, hST, hlT, h1, h2, h3⟩ := exists_slow_cutoff hε
      have h4 := pathMean_pathHessian_const_smul_le (he := he) hu hu0 hA hφ (.inl rfl) hV ha hac
        hl.le hε.le h1 h2
      have h5 := pathMean_smul he hV.continuous hl.le h1
      have h6 : (fastVariation he u (fun _ => v) (fun _ => m) (fun _ => χ) fun t y => a t • V y) =
          fun t y => a t • X y := by
        funext t y
        rw [hX, fastVariation, fastPart, (isLinearMap_slowPart _ _ _).map_smul, smul_sub,
          smul_comm (a t)]
      have h7 := h.pathFour_sq_le _ (isTestField_smul hV ha hac)
      have h8 := h.pathFour_fastVariation_le _ (isTestField_smul hV ha hac)
      have h9 := le_pathFour_smul he hV.continuous ha.continuous hac hST h3
      have h10 := le_pathFour_smul he hXc ha.continuous hac hST h3
      have h11 : l / 2 ≤ √(T - S) := Real.le_sqrt_of_sq_le (by linarith [div_pow l 2 2])
      rw [h6] at h8
      rw [h5] at h7 h8
      have h12 : 0 ≤ H + ε * meanNorm e V := add_nonneg (h0 _) (mul_nonneg hε.le (h0 V))
      have h13 := pathMean_nonneg (e := e)
        (pathHessian he u 1 (fun _ => A) (fun _ => φ) fun t y => a t • V y)
      have h14 := h0 V
      have h15 := l4Norm_nonneg (e := e) V
      have h16 := l4Norm_nonneg (e := e) X
      constructor
      · refine le_of_mul_le_mul_left ?_ (by positivity : 0 < l ^ 2)
        calc l ^ 2 * l4Norm e V ^ 2 = 4 * (l / 2 * l4Norm e V) ^ 2 := by ring
          _ ≤ 4 * (√(T - S) * l4Norm e V) ^ 2 := by gcongr
          _ ≤ 4 * _ := mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity) h9 2).trans h7)
            zero_le_four
          _ ≤ 4 * (ρ ^ τ * (ρ * (l * meanNorm e V) * (l * meanNorm e V +
                l * (H + ε * meanNorm e V)) + (l * (H + ε * meanNorm e V)) ^ 2)) := by gcongr
          _ = _ := by ring
      · refine le_of_mul_le_mul_left ?_ hl
        calc l * l4Norm e X = 2 * (l / 2 * l4Norm e X) := by ring
          _ ≤ 2 * (√(T - S) * l4Norm e X) := by gcongr
          _ ≤ 2 * _ := mul_le_mul_of_nonneg_left (h10.trans h8) zero_le_two
          _ ≤ 2 * (ρ ^ τ * (l * meanNorm e V + l * (H + ε * meanNorm e V))) := by gcongr
          _ = _ := by ring
    constructor
    · refine (hlim (f := fun ε => 4 * ρ ^ τ * (ρ * meanNorm e V * (meanNorm e V +
        (H + ε * meanNorm e V)) + (H + ε * meanNorm e V) ^ 2)) (by fun_prop) fun ε hε =>
          (key ε hε).1).trans_eq (by simp)
    · exact (hlim (f := fun ε => 2 * ρ ^ τ * (meanNorm e V + (H + ε * meanNorm e V)))
        (by fun_prop) fun ε hε => (key ε hε).2).trans_eq (by simp)

/-- **The uniform estimates on the three-manifold**, from those for constant paths. -/
theorem IsUniformlyOnto.hasSlowBounds (h : IsUniformlyOnto he u (fun _ => v) (fun _ => m) τ ρ
      (fun _ => χ) (fun _ => A) (fun _ => φ)) (hv : Continuous v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
    (hρ : 0 ≤ ρ) : HasSlowBounds v m (direction he u) χ e (4 * ρ ^ τ) (ρ ^ (1 / 8 : ℝ))
      (fun V => pathHessian he u 1 (fun _ => A) (fun _ => φ) (fun _ => V) 0)
      fun V => pathHessian he u (-1) (fun _ => A) (fun _ => φ) (fun _ => V) 0 := by
  have hρ8 : (ρ ^ (1 / 8 : ℝ)) ^ 8 = ρ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ]
    norm_num
  have hρ4 : ((ρ ^ (1 / 8 : ℝ)) ^ 2)⁻¹ = ρ ^ (-1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ, ← Real.rpow_neg hρ]
    norm_num
  obtain ⟨h1, h2⟩ := h.of_const hu hu0 hA hφ hv hρ
  have hp : 0 ≤ ρ ^ τ := Real.rpow_nonneg hρ τ
  have h0 (f : Y → SpinorPair) : 0 ≤ meanNorm e f := ENNReal.toReal_nonneg
  refine ⟨⟨hv, h.continuous_plane.comp (Continuous.prodMk_right 0),
    (contMDiff_direction he u hu hu0).continuous, h.continuous_cutoff.comp
      (Continuous.prodMk_right 0), hv1, h.dotProduct_plane_le 0,
      fun y => dotProduct_direction_self he u (hu0 y), h.cutoff_mem 0⟩,
    fun F U hF hU => ?_, fun V hV => ?_, fun V hV => ?_⟩
  · rw [hρ4]
    refine (h1 F U hF hU).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith) (slowNorm_nonneg (Real.rpow_nonneg hρ _) F)) (h0 _))
  · rw [hρ8]
    exact (h2 V hV).1
  · exact (h2 V hV).2.trans (mul_le_mul_of_nonneg_right (by linarith) (add_nonneg (h0 _) (h0 _)))

end SeibergWitten.VortexSurface
