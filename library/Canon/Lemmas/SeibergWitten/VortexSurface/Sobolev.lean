/-
The inequality of Sobolev on the product of the line with a three-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GlobalFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Ends
import Canon.Lemmas.FurtherProofs.PropertyP.Sobolev.Kato
import Canon.Lemmas.SeibergWitten.VortexSurface.Parity
import Canon.Lemmas.SeibergWitten.VortexSurface.PathIntegral

/-!
# The inequality of Sobolev on the product

The norm with exponent four on intervals of unit length is bounded by the derivatives on longer
intervals. The sum over the intervals is the inequality of Sobolev on the product.

## Main results

* `SeibergWitten.VortexSurface.exists_pathFour_le`: the inequality of Sobolev.
-/

open Manifold MeasureTheory FurtherProofs
open scoped ContDiff Manifold ENNReal NNReal Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The derivatives along the frame of the product. -/
theorem pathDeriv_unit {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {V : ℝ → Y → W}
    {p : ℝ × Y}
    (hV : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) (fun p : ℝ × Y => V p.1 p.2) p)
    (k : Fin 4) : pathDeriv e V p.1 p.2 (unit k) =
      frameDeriv (InstantonKnot.cylinderFrame e) k (fun p => V p.1 p.2) p := by
  refine Fin.cases ?_ (fun k => ?_) k
  · rw [InstantonKnot.frameDeriv_cylinderFrame_zero hV]
    simp [pathDeriv, unit]
  · rw [InstantonKnot.frameDeriv_cylinderFrame_succ hV]
    fin_cases k <;> simp [pathDeriv, unit]

variable [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The sum of the squares of the values and of the first derivatives. -/
private def energyAt (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (V : ℝ → Y → W) (p : ℝ × Y) : ℝ :=
  ‖V p.1 p.2‖ ^ 2 + ∑ k, ‖pathDeriv e V p.1 p.2 (unit k)‖ ^ 2

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The energy of a product with a function of the time. -/
private theorem energyAt_smul_le {V : ℝ → Y → W} {p : ℝ × Y} {g : ℝ → ℝ}
    (hV : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) (fun p : ℝ × Y => V p.1 p.2) p)
    (hg : Differentiable ℝ g) : energyAt e (fun t y => g t • V t y) p ≤
      (2 * g p.1 ^ 2 + 8 * deriv g p.1 ^ 2) * energyAt e V p := by
  have h3 (k : Fin 4) : ‖pathDeriv e (fun t y => g t • V t y) p.1 p.2 (unit k)‖ ^ 2 ≤
      2 * deriv g p.1 ^ 2 * ‖V p.1 p.2‖ ^ 2 +
        2 * g p.1 ^ 2 * ‖pathDeriv e V p.1 p.2 (unit k)‖ ^ 2 := by
    have h4 := pathDeriv_bilin (e := e) (ContinuousLinearMap.lsmul ℝ ℝ) (f := fun t _ => g t)
      ((hg p.1).mdifferentiableAt.comp p mdifferentiableAt_fst) hV (unit k)
    have h5 : |pathDeriv e (fun t _ => g t) p.1 p.2 (unit k)| ≤ |deriv g p.1| := by
      have h6 (i : Fin 3) : frameDeriv e i (fun _ : Y => g p.1) p.2 = 0 :=
        frameDeriv_fun_const e i (g p.1) p.2
      fin_cases k <;> simp [pathDeriv, unit, h6]
    have h6 : ‖pathDeriv e (fun t y => g t • V t y) p.1 p.2 (unit k)‖ ≤
        |deriv g p.1| * ‖V p.1 p.2‖ + |g p.1| * ‖pathDeriv e V p.1 p.2 (unit k)‖ := by
      refine (congrArg norm h4).trans_le ((norm_add_le _ _).trans ?_)
      simp only [ContinuousLinearMap.lsmul_apply, norm_smul, Real.norm_eq_abs]
      gcongr
    refine (pow_le_pow_left₀ (norm_nonneg _) h6 2).trans (add_sq_le.trans_eq ?_)
    simp only [mul_pow, sq_abs]
    ring
  have h5 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h3 k
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h5
  have h6 : 0 ≤ ∑ k, ‖pathDeriv e V p.1 p.2 (unit k)‖ ^ 2 := by positivity
  unfold energyAt
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  push_cast at h5
  nlinarith [mul_nonneg (sq_nonneg (deriv g p.1)) h6,
    mul_nonneg (sq_nonneg (g p.1)) (sq_nonneg ‖V p.1 p.2‖)]

/-- The inequality of Sobolev on intervals. -/
private theorem exists_windowFour_sq_le
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ) :
    ∃ C : ℝ≥0, ∀ V : ℝ → Y → W, IsTestField Set.univ V → ∀ s : ℝ,
      ‖windowFour e V s ^ 2‖ₑ ≤ C * ∫⁻ p in Set.Icc (s - 1) (s + 2) ×ˢ Set.univ,
        ENNReal.ofReal (energyAt e V p) ∂(volume.prod (frameVolume e)) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  have hμ : frameVolume (InstantonKnot.cylinderFrame e) = volume.prod (frameVolume e) :=
    (InstantonKnot.MetricFrame.ofFrame he).volume_cylinder
  obtain ⟨C, hC⟩ := (InstantonKnot.MetricFrame.ofFrame he).exists_isSobolevPiece_cylinder
  set f : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2, 3 / 2, by norm_num, by norm_num⟩ with hf
  obtain ⟨D, hD⟩ := ((f.contDiff (n := (⊤ : ℕ∞))).continuous_deriv
    (by simp)).bounded_above_of_compact_support f.hasCompactSupport.deriv
  refine ⟨NNReal.sqrt C * (2 + 8 * D ^ 2).toNNReal, fun V hV s => ?_⟩
  set w : ℝ → Y → W := fun t y => f (t - s) • V t y with hw
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ (fun p : ℝ × Y => w p.1 p.2) :=
    ((f.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff.comp contMDiff_fst).smul hV.1
  have h2 := hC.lintegral_pow_four_le (g := fun k p => ‖pathDeriv e w p.1 p.2 (unit k)‖) h1
    hV.2.1.smul_left (Set.subset_univ _) fun k p => by
      rw [abs_norm, pathDeriv_unit (h1.mdifferentiableAt (by simp))]
      exact abs_real_inner_le_norm _ _
  have h3 (p : ℝ × Y) : ‖w p.1 p.2‖ₑ ^ 2 + ∑ k, ‖‖pathDeriv e w p.1 p.2 (unit k)‖‖ₑ ^ 2 ≤
      (Set.Icc (s - 1) (s + 2) ×ˢ Set.univ).indicator (fun p =>
        ((2 + 8 * D ^ 2).toNNReal : ℝ≥0∞) * ENNReal.ofReal (energyAt e V p)) p := by
    have h4 : ‖w p.1 p.2‖ₑ ^ 2 + ∑ k, ‖‖pathDeriv e w p.1 p.2 (unit k)‖‖ₑ ^ 2 =
        ENNReal.ofReal (energyAt e w p) := by
      simp only [energyAt, ← ofReal_norm, norm_norm]
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
      simp only [ENNReal.ofReal_pow (norm_nonneg _)]
    have h5 := energyAt_smul_le (e := e) (hV.1.mdifferentiableAt (x := p) (by simp))
      (g := fun t => f (t - s)) ((f.contDiff (n := 1)).differentiable (by simp) |>.comp
        (differentiable_id.sub_const s))
    rw [deriv_comp_sub_const (f := f)] at h5
    have h6 : 0 ≤ energyAt e V p := by unfold energyAt; positivity
    rw [h4]
    by_cases hp : p ∈ Set.Icc (s - 1) (s + 2) ×ˢ Set.univ
    · rw [Set.indicator_of_mem hp, ← ENNReal.ofReal, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (h5.trans (mul_le_mul_of_nonneg_right ?_ h6))
      have h7 : f (p.1 - s) ^ 2 ≤ 1 := pow_le_one₀ f.nonneg f.le_one
      have h8 : deriv f (p.1 - s) ^ 2 ≤ D ^ 2 := sq_le_sq' (abs_le.1 (hD _)).1 (abs_le.1 (hD _)).2
      linarith
    · have h7 : f (p.1 - s) = 0 := f.zero_of_le_dist (by
        rw [Real.dist_eq]
        by_contra h8
        obtain ⟨h9, h10⟩ := abs_lt.1 (not_le.1 h8)
        exact hp ⟨⟨by simp only [hf] at h9; linarith, by simp only [hf] at h10; linarith⟩, trivial⟩)
      have h8 : deriv f (p.1 - s) = 0 :=
        IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun t => h7.trans_le f.nonneg)
      rw [Set.indicator_of_notMem hp, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero]
      exact h5.trans_eq (by rw [h7, h8]; ring)
  have h4 : ‖windowFour e V s ^ 2‖ₑ ^ 2 ≤ ∫⁻ p : ℝ × Y, ‖w p.1 p.2‖ₑ ^ 4
      ∂frameVolume (InstantonKnot.cylinderFrame e) := by
    rw [← enorm_pow, windowFour, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (integral_nonneg fun p => by positivity), hμ]
    refine (enorm_integral_le_lintegral_enorm _).trans ((setLIntegral_mono' (measurableSet_Icc.prod
      MeasurableSet.univ) fun p hp => ?_).trans (setLIntegral_le_lintegral _ _))
    have h5 : f (p.1 - s) = 1 := f.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      simp only [hf]
      exact ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩)
    simp only [hw, enorm_pow, enorm_norm, h5, one_smul, le_refl]
  have h5 : ‖windowFour e V s ^ 2‖ₑ ^ 2 ≤ ((NNReal.sqrt C : ℝ≥0) * ∫⁻ p : ℝ × Y,
      (Set.Icc (s - 1) (s + 2) ×ˢ Set.univ).indicator (fun p =>
        ((2 + 8 * D ^ 2).toNNReal : ℝ≥0∞) * ENNReal.ofReal (energyAt e V p)) p
          ∂(volume.prod (frameVolume e))) ^ 2 := by
    rw [mul_pow, ← ENNReal.coe_pow, NNReal.sq_sqrt, ← hμ]
    exact (h4.trans h2).trans (mul_le_mul' le_rfl (pow_le_pow_left' (lintegral_mono h3) 2))
  rw [lintegral_indicator (measurableSet_Icc.prod MeasurableSet.univ), lintegral_const_mul'
    _ _ ENNReal.coe_ne_top, ← mul_assoc, ← ENNReal.coe_mul] at h5
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h5

/-- **The inequality of Sobolev** on the product of the line with a three-manifold. -/
theorem exists_pathFour_le (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] :
    ∃ C : ℝ, ∀ V : ℝ → Y → W, IsTestField Set.univ V → pathFour e V ≤ C * pathMeanOne e V := by
  have := isFiniteMeasure_frameVolume he
  obtain ⟨C, hC⟩ := exists_windowFour_sq_le (W := W) he
  refine ⟨√(3 * C), fun V hV => ?_⟩
  have h0 {Z : ℝ → Y → W} (hZ : IsTestField Set.univ Z) :
      Integrable (fun p : ℝ × Y => ‖Z p.1 p.2‖ ^ 2) (volume.prod (frameVolume e)) :=
    (hZ.1.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (hZ.2.1.mono fun p hp h0 => hp (by simp [h0]))
  have h1 (k : Fin 4) := hV.pathDeriv he (unit k)
  have h2 : Integrable (energyAt e V) (volume.prod (frameVolume e)) :=
    (h0 hV).add (integrable_finsetSum _ fun k _ => h0 (h1 k))
  have h3 : ∫ p, energyAt e V p ∂(volume.prod (frameVolume e)) ≤ pathMeanOne e V ^ 2 := by
    unfold energyAt
    rw [integral_add (h0 hV) (integrable_finsetSum _ fun k _ => h0 (h1 k)),
      integral_finsetSum _ fun k _ => h0 (h1 k)]
    have h4 {Z : ℝ → Y → W} : ∫ p : ℝ × Y, ‖Z p.1 p.2‖ ^ 2 ∂(volume.prod (frameVolume e)) =
        pathMean e Z ^ 2 := (Real.sq_sqrt (integral_nonneg fun p => sq_nonneg _)).symm
    have h5 {Z : ℝ → Y → W} : 0 ≤ pathMean e Z := Real.sqrt_nonneg _
    rw [h4 (Z := V), pathMeanOne,
      Finset.sum_congr rfl fun k _ => h4 (Z := fun t y => pathDeriv e V t y (unit k))]
    have h6 := Finset.univ.sum_sq_le_sq_sum_of_nonneg
      fun k _ => h5 (Z := fun t y => pathDeriv e V t y (unit k))
    nlinarith [mul_nonneg (h5 (Z := V)) (Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) =>
      h5 (Z := fun t y => pathDeriv e V t y (unit k)))]
  have h4 : Measurable fun p => ENNReal.ofReal (energyAt e V p) :=
    ((hV.1.continuous.norm.pow 2).add
      (continuous_finsetSum _ fun k _ => (h1 k).1.continuous.norm.pow 2)).measurable.ennreal_ofReal
  have h5 : ∫⁻ s : ℝ, ∫⁻ p in Set.Icc (s - 1) (s + 2) ×ˢ Set.univ,
      ENNReal.ofReal (energyAt e V p) ∂(volume.prod (frameVolume e)) =
        3 * ∫⁻ p, ENNReal.ofReal (energyAt e V p) ∂(volume.prod (frameVolume e)) := by
    set K : ℝ → ℝ≥0∞ := (Set.Icc (-2) 1).indicator 1
    have hK : Measurable K := measurable_one.indicator measurableSet_Icc
    have h6 (s : ℝ) (p : ℝ × Y) : (Set.Icc (s - 1) (s + 2) ×ˢ Set.univ).indicator
        (fun p => ENNReal.ofReal (energyAt e V p)) p =
          ENNReal.ofReal (energyAt e V p) * K (s - p.1) := by
      have h7 : s - p.1 ∈ Set.Icc (-2 : ℝ) 1 ↔ p ∈ Set.Icc (s - 1) (s + 2) ×ˢ Set.univ :=
        ⟨fun h => ⟨⟨by linarith [h.2], by linarith [h.1]⟩, trivial⟩,
          fun h => ⟨by linarith [h.1.2], by linarith [h.1.1]⟩⟩
      simp only [K, Set.indicator_apply, h7, Pi.one_apply, mul_ite, mul_one, mul_zero]
    simp only [← lintegral_indicator (measurableSet_Icc.prod MeasurableSet.univ), h6]
    rw [lintegral_lintegral_swap ((h4.comp measurable_snd).mul
      (hK.comp (measurable_fst.sub measurable_snd.fst))).aemeasurable]
    have h7 (p : ℝ × Y) : ∫⁻ s, ENNReal.ofReal (energyAt e V p) * K (s - p.1) =
        3 * ENNReal.ofReal (energyAt e V p) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_sub_right_eq_self K,
        lintegral_indicator_one measurableSet_Icc, Real.volume_Icc, mul_comm]
      norm_num
    simp only [h7]
    exact lintegral_const_mul _ h4
  have h6 : ‖∫ s, windowFour e V s ^ 2‖ₑ ≤ ENNReal.ofReal (3 * C * pathMeanOne e V ^ 2) := by
    refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono (hC V hV)).trans ?_)
    rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, h5, ← ofReal_integral_eq_lintegral_ofReal h2
      (.of_forall fun p => by unfold energyAt; positivity)]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_ofNat, mul_comm 3 (C : ℝ≥0∞), mul_assoc]
    gcongr
  rw [Real.enorm_of_nonneg (integral_nonneg fun s => sq_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h6
  have h7 : 0 ≤ pathMeanOne e V := add_nonneg (Real.sqrt_nonneg _)
    (Finset.sum_nonneg fun k _ => Real.sqrt_nonneg _)
  exact (Real.sqrt_le_sqrt h6).trans_eq (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq h7])

end SeibergWitten.VortexSurface
