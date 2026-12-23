/-
The Sobolev inequality in dimension four on the cylinder over a closed three-manifold.
-/
import Canon.Lemmas.MonopoleFloer.CylinderSobolev
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.Scales

/-!
# Fourth powers on the cylinder

On the cylinder `[0, 1] × Y` over a closed three-manifold the integral of the fourth power of a
function is at most a multiple of the square of its Sobolev norm of order one.  No boundary
condition is needed: the integrals of the cubes over the slices are bounded by the derivative in the
time, and on the slices the embedding of dimension three holds.

## Main result

* `MonopoleFloer.exists_lintegral_pow_four_cylinder_le`: the inequality.
-/

open scoped Manifold ContDiff ENNReal NNReal
open MeasureTheory Set Manifold Manifold.SobolevEmbedding FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace Space Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ)

/-- The cube of the norm at a time is bounded by integrals over the time. -/
theorem enorm_pow_three_le_lintegral {γ : ℝ → V} (hγ : ContDiff ℝ ∞ γ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : ‖γ s‖ₑ ^ 3 ≤
      ∫⁻ t in Icc (0 : ℝ) 1, ‖γ t‖ₑ ^ 2 * (‖γ t‖ₑ + 3 * ‖deriv γ t‖ₑ) := by
  have hc : Continuous (deriv γ) := hγ.continuous_deriv (by simp)
  have h := norm_pow_three_le_integral (fun t => (hγ.differentiable (by simp) t).hasDerivAt) hc hs
  have h1 := ENNReal.ofReal_le_ofReal h
  rw [ofReal_integral_eq_lintegral_ofReal] at h1
  · refine le_trans (le_of_eq ?_) (h1.trans_eq (lintegral_congr fun t => ?_))
    · rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    · rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
        ENNReal.ofReal_add (norm_nonneg _) (by positivity), ENNReal.ofReal_mul (by norm_num)]
      simp only [ofReal_norm, ENNReal.ofReal_ofNat]
  · exact (by fun_prop : Continuous fun t => ‖γ t‖ ^ 2 *
      (‖γ t‖ + 3 * ‖deriv γ t‖)).integrableOn_Icc
  · exact ae_of_all _ fun t => by positivity

variable [T2Space Y] [FiniteDimensional ℝ V]
include he

/-- **The Sobolev embedding** of the closed three-manifold in `L⁶`, for squares. -/
theorem exists_lintegral_pow_six_le : ∃ C : ℝ≥0, ∀ u : Y → V, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ u →
    ∫⁻ y, ‖u y‖ₑ ^ 6 ∂frameVolume e ≤ C * sobolevSq e u ^ 3 := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  obtain ⟨C, hC⟩ := exists_eLpNorm_le_sobolev (V := V) (by simp) he (p := 6) le_rfl
  refine ⟨C ^ 6 * 8 ^ 3, fun u hu => ?_⟩
  have hm {f : Y → V} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f) : MemLp f 2 (frameVolume e) :=
    hf.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hd (i : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ (frameDeriv e i u) :=
    contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hu
  have h := (hC u (fun i => frameDeriv e i u) (hm hu) (fun i => hm (hd i))
    fun i => isWeakFrameDeriv_frameDeriv he i (hu.of_le (by simp))).2
  have h6 := eLpNorm_pow_eq (frameVolume e) u (n := 6) (by norm_num)
  have h2 (f : Y → V) : eLpNorm f 2 (frameVolume e) ^ 2 = ∫⁻ y, ‖f y‖ₑ ^ 2 ∂frameVolume e :=
    eLpNorm_pow_eq (frameVolume e) f two_ne_zero
  have h3 (a b c d : ℝ≥0∞) : (a + (b + c + d)) ^ 2 ≤ 8 * (a ^ 2 + (b ^ 2 + c ^ 2 + d ^ 2)) := by
    calc _ ≤ 2 * (a ^ 2 + 2 * (2 * (b ^ 2 + c ^ 2) + d ^ 2)) := by
          refine (add_sq_le _ _).trans ?_
          gcongr
          refine (add_sq_le _ _).trans ?_
          gcongr
          exact add_sq_le _ _
      _ ≤ 2 * (4 * a ^ 2 + 2 * (2 * (b ^ 2 + c ^ 2) + 2 * d ^ 2)) := by
          gcongr
          · exact le_mul_of_one_le_left' (by norm_num)
          · exact le_mul_of_one_le_left' (by norm_num)
      _ = _ := by ring
  rw [← h6]
  refine (pow_le_pow_left' h 6).trans ?_
  have h7 (x : ℝ≥0∞) : x ^ 6 = (x ^ 2) ^ 3 := by rw [← pow_mul]
  rw [mul_pow, h7 (_ + _), ENNReal.coe_mul, mul_assoc]
  push_cast
  rw [← mul_pow 8]
  gcongr
  simp only [sobolevSq, ← h2, Fin.sum_univ_three]
  exact h3 _ _ _ _

/-- **The Sobolev inequality on the cylinder.** -/
theorem exists_lintegral_pow_four_cylinder_le : ∃ C : ℝ≥0, ∀ w : ℝ → Y → V,
    IsSmoothFunctionFamily w → ∫⁻ p, ‖w p.1 p.2‖ₑ ^ 4 ∂cylinderMeasure e ≤
      C * pathSize e (cylinderMeasure e) Finset.univ 1 w ^ 2 := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  have : IsFiniteMeasure (cylinderMeasure e) := by unfold cylinderMeasure; infer_instance
  obtain ⟨C, hC⟩ := exists_lintegral_pow_six_le (V := V) he
  refine ⟨NNReal.sqrt (20 * C), fun w hw => ?_⟩
  set μ := frameVolume e
  set ν := cylinderMeasure e
  set P := pathSize e ν Finset.univ 1 w
  set X := ∫⁻ p, ‖w p.1 p.2‖ₑ ^ 4 ∂ν
  -- the derivative in the time
  set K : ℝ × Y → ℝ≥0∞ := fun p => ‖w p.1 p.2‖ₑ + 3 * ‖deriv (fun t => w t p.2) p.1‖ₑ
  set M := ∫⁻ p, ‖w p.1 p.2‖ₑ ^ 2 * K p ∂ν
  have hwm : Measurable fun p : ℝ × Y => ‖w p.1 p.2‖ₑ := hw.continuous.enorm.measurable
  have hdm : Measurable fun p : ℝ × Y => ‖deriv (fun t => w t p.2) p.1‖ₑ :=
    hw.deriv.continuous.enorm.measurable
  have hK : Measurable K := hwm.add (hdm.const_mul 3)
  -- the cubes on the slices
  have h1 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ∫⁻ y, ‖w s y‖ₑ ^ 3 ∂μ ≤ M := by
    refine (lintegral_mono fun y => enorm_pow_three_le_lintegral (hw.contDiff y) hs).trans_eq ?_
    rw [lintegral_lintegral_swap]
    · exact (lintegral_cylinderMeasure he ((hwm.pow_const 2).mul hK)).symm
    · exact (((hwm.pow_const 2).mul hK).comp measurable_swap).aemeasurable
  have h2 : M ^ 2 ≤ X * (20 * P) := by
    refine (lintegral_mul_sq_le (hwm.pow_const 2).aemeasurable hK.aemeasurable).trans ?_
    simp only [← pow_mul]
    refine mul_le_mul' le_rfl ((lintegral_mono fun p => add_sq_le _ _).trans ?_)
    rw [lintegral_const_mul' _ _ (by simp), lintegral_add_left (hwm.pow_const 2)]
    simp only [mul_pow]
    rw [lintegral_const_mul' _ _ (by simp)]
    have h : (∫⁻ p, ‖w p.1 p.2‖ₑ ^ 2 ∂ν) + ∫⁻ p, ‖deriv (fun t => w t p.2) p.1‖ₑ ^ 2 ∂ν ≤ P :=
      add_le_add le_rfl (Finset.single_le_sum (f := fun i => pathSize e ν Finset.univ 0
        (pathDeriv e i w)) (fun _ _ => zero_le) (Finset.mem_univ none))
    calc _ ≤ 2 * (9 * (∫⁻ p, ‖w p.1 p.2‖ₑ ^ 2 ∂ν) +
          9 * ∫⁻ p, ‖deriv (fun t => w t p.2) p.1‖ₑ ^ 2 ∂ν) := by
          gcongr
          · exact le_mul_of_one_le_left' (by norm_num)
          · norm_num
      _ = 18 * ((∫⁻ p, ‖w p.1 p.2‖ₑ ^ 2 ∂ν) +
          ∫⁻ p, ‖deriv (fun t => w t p.2) p.1‖ₑ ^ 2 ∂ν) := by ring
      _ ≤ _ := by
          gcongr
          norm_num
  -- the fourth powers on the slices
  have h3 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (∫⁻ y, ‖w t y‖ₑ ^ 4 ∂μ) ^ 3 ≤
      C * sobolevSq e (w t) ^ 3 * M ^ 2 := by
    have hm : AEMeasurable (fun y => ‖w t y‖ₑ ^ 2) μ :=
      ((hw.contMDiff t).continuous.enorm.measurable.pow_const 2).aemeasurable
    have hH := pow_le_pow_left' (ENNReal.lintegral_mul_le_Lp_mul_Lq μ (p := 3) (q := 3 / 2)
      (by rw [Real.holderConjugate_iff]; norm_num) hm hm) 3
    simp only [Pi.mul_apply, mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at hH
    norm_num at hH
    simp only [← pow_add, Nat.reduceAdd] at hH
    exact hH.trans (mul_le_mul' (hC (w t) (hw.contMDiff t)) (pow_le_pow_left' (h1 t ht) 2))
  have hX : X ≠ ⊤ := by
    have h := pathSize_cylinderMeasure_ne_top he 0 (u := fun t y => ‖w t y‖ ^ 2)
      ((contDiff_norm_sq ℝ).contMDiff.comp hw)
    simpa [pathSize, ← pow_mul] using h
  have hP : P ≠ ⊤ := pathSize_cylinderMeasure_ne_top he 1 hw
  have h4 : X ^ 3 ≤ C * M ^ 2 * P ^ 3 := by
    obtain ⟨c, hc⟩ : ∃ c : ℝ≥0∞, c ^ 3 = C * M ^ 2 := ⟨(C * M ^ 2) ^ (1 / 3 : ℝ), by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num⟩
    rw [← hc, ← mul_pow]
    gcongr
    have hct : c ≠ ⊤ := fun h => by
      rw [h, ENNReal.top_pow three_ne_zero] at hc
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top (ne_top_of_le_ne_top (ENNReal.mul_ne_top hX
        (ENNReal.mul_ne_top (by simp) hP)) h2) hc.symm
    rw [show X = _ from lintegral_cylinderMeasure he (hwm.pow_const 4)]
    refine (setLIntegral_mono' measurableSet_Icc fun t ht => (ENNReal.pow_le_pow_left_iff
      three_ne_zero).1 ((h3 t ht).trans_eq ?_)).trans ((lintegral_const_mul' c _ hct).trans_le
        (mul_le_mul' le_rfl (lintegral_sobolevSq_le he hw)))
    rw [mul_pow, hc]
    ring
  rcases eq_or_ne X 0 with h0 | h0
  · exact h0.trans_le zero_le
  have h5 : X * X ^ 2 ≤ X * (20 * C * P ^ 4) := calc
    X * X ^ 2 = X ^ 3 := by ring
    _ ≤ C * (X * (20 * P)) * P ^ 3 := h4.trans (by gcongr)
    _ = _ := by ring
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1
    (((ENNReal.mul_le_mul_iff_right h0 hX).1 h5).trans_eq ?_)
  rw [mul_pow, ← ENNReal.coe_pow, NNReal.sq_sqrt, ← pow_mul]
  push_cast
  rfl

end MonopoleFloer
