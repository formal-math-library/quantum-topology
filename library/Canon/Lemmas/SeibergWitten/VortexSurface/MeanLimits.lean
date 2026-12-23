/-
Limits and cut-offs in mean square on the product of the line with a three-manifold.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Norms

/-!
# Limits in mean square

Bounds in mean square on the product of the line with a closed three-manifold persist for limits,
and a smooth function that decays exponentially is a limit of smooth functions of compact support.

## Main results

* `SeibergWitten.VortexSurface.pathMean_le_of_tendsto`: bounds for limits.
* `SeibergWitten.VortexSurface.exists_isTestField_seq`: cut-offs.
-/

open Filter Manifold MeasureTheory Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ) {W : Type*}
  [NormedAddCommGroup W]

include he

/-- Bounds in mean square persist for limits. -/
theorem pathMean_le_of_tendsto {f : ℕ → ℝ → Y → W} {g : ℝ → Y → W} (hf : ∀ k, IsCompactPath (f k))
    (hg : Continuous fun p : ℝ × Y => g p.1 p.2)
    (h : ∀ᵐ p : ℝ × Y ∂(volume.prod (frameVolume e)),
      Tendsto (fun k => f k p.1 p.2) atTop (𝓝 (g p.1 p.2))) {B : ℝ}
    (hB : ∀ k, pathMean e (f k) ≤ B) : pathMean e g ≤ B := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans (hB 0)
  have h1 : eLpNorm (fun p : ℝ × Y => g p.1 p.2) 2 (volume.prod (frameVolume e)) ≤
      ENNReal.ofReal B := by
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun k => (hf k).1.aestronglyMeasurable) _ h).trans
      (liminf_le_of_le (by isBoundedDefault) fun b hb => ?_)
    obtain ⟨k, hk⟩ := hb.exists
    refine hk.trans ?_
    rw [← ofReal_lpNorm ((hf k).memLp he 2), ← (hf k).pathMean_eq_lpNorm he]
    exact ENNReal.ofReal_le_ofReal (hB k)
  have h2 : MemLp (fun p : ℝ × Y => g p.1 p.2) 2 (volume.prod (frameVolume e)) :=
    ⟨hg.aestronglyMeasurable, h1.trans_lt ENNReal.ofReal_lt_top⟩
  have h3 : pathMean e g = lpNorm (fun p : ℝ × Y => g p.1 p.2) 2 (volume.prod (frameVolume e)) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top h2.1, pathMean,
      Real.sqrt_eq_rpow]
    norm_num
  rwa [h3, ← ENNReal.ofReal_le_ofReal_iff hB0, ofReal_lpNorm h2]

/-- **Cut-offs** of a smooth function that decays exponentially. -/
theorem exists_isTestField_seq [T2Space Y] [NormedSpace ℝ W] {f : ℝ → Y → W}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ fun p : ℝ × Y => f p.1 p.2) {δ B : ℝ}
    (hδ : 0 < δ) (hB : ∀ t y, ‖f t y‖ ≤ B * Real.exp (-(δ * |t|))) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : ℕ → ℝ → Y → W, (∀ k, IsTestField Set.univ (F k)) ∧
      (∀ t y, Tendsto (fun k => F k t y) atTop (𝓝 (f t y))) ∧ pathMean e (F 0) ≤ pathMean e f ∧
      ∀ k, pathMean e (fun t y => F (k + 1) t y - F k t y) ≤ ε / 2 ^ k := by
  have := isFiniteMeasure_frameVolume he
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  have h1 : Integrable (fun p : ℝ × Y => Real.exp (-(δ * |p.1|)))
      (volume.prod (frameVolume e)) := by
    have h2 : Integrable fun t : ℝ => Real.exp (-(δ * |t|)) := by
      refine (integrable_inv_one_add_sq.const_mul (1 + 2 / δ ^ 2)).mono'
        (by fun_prop) (.of_forall fun t => ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg, ← div_eq_mul_inv,
        le_div_iff₀ (by positivity), ← div_eq_inv_mul, div_le_iff₀ (Real.exp_pos _)]
      have h3 := Real.quadratic_le_exp_of_nonneg (mul_nonneg hδ.le (abs_nonneg t))
      calc 1 + t ^ 2 ≤ (1 + 2 / δ ^ 2) * (1 + δ * |t| + (δ * |t|) ^ 2 / 2) := by
            have h4 : 2 / δ ^ 2 * ((δ * |t|) ^ 2 / 2) = t ^ 2 := by
              rw [mul_pow, sq_abs]
              field_simp
            have h5 : 0 ≤ 2 / δ ^ 2 * (1 + δ * |t|) + δ * |t| + (δ * |t|) ^ 2 / 2 := by positivity
            linarith
        _ ≤ _ := by gcongr
    exact h2.comp_fst _
  have hB0 (t : ℝ) (y : Y) : ‖f t y‖ ≤ |B| * Real.exp (-(δ * |t|)) :=
    (hB t y).trans (mul_le_mul_of_nonneg_right (le_abs_self B) (Real.exp_pos _).le)
  have h0 (t : ℝ) : Real.exp (-(δ * |t|)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have hfi : Integrable (fun p : ℝ × Y => ‖f p.1 p.2‖ ^ 2) (volume.prod (frameVolume e)) := by
    refine (h1.const_mul (|B| ^ 2)).mono' (hf.continuous.norm.pow 2).aestronglyMeasurable
      (.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine (pow_le_pow_left₀ (norm_nonneg _) (hB0 p.1 p.2) 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_of_le_one (Real.exp_pos _).le (h0 _) two_ne_zero)
      (sq_nonneg _)
  set K := √(∫ p : ℝ × Y, Real.exp (-(δ * |p.1|)) ∂(volume.prod (frameVolume e)))
  obtain ⟨c, hc, hc2, hcK⟩ : ∃ c > 0, Real.exp (-(δ / 2 * c)) ≤ 1 / 2 ∧
      |B| * K * Real.exp (-(δ / 2 * c)) ≤ ε := by
    have h2 : Tendsto (fun c => Real.exp (-(δ / 2 * c))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (half_pos hδ))
    have h3 := h2.const_mul (|B| * K)
    rw [mul_zero] at h3
    obtain ⟨c, h4, h5, h6⟩ := ((h2.eventually_le_const one_half_pos).and
      ((h3.eventually_le_const hε).and (eventually_gt_atTop 0))).exists
    exact ⟨c, h6, h4, h5⟩
  let b (k : ℕ) : ContDiffBump (0 : ℝ) :=
    ⟨c * (k + 1), c * (k + 1) + 1, by positivity, lt_add_one _⟩
  have h2 (k : ℕ) (t : ℝ) (ht : |t| ≤ c * (k + 1)) (y : Y) : b k t • f t y = f t y := by
    rw [(b k).one_of_mem_closedBall (mem_closedBall_zero_iff.2 ht), one_smul]
  refine ⟨fun k t y => b k t • f t y, fun k => ⟨?_, ?_, Set.subset_univ _⟩, fun t y => ?_, ?_,
    fun k => ?_⟩
  · exact ((b k).contDiff.contMDiff.comp contMDiff_fst).smul hf
  · refine .intro ((isCompact_closedBall (0 : ℝ) (b k).rOut).prod isCompact_univ) fun p hp => ?_
    have h3 : (b k).rOut ≤ dist p.1 0 := le_of_not_ge fun h => hp ⟨h, trivial⟩
    exact (congrArg (· • f p.1 p.2) ((b k).zero_of_le_dist h3)).trans (zero_smul _ _)
  · obtain ⟨n, hn⟩ := exists_nat_ge (|t| / c)
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop n).mono fun k hk => ?_)
    rw [div_le_iff₀' hc] at hn
    exact (h2 k t (hn.trans (mul_le_mul_of_nonneg_left ((Nat.cast_le.2 hk).trans
      (le_add_of_nonneg_right zero_le_one)) hc.le)) y).symm
  · refine Real.sqrt_le_sqrt (integral_mono_of_nonneg (.of_forall fun p => sq_nonneg _) hfi
      (.of_forall fun p => pow_le_pow_left₀ (norm_nonneg _) ?_ 2))
    rw [norm_smul, Real.norm_of_nonneg (b 0).nonneg]
    exact mul_le_of_le_one_left (norm_nonneg _) (b 0).le_one
  · have h3 (t : ℝ) (y : Y) : ‖b (k + 1) t • f t y - b k t • f t y‖ ^ 2 ≤
        (|B| * Real.exp (-(δ / 2 * c)) ^ (k + 1)) ^ 2 * Real.exp (-(δ * |t|)) := by
      obtain ht | ht := le_or_gt |t| (c * (k + 1))
      · have ht' : |t| ≤ c * ((k + 1 : ℕ) + 1) := ht.trans (by push_cast; nlinarith)
        rw [h2 k t ht, h2 (k + 1) t ht', sub_self, norm_zero, zero_pow two_ne_zero]
        positivity
      · have h4 : ‖b (k + 1) t • f t y - b k t • f t y‖ ≤ |B| * Real.exp (-(δ * |t|)) := by
          rw [← sub_smul, norm_smul]
          refine (mul_le_of_le_one_left (norm_nonneg _) (abs_le.2 ⟨?_, ?_⟩)).trans (hB0 t y)
          · linarith [(b k).le_one (x := t), (b (k + 1)).nonneg (x := t)]
          · linarith [(b (k + 1)).le_one (x := t), (b k).nonneg (x := t)]
        have h5 : Real.exp (-(δ * |t|)) ≤ (Real.exp (-(δ / 2 * c)) ^ (k + 1)) ^ 2 := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_le_exp]
          push_cast
          nlinarith
        refine (pow_le_pow_left₀ (norm_nonneg _) h4 2).trans ?_
        rw [mul_pow, mul_pow, mul_assoc, sq (Real.exp (-(δ * |t|)))]
        gcongr
    refine (Real.sqrt_le_sqrt (integral_mono_of_nonneg (.of_forall fun p => sq_nonneg _)
      (h1.const_mul _) (.of_forall fun p => h3 p.1 p.2))).trans ?_
    rw [integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    calc |B| * Real.exp (-(δ / 2 * c)) ^ (k + 1) * K =
          |B| * K * Real.exp (-(δ / 2 * c)) * Real.exp (-(δ / 2 * c)) ^ k := by ring
      _ ≤ ε * (1 / 2) ^ k := by gcongr
      _ = ε / 2 ^ k := by rw [one_div, inv_pow, div_eq_mul_inv]

end SeibergWitten.VortexSurface
