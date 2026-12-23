/-
Mollification of functions of four variables with derivatives in square mean.
-/
import Canon.Lemmas.Analysis.DiracSystem.Mollify
import Canon.Lemmas.TopologicalTheories.Excision.CovariantNorm.Spaces
import Canon.Lemmas.TopologicalTheories.Excision.SobolevLimits

/-!
# Mollification in the Sobolev spaces of functions of four variables

Mollification does not increase the norm of `L²_k`, and a function differs from its mollification at
the scale `ε` by at most `ε` times the norm of its derivative.  The norms of the convolutions of a
bounded sequence with a smooth function bound that of the convolution of the limit.

## Main results

* `FarTopology.Excision.tendsto_mollify`: convergence of mollifications.
* `FarTopology.Excision.normSq_mollify_le`, `FarTopology.Excision.normSq_mollify_sub_le`: their
  norms.
* `FarTopology.Excision.normSq_convolution_le`: convolutions with the limit of a sequence.
-/

open scoped ContDiff Topology ENNReal Convolution
open Set Filter Metric MeasureTheory InstantonWeb DiracSystem

noncomputable section

namespace FarTopology.Excision

open CovariantNorm

section Mollify

/-- The square mean, as an integral with values in `[0, ∞]`. -/
theorem lintegral_enorm_sq_eq {F : Type*} [NormedAddCommGroup F] {u : Coord 4 → F}
    (hu : MemLp u 2 volume) : ∫⁻ y, ‖u y‖ₑ ^ 2 = ENNReal.ofReal (∫ y, ‖u y‖ ^ 2) := by
  rw [ofReal_integral_eq_lintegral_ofReal (hu.integrable_norm_pow two_ne_zero)
    (ae_of_all _ fun _ => sq_nonneg _)]
  exact lintegral_congr fun y => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : Coord 4 → F}

/-- A mollification is near the values of the function. -/
theorem norm_mollify_sub_le [CompleteSpace F] (hu : LocallyIntegrable u) {ε C : ℝ} (hε : 0 < ε)
    {y : Coord 4} {c : F} (h : ∀ t, ‖t‖ < ε → ‖u (y - t) - c‖ ≤ C) :
    ‖mollify volume ε u y - c‖ ≤ C := by
  have hi : Integrable (mollifier volume ε : Coord 4 → ℝ) :=
    (contDiff_mollifier ε).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_mollifier hε)
  have h1 : mollify volume ε u y - c = ∫ t, mollifier volume ε t • (u (y - t) - c) := by
    simp only [smul_sub]
    rw [integral_sub _ (hi.smul_const _), integral_smul_const, integral_mollifier hε, one_smul,
      mollify_apply]
    exact (hasCompactSupport_mollifier hε).convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (contDiff_mollifier ε).continuous hu y
  rw [h1]
  refine (norm_integral_le_of_norm_le (hi.mul_const C) (.of_forall fun t => ?_)).trans_eq ?_
  · rw [norm_smul, Real.norm_of_nonneg (mollifier_nonneg hε t)]
    rcases lt_or_ge ‖t‖ ε with ht | ht
    · exact mul_le_mul_of_nonneg_left (h t ht) (mollifier_nonneg hε t)
    · rw [mollifier_eq_zero hε ht, zero_mul, zero_mul]
  · rw [integral_mul_const, integral_mollifier hε, one_mul]

/-- The mollifications converge where the function is continuous. -/
theorem tendsto_mollify [CompleteSpace F] (hu : LocallyIntegrable u) {y : Coord 4}
    (hy : ContinuousAt u y) :
    Tendsto (fun n : ℕ => mollify volume (1 / (n + 1)) u y) atTop (𝓝 (u y)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 hy (ε / 2) (half_pos hε)
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hδ]
    with n hn
  rw [dist_eq_norm]
  refine (norm_mollify_sub_le hu (by positivity) fun t ht => ?_).trans_lt (half_lt_self hε)
  rw [← dist_eq_norm]
  exact (h (by simpa using ht.trans hn)).le

/-- The derivative of a mollification is the mollification of the derivative. -/
theorem fderiv_mollify {ε : ℝ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) :
    fderiv ℝ (mollify volume ε u) = mollify volume ε (fderiv ℝ u) :=
  funext fun y => (hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    (contDiff_mollifier ε).continuous.locallyIntegrable hu y).fderiv

/-- Mollification does not increase the norms. -/
theorem normSq_mollify_le {ε : ℝ} (hε : 0 < ε) (k : ℕ) (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) : normSq 0 k univ (mollify volume ε u) ≤ normSq 0 k univ u := by
  have h0 {G : Type _} [NormedAddCommGroup G] [NormedSpace ℝ G] {u : Coord 4 → G}
      (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
      normSq 0 0 univ (mollify volume ε u) ≤ normSq 0 0 univ u := by
    have h := hu.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume) hc
    have h1 := memLp_mollify hε h
    rw [normSq_zero_zero, normSq_zero_zero, setLIntegral_univ, setLIntegral_univ,
      lintegral_enorm_sq_eq h, lintegral_enorm_sq_eq h1.1]
    exact ENNReal.ofReal_le_ofReal h1.2
  induction k generalizing F with
  | zero => exact h0 hu hc
  | succ k ih =>
    rw [normSq_succ, normSq_succ, fderiv_mollify (hu.of_le (by simp)) hc]
    exact add_le_add (ih (hu.fderiv_right (by simp)) (hc.fderiv ℝ)) (h0 hu hc)

/-- A function is near its mollifications. -/
theorem normSq_mollify_sub_le [CompleteSpace F] {ε : ℝ} (hε : 0 < ε) (k : ℕ) (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) : normSq 0 k univ (mollify volume ε u - u) ≤
      ENNReal.ofReal (ε ^ 2) * normSq 0 k univ (fderiv ℝ u) := by
  have h0 {G : Type _} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {u : Coord 4 → G}
      (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) : normSq 0 0 univ (mollify volume ε u - u) ≤
        ENNReal.ofReal (ε ^ 2) * normSq 0 0 univ (fderiv ℝ u) := by
    have h := hu.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume) hc
    have h1 := (hu.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (p := 2) (μ := volume)
      (hc.fderiv ℝ)
    rw [normSq_zero_zero, normSq_zero_zero, setLIntegral_univ, setLIntegral_univ,
      lintegral_enorm_sq_eq h1, lintegral_enorm_sq_eq ((memLp_mollify hε h).1.sub h),
      ← ENNReal.ofReal_mul (sq_nonneg ε)]
    exact ENNReal.ofReal_le_ofReal (integral_norm_sq_mollify_sub_le hε (hu.of_le (by simp)) hc)
  induction k generalizing F with
  | zero => exact h0 hu hc
  | succ k ih =>
    have hd : fderiv ℝ (mollify volume ε u - u) = mollify volume ε (fderiv ℝ u) - fderiv ℝ u := by
      rw [← fderiv_mollify (hu.of_le (by simp)) hc]
      exact funext fun y => fderiv_sub ((contDiff_mollify hε
        hu.continuous.locallyIntegrable).differentiable (by simp) y) (hu.differentiable (by simp) y)
    rw [normSq_succ, normSq_succ, hd, mul_add]
    exact add_le_add (ih (hu.fderiv_right (by simp)) (hc.fderiv ℝ)) (h0 hu hc)

end Mollify

section Limits

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {v : ℕ → Coord 4 → F} {u : Coord 4 → F} {R : ℝ}
  (hv : ∀ m, Continuous (v m)) (hR : ∀ m y, ‖v m y‖ ≤ R)
  (h : ∀ y, Tendsto (fun m => v m y) atTop (𝓝 (u y)))
include hv hR h

/-- The limit of a bounded sequence of continuous functions is locally integrable. -/
theorem locallyIntegrable_of_tendsto : LocallyIntegrable u :=
  (memLp_top_of_bound (aestronglyMeasurable_of_tendsto_ae atTop
    (fun m => (hv m).aestronglyMeasurable) (ae_of_all _ h)) R (ae_of_all _ fun y =>
      le_of_tendsto (h y).norm (.of_forall fun m => hR m y))).locallyIntegrable le_top

variable [NormedSpace ℝ F]

/-- The derivatives of the convolutions of a bounded sequence with a smooth function converge. -/
theorem tendsto_iteratedFDeriv_convolution (L : E →L[ℝ] F →L[ℝ] G) {ρ : Coord 4 → E}
    (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) (i : ℕ) (y : Coord 4) :
    Tendsto (fun m => iteratedFDeriv ℝ i (ρ ⋆[L] v m) y) atTop
      (𝓝 (iteratedFDeriv ℝ i (ρ ⋆[L] u) y)) := by
  induction i generalizing E G with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    refine ((continuousMultilinearCurryFin0 ℝ (Coord 4) G).symm.continuous.tendsto _).comp ?_
    refine tendsto_integral_of_dominated_convergence (fun t => ‖L‖ * ‖ρ t‖ * R) (fun m => ?_) ?_
      (fun m => ae_of_all _ fun t => ?_) (ae_of_all _ fun t => ?_)
    · exact ((L.continuous.comp hρ.continuous).clm_apply
        ((hv m).comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    · exact ((hρ.continuous.norm.integrable_of_hasCompactSupport hc.norm).const_mul _).mul_const _
    · exact (L.le_opNorm₂ _ _).trans (mul_le_mul_of_nonneg_left (hR m _) (by positivity))
    · exact ((L (ρ t)).continuous.tendsto _).comp (h (y - t))
  | succ i ih =>
    have hd {w : Coord 4 → F} (hw : LocallyIntegrable w) :
        (fun y => fderiv ℝ (ρ ⋆[L] w) y) = fderiv ℝ ρ ⋆[L.precompL (Coord 4)] w :=
      funext fun y => (hc.hasFDerivAt_convolution_left L (hρ.of_le (by simp)) hw y).fderiv
    simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
      hd (locallyIntegrable_of_tendsto hv hR h), hd (hv _).locallyIntegrable]
    exact ((continuousMultilinearCurryRightEquiv' ℝ i (Coord 4) G).symm.continuous.tendsto _).comp
      (ih (L.precompL (Coord 4)) (hρ.fderiv_right (by simp)) (hc.fderiv ℝ))

/-- **The norms of the convolutions of a bounded sequence** bound that of the limit. -/
theorem normSq_convolution_le (L : E →L[ℝ] F →L[ℝ] G) {ρ : Coord 4 → E} (hρ : ContDiff ℝ ∞ ρ)
    (hc : HasCompactSupport ρ) {k : ℕ} {c : ℝ≥0∞} (hle : ∀ m, normSq 0 k univ (ρ ⋆[L] v m) ≤ c) :
    normSq 0 k univ (ρ ⋆[L] u) ≤ c := by
  have hs {w : Coord 4 → F} (hw : LocallyIntegrable w) : ContDiff ℝ ∞ (ρ ⋆[L] w) :=
    hc.contDiff_convolution_left L hρ hw
  have h1 {w : Coord 4 → F} (hw : LocallyIntegrable w) : normSq 0 k univ (ρ ⋆[L] w) =
      ∫⁻ y, ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j (ρ ⋆[L] w) y‖ₑ ^ 2 := by
    simpa using normSq_eq_lintegral isOpen_univ subset_rfl .univ 0 k (hs hw).contDiffOn
  rw [h1 (locallyIntegrable_of_tendsto hv hR h)]
  have h2 (y : Coord 4) : Tendsto (fun m => ∑ j ∈ Finset.range (k + 1),
      ‖iteratedFDeriv ℝ j (ρ ⋆[L] v m) y‖ₑ ^ 2) atTop
        (𝓝 (∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j (ρ ⋆[L] u) y‖ₑ ^ 2)) :=
    tendsto_finsetSum _ fun j _ => ((ENNReal.continuous_pow 2).tendsto _).comp
      ((tendsto_iteratedFDeriv_convolution hv hR h L hρ hc j y).enorm)
  simp only [← (h2 _).liminf_eq]
  refine (lintegral_liminf_le fun m => Finset.measurable_fun_sum _ fun j _ =>
    (((hs (hv m).locallyIntegrable).continuous_iteratedFDeriv (m := j)
      (mod_cast le_top)).enorm.measurable.pow_const 2)).trans ?_
  exact liminf_le_of_frequently_le' (.of_forall fun m =>
    (h1 (hv m).locallyIntegrable).symm.trans_le (hle m))

end Limits

end FarTopology.Excision
