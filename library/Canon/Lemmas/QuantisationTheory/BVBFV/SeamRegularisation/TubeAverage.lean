/-
Scaled averages of an inverse power of a distance next to a submersive point.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.TubeSingularity

/-!
# Scaled averages next to a submersive point

Let `f` map `N`-space to `k`-space with surjective derivative at a point.  For points `y` near it
and small widths `w`, the average over `‖ξ‖ < 1` of the inverse power `k - 1` of the distance of
`f (y + w ξ)` to any value is at most a constant times the inverse power of the width; so is the
average of the same power of the distance of the values at two points moved independently.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.exists_scaledAverage_inv_le`
* `QuantisationTheory.BVBFV.SeamRegularisation.exists_scaledPairAverage_inv_le`
-/

open Set Filter Function MeasureTheory Metric
open scoped Topology ENNReal NNReal

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

variable {k N : ℕ}

/-- **Near a submersive point the scaled averages of the inverse power `k - 1` of the distance
to any value are at most the inverse power of the width.** -/
theorem exists_scaledAverage_inv_le {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin k)}
    {f' : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k)} {a : EuclideanSpace ℝ (Fin N)}
    (hf : HasStrictFDerivAt f f' a) (hfm : Measurable f) (hsurj : Surjective f') :
    ∃ W ∈ 𝓝 a, ∃ w₀ > (0 : ℝ), ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ y ∈ W, ∀ w ∈ Ioc 0 w₀, ∀ c,
      ∫⁻ ξ in ball (0 : EuclideanSpace ℝ (Fin N)) 1,
          ENNReal.ofReal ((‖f (y + w • ξ) - c‖ ^ (k - 1))⁻¹) ≤
        C * ENNReal.ofReal ((w ^ (k - 1))⁻¹) := by
  -- a plane transverse to the fibres
  obtain ⟨g, hg⟩ := f'.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hsurj)
  set J := LinearMap.toContinuousLinearMap g
  have hinj : Injective (f'.comp J) := fun u v h => by
    simpa using (LinearMap.congr_fun hg u).symm.trans (h.trans (LinearMap.congr_fun hg v))
  obtain ⟨K, hK0, hK⟩ := (f'.comp J).toLinearMap.exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 hinj)
  obtain ⟨s, hs, hlin⟩ := hf.approximates_deriv_on_nhds (c := (2 * K * (‖J‖₊ + 1))⁻¹)
    (Or.inr (by positivity))
  obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.mem_nhds_iff.1 hs
  set R := 1 / (2 * (‖J‖ + 1))
  have hR : 0 < R := by positivity
  have hJle : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin k)) R, ‖J x‖ < 1 := fun x hx => by
    rw [mem_closedBall_zero_iff] at hx
    have h2 : (‖J‖ + 1) * R = 1 / 2 := by simp only [R]; field_simp
    nlinarith [J.le_opNorm x, mul_le_mul_of_nonneg_left hx (norm_nonneg J)]
  have hMtop := ((CrossPropagator.integrableOn_inv_norm_pow k (3 * R)).integrable.const_mul
    ((4 * (K : ℝ)) ^ (k - 1))).lintegral_lt_top.ne
  refine ⟨ball a (ρ₀ / 2), ball_mem_nhds _ (half_pos hρ₀), ρ₀ / 12, by positivity, _,
    ENNReal.div_ne_top (ENNReal.mul_ne_top hMtop
      (measure_ball_lt_top (μ := (volume : Measure (EuclideanSpace ℝ (Fin N))))
        (x := 0) (r := 2 * (1 : ℝ))).ne)
      (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin k)) hR).ne',
    fun y hy w hw c => ?_⟩
  have hw0 : 0 < w := hw.1
  set G : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin k) := fun ξ => w⁻¹ • f (y + w • ξ)
  have hin : ∀ η ∈ ball (0 : EuclideanSpace ℝ (Fin N)) (2 * 1), ∀ x ∈ closedBall 0 R,
      y + w • (η + J x) ∈ s := fun η hη x hx => hball (by
    rw [mem_ball_zero_iff] at hη
    rw [mem_ball, dist_eq_norm] at hy ⊢
    have h1 : ‖w • (η + J x)‖ ≤ w * 3 := by
      rw [norm_smul, Real.norm_of_nonneg hw0.le]
      exact mul_le_mul_of_nonneg_left (by linarith [norm_add_le η (J x), hJle x hx]) hw0.le
    rw [show y + w • (η + J x) - a = y - a + w • (η + J x) by abel]
    linarith [norm_add_le (y - a) (w • (η + J x)), hw.2])
  have hcont : ∀ η ∈ ball (0 : EuclideanSpace ℝ (Fin N)) (2 * 1),
      ContinuousOn (fun x => G (η + J x)) (closedBall 0 R) := fun η hη =>
    (hlin.continuousOn.comp (f := fun x => y + w • (η + J x))
      (Continuous.continuousOn (by fun_prop)) fun x hx => hin η hη x hx).const_smul w⁻¹
  have hanti : ∀ η ∈ ball (0 : EuclideanSpace ℝ (Fin N)) (2 * 1), ∀ x ∈ closedBall 0 R,
      ∀ x' ∈ closedBall 0 R, ‖x - x'‖ ≤ 2 * K * ‖G (η + J x) - G (η + J x')‖ := by
    intro η hη x hx x' hx'
    refine norm_le_two_mul_of_approx J hK0 hK ?_
    have h2 := hlin _ (hin η hη x hx) _ (hin η hη x' hx')
    rw [show y + w • (η + J x) - (y + w • (η + J x')) = w • J (x - x') by rw [map_sub]; module,
      map_smul, norm_smul, Real.norm_of_nonneg hw0.le] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hw0.le)
    rw [← Real.norm_of_nonneg (inv_nonneg.2 hw0.le), ← norm_smul, Real.norm_of_nonneg
      (inv_nonneg.2 hw0.le), smul_sub, smul_sub, inv_smul_smul₀ hw0.ne'] at h3
    refine h3.trans (le_of_eq ?_)
    field_simp
  have hGm : Measurable G := (hfm.comp (by fun_prop)).const_smul w⁻¹
  calc ∫⁻ ξ in ball (0 : EuclideanSpace ℝ (Fin N)) 1,
        ENNReal.ofReal ((‖f (y + w • ξ) - c‖ ^ (k - 1))⁻¹)
      = ENNReal.ofReal ((w ^ (k - 1))⁻¹) * ∫⁻ ξ in ball (0 : EuclideanSpace ℝ (Fin N)) 1,
          ENNReal.ofReal ((‖G ξ - w⁻¹ • c‖ ^ (k - 1))⁻¹) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun ξ => ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← mul_inv, ← mul_pow, ← smul_sub, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.2 hw0.le), mul_inv_cancel_left₀ hw0.ne']
    _ ≤ _ := by
        rw [mul_comm]
        exact mul_le_mul_left
          (setLIntegral_inv_le_of_antilipschitz J 0 hR hJle hGm hcont hanti _) _

/-- **The same for two points moved independently.** -/
theorem exists_scaledPairAverage_inv_le
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin k)}
    {f' : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k)} {a : EuclideanSpace ℝ (Fin N)}
    (hf : HasStrictFDerivAt f f' a) (hfm : Measurable f) (hsurj : Surjective f') :
    ∃ W ∈ 𝓝 a, ∃ w₀ > (0 : ℝ), ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ y ∈ W ×ˢ W, ∀ w ∈ Ioc 0 w₀,
      ∫⁻ ξ in ball (0 : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) 1,
          ENNReal.ofReal ((‖f (y.1 + w • ξ.1) - f (y.2 + w • ξ.2)‖ ^ (k - 1))⁻¹)
            ∂((volume : Measure (EuclideanSpace ℝ (Fin N))).prod volume) ≤
        C * ENNReal.ofReal ((w ^ (k - 1))⁻¹) := by
  obtain ⟨W, hW, w₀, hw₀, C, hC, hle⟩ := exists_scaledAverage_inv_le hf hfm hsurj
  refine ⟨W, hW, w₀, hw₀, C * volume (ball (0 : EuclideanSpace ℝ (Fin N)) 1),
    ENNReal.mul_ne_top hC measure_ball_lt_top.ne, fun y hy w hw => ?_⟩
  have hm : Measurable fun ξ : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) =>
      ENNReal.ofReal ((‖f (y.1 + w • ξ.1) - f (y.2 + w • ξ.2)‖ ^ (k - 1))⁻¹) :=
    ENNReal.measurable_ofReal.comp
      (((hfm.comp (by fun_prop)).sub (hfm.comp (by fun_prop))).norm.pow_const _).inv
  rw [show (0 : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) = (0, 0) from rfl,
    ← ball_prod_same, ← Measure.prod_restrict, lintegral_prod_symm' _ hm]
  refine (setLIntegral_mono measurable_const fun η _ =>
    hle y.1 hy.1 w hw (f (y.2 + w • η))).trans ?_
  rw [setLIntegral_const]
  exact (mul_right_comm _ _ _).le

end QuantisationTheory.BVBFV.SeamRegularisation

end
