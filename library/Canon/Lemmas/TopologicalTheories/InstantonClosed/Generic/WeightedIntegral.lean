/-
Primitives of bounded paths with an integrable weight.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.Multiplier
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Primitives with an integrable weight

For an integrable continuous weight `w` with values in `[0, 1]` and a bounded continuous path `f`
the path `t ↦ ∫ s ≤ t, w s • f s` is bounded, depends linearly and boundedly on `f`, has the
derivative `w t • f t`, tends to zero at the early end and has a limit at the late one.  It keeps
operators that are nearly of finite rank nearly of finite rank.

## Main results

* `FarTopology.InstantonClosed.exists_weightedPrimitive`: the operator.
* `FarTopology.InstantonClosed.exists_low_comp_weightedPrimitive`: finite rank is kept.
-/

open Set Filter Topology MeasureTheory
open scoped BoundedContinuousFunction

noncomputable section

namespace FarTopology.InstantonClosed

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] {w : ℝ → ℝ}

omit [CompleteSpace H] in
/-- An integrable weight times a bounded continuous path is integrable. -/
theorem integrable_weight_smul (hw : Continuous w) (hwi : Integrable w) (f : ℝ →ᵇ H) :
    Integrable fun s => w s • f s :=
  (hwi.norm.mul_const ‖f‖).mono' (hw.smul f.continuous).aestronglyMeasurable
    (ae_of_all _ fun s => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm s) (norm_nonneg _))

/-- **The weighted primitive.** -/
theorem exists_weightedPrimitive (hw : Continuous w) (hwi : Integrable w) :
    ∃ J : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H),
      (∀ f t, J f t = ∫ s in Iic t, w s • f s) ∧
      (∀ f t, HasDerivAt (J f) (w t • f t) t) ∧
      (∀ f, Tendsto (J f) atBot (𝓝 0)) ∧
      ∀ f, Tendsto (J f) atTop (𝓝 (∫ s, w s • f s)) := by
  have hd : ∀ (f : ℝ →ᵇ H) t,
      HasDerivAt (fun t => ∫ s in Iic t, w s • f s) (w t • f t) t := fun f t => by
    have hi := integrable_weight_smul hw hwi f
    have heq : (fun t => ∫ s in Iic t, w s • f s) =
        fun t => (∫ s in Iic (0 : ℝ), w s • f s) + ∫ s in (0 : ℝ)..t, w s • f s := by
      funext r
      rw [← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn]
      abel
    rw [heq]
    exact (((hw.smul f.continuous).integral_hasStrictDerivAt 0 t).hasDerivAt).const_add _
  have hb : ∀ (f : ℝ →ᵇ H) t, ‖∫ s in Iic t, w s • f s‖ ≤ (∫ s, ‖w s‖) * ‖f‖ := fun f t => by
    rw [← integral_mul_const]
    refine (norm_integral_le_integral_norm _).trans
      ((setIntegral_le_integral (integrable_weight_smul hw hwi f).norm
        (ae_of_all _ fun s => norm_nonneg _)).trans
      (integral_mono (integrable_weight_smul hw hwi f).norm (hwi.norm.mul_const _) fun s => ?_))
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm s) (norm_nonneg _)
  let J : (ℝ →ᵇ H) →ₗ[ℝ] (ℝ →ᵇ H) :=
    { toFun := fun f => BoundedContinuousFunction.ofNormedAddCommGroup _
        (continuous_iff_continuousAt.2 fun t => (hd f t).continuousAt) _ (hb f)
      map_add' := fun f g => BoundedContinuousFunction.ext fun t => by
        simp only [BoundedContinuousFunction.coe_add, Pi.add_apply, smul_add,
          BoundedContinuousFunction.coe_ofNormedAddCommGroup]
        exact integral_add (integrable_weight_smul hw hwi f).integrableOn
          (integrable_weight_smul hw hwi g).integrableOn
      map_smul' := fun c f => BoundedContinuousFunction.ext fun t => by
        simp only [BoundedContinuousFunction.coe_smul, smul_comm (w _) c, RingHom.id_apply,
          BoundedContinuousFunction.coe_ofNormedAddCommGroup]
        exact integral_smul c _ }
  refine ⟨J.mkContinuous (∫ s, ‖w s‖) fun f =>
      BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
        (mul_nonneg (integral_nonneg fun s => norm_nonneg _) (norm_nonneg _)) (hb f),
    fun f t => rfl, fun f t => hd f t, fun f => ?_, fun f => ?_⟩
  · exact tendsto_integral_Iic_zero tendsto_id
  · exact (aecover_Iic tendsto_id).integral_tendsto_of_countably_generated
      (integrable_weight_smul hw hwi f)

/-- The weighted primitive keeps operators near those with values in spaces of finite dimension,
Lipschitz in time. -/
theorem exists_low_comp_weightedPrimitive (hw : Continuous w) (hwi : Integrable w)
    (hw1 : ∀ t, |w t| ≤ 1) {J : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)}
    (hJ : ∀ f t, J f t = ∫ s in Iic t, w s • f s) {G : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)}
    (hG : ∀ δ > 0, ∃ (W : Submodule ℝ H) (L : ℝ) (G₀ : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)),
      FiniteDimensional ℝ W ∧ (∀ f t, G₀ f t ∈ W) ∧ ‖G - G₀‖ ≤ δ ∧
        ∀ f s t, ‖G₀ f t - G₀ f s‖ ≤ L * ‖f‖ * |t - s|) :
    ∀ δ > 0, ∃ (W : Submodule ℝ H) (L : ℝ) (G₀ : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)),
      FiniteDimensional ℝ W ∧ (∀ f t, G₀ f t ∈ W) ∧ ‖J ∘L G - G₀‖ ≤ δ ∧
        ∀ f s t, ‖G₀ f t - G₀ f s‖ ≤ L * ‖f‖ * |t - s| := by
  intro δ hδ
  obtain ⟨W, -, G₀, hW, hmem, hclose, -⟩ := hG (δ / (‖J‖ + 1)) (by positivity)
  have hd : ∀ (f : ℝ →ᵇ H) r, HasDerivAt (J f) (w r • f r) r := by
    obtain ⟨J', hJ', hd, -⟩ := exists_weightedPrimitive (H := H) hw hwi
    intro f r
    rw [show ⇑(J f) = J' f from funext fun s => (hJ f s).trans (hJ' f s).symm]
    exact hd f r
  refine ⟨W, ‖G₀‖, J ∘L G₀, hW, fun f t => ?_, ?_, fun f s t => ?_⟩
  · have : IsClosed (W : Set H) := W.closed_of_finiteDimensional
    have : CompleteSpace W := this.completeSpace_coe
    have h := W.subtypeL.integral_comp_comm (φ := fun s => (⟨w s • G₀ f s, W.smul_mem _ (hmem f s)⟩ : W))
      (μ := volume.restrict (Iic t)) ?_
    · rw [ContinuousLinearMap.comp_apply, hJ]
      exact h ▸ Submodule.coe_mem _
    · refine ((integrable_weight_smul hw hwi (G₀ f)).integrableOn.norm).mono'
        ((hw.smul (G₀ f).continuous).subtype_mk _).aestronglyMeasurable (ae_of_all _ fun s => le_rfl)
  · rw [← ContinuousLinearMap.comp_sub]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine (mul_le_mul_of_nonneg_left hclose (norm_nonneg _)).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg J]
  · have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := J (G₀ f)) (C := ‖G₀‖ * ‖f‖) (fun r _ => (hd (G₀ f) r).hasDerivWithinAt) (fun r _ => ?_)
      (mem_univ s) (mem_univ t)
    · simpa [mul_assoc, Real.norm_eq_abs] using h
    · rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hw1 r)).trans
        (((G₀ f).norm_coe_le_norm r).trans (G₀.le_opNorm f))

end FarTopology.InstantonClosed

end
