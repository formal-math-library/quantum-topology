import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact

/-!
# The unit set of a homogeneous gauge is a ball

A continuous function on a proper normed space that is positive off the origin and absolutely
homogeneous of degree one cuts out at one a set homeomorphic to the closed unit ball, star-shaped
about the origin and perhaps not convex: the rays are rescaled.

## Main definitions

* `homeomorphClosedBallOfGauge`.
-/

noncomputable section

open Set Filter Metric
open scoped Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- The unit set of a continuous, absolutely homogeneous gauge that is positive off the origin is
the closed unit ball, with the rays rescaled. -/
def homeomorphClosedBallOfGauge {g : E → ℝ} (hg : Continuous g)
    (hsmul : ∀ (c : ℝ) (v : E), g (c • v) = |c| * g v) (hpos : ∀ v, v ≠ 0 → 0 < g v) :
    {v // g v ≤ 1} ≃ₜ closedBall (0 : E) 1 :=
  have h0 : g 0 = 0 := by simpa using hsmul 0 0
  have hnn : ∀ v, 0 ≤ g v := fun v =>
    (eq_or_ne v 0).elim (fun h => by rw [h, h0]) fun h => (hpos v h).le
  have hto : ∀ v, ‖(g v / ‖v‖) • v‖ = g v := fun v => by
    rcases eq_or_ne v 0 with rfl | h
    · simp [h0]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hnn v) (norm_nonneg v)),
        div_mul_cancel₀ _ (norm_ne_zero_iff.2 h)]
  have hof : ∀ v, g ((‖v‖ / g v) • v) = ‖v‖ := fun v => by
    rcases eq_or_ne v 0 with rfl | h
    · simp [h0]
    · rw [hsmul, abs_of_nonneg (div_nonneg (norm_nonneg v) (hnn v)),
        div_mul_cancel₀ _ (hpos v h).ne']
  { toFun := fun v => ⟨(g v.1 / ‖v.1‖) • v.1,
      mem_closedBall_zero_iff.2 ((hto v.1).trans_le v.2)⟩
    invFun := fun w => ⟨(‖w.1‖ / g w.1) • w.1,
      (hof w.1).trans_le (mem_closedBall_zero_iff.1 w.2)⟩
    left_inv := fun v => Subtype.ext <| by
      rcases eq_or_ne v.1 0 with h | h
      · simp [h]
      · have hn := norm_ne_zero_iff.2 h
        have hg' := (hpos _ h).ne'
        show (‖(g v.1 / ‖v.1‖) • v.1‖ / g ((g v.1 / ‖v.1‖) • v.1)) • (g v.1 / ‖v.1‖) • v.1 = v.1
        rw [hto, hsmul, smul_smul, abs_of_nonneg (div_nonneg (hnn _) (norm_nonneg _))]
        convert one_smul ℝ v.1 using 2
        field_simp
    right_inv := fun w => Subtype.ext <| by
      rcases eq_or_ne w.1 0 with h | h
      · simp [h]
      · have hn := norm_ne_zero_iff.2 h
        have hg' := (hpos _ h).ne'
        show (g ((‖w.1‖ / g w.1) • w.1) / ‖(‖w.1‖ / g w.1) • w.1‖) • (‖w.1‖ / g w.1) • w.1 = w.1
        rw [hof, norm_smul, smul_smul, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg (norm_nonneg _) (hnn _))]
        convert one_smul ℝ w.1 using 2
        field_simp
    continuous_toFun := by
      refine ((continuous_iff_continuousAt.2 fun v => ?_ :
        Continuous fun v : E => (g v / ‖v‖) • v).comp continuous_subtype_val).subtype_mk _
      rcases eq_or_ne v 0 with rfl | h
      · rw [ContinuousAt, smul_zero, tendsto_zero_iff_norm_tendsto_zero]
        simp only [hto]
        simpa [h0] using hg.tendsto (0 : E)
      · exact (hg.continuousAt.div continuous_norm.continuousAt
          (norm_ne_zero_iff.2 h)).smul continuousAt_id
    continuous_invFun := by
      refine ((continuous_iff_continuousAt.2 fun v => ?_ :
        Continuous fun v : E => (‖v‖ / g v) • v).comp continuous_subtype_val).subtype_mk _
      rcases eq_or_ne v 0 with rfl | h
      · obtain ⟨m, hm, hle⟩ := (isCompact_sphere (0 : E) 1).exists_forall_le' hg.continuousOn
          (a := (0 : ℝ)) fun u hu => hpos u (ne_zero_of_mem_unit_sphere ⟨u, hu⟩)
        have hmg : ∀ u, ‖u‖ ≤ g u / m := fun u => by
          rcases eq_or_ne u 0 with rfl | hu
          · simp [h0]
          · have := hle (‖u‖⁻¹ • u) (mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hu))
            rw [hsmul, abs_inv, abs_norm, le_inv_mul_iff₀ (norm_pos_iff.2 hu)] at this
            rw [le_div_iff₀ hm]
            exact this
        have ht := (continuous_norm (E := E)).div_const m |>.tendsto 0
        rw [norm_zero, zero_div] at ht
        rw [ContinuousAt, smul_zero]
        refine squeeze_zero_norm (fun u => ?_) ht
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg u) (hnn u))]
        rcases eq_or_ne u 0 with rfl | hu
        · simp
        · rw [div_mul_eq_mul_div, div_le_div_iff₀ (hpos u hu) hm, mul_assoc]
          exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hm).1 (hmg u)) (norm_nonneg u)
      · exact (continuous_norm.continuousAt.div hg.continuousAt
          (hpos v h).ne').smul continuousAt_id }

end Canon
