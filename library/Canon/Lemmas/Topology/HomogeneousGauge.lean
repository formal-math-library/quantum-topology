/-
Radial straightening of a homogeneous gauge.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Homogeneous gauges

A continuous function which is positively homogeneous of degree one and positive away from the
origin, such as the gauge of a body that is strictly star shaped about the origin, becomes the norm
after a homeomorphism which moves every point along its ray.

## Main results

* `BallCut.exists_homeomorph_norm_eq`: the homeomorphism.
-/

open Set Metric Topology Filter

namespace BallCut

/-- A gauge becomes the norm after a homeomorphism along the rays. -/
theorem exists_homeomorph_norm_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {N : V → ℝ} (hc : Continuous N)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ x, N (t • x) = t * N x) (hpos : ∀ x, x ≠ 0 → 0 < N x) :
    ∃ h : V ≃ₜ V, (∀ x, ‖h x‖ = N x) ∧ ∀ x, ∃ c : ℝ, 0 < c ∧ h x = c • x := by
  have : ProperSpace V := FiniteDimensional.proper_real V
  have h0 : N 0 = 0 := by simpa using hs 0 le_rfl 0
  have hnn : ∀ x, 0 ≤ N x := fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    exacts [h0.ge, (hpos x hx).le]
  -- a lower bound on the unit sphere
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ x, ‖x‖ ≤ C * N x := by
    rcases (sphere (0 : V) 1).eq_empty_or_nonempty with he | hne
    · refine ⟨0, fun x => ?_⟩
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      · exact absurd (show ‖x‖⁻¹ • x ∈ sphere (0 : V) 1 by simp [norm_smul, hx]) (by simp [he])
    · obtain ⟨z, hz, hmin⟩ := (isCompact_sphere (0 : V) 1).exists_isMinOn hne hc.continuousOn
      have hz0 : z ≠ 0 := ne_zero_of_mem_unit_sphere ⟨z, hz⟩
      refine ⟨(N z)⁻¹, fun x => ?_⟩
      rcases eq_or_ne x 0 with rfl | hx
      · simp [h0]
      · have h1 : N z ≤ N (‖x‖⁻¹ • x) := isMinOn_iff.1 hmin _ (by simp [norm_smul, hx])
        rw [hs _ (by positivity)] at h1
        rw [inv_mul_eq_div, le_div_iff₀ (hpos z hz0)]
        calc ‖x‖ * N z ≤ ‖x‖ * (‖x‖⁻¹ * N x) := mul_le_mul_of_nonneg_left h1 (norm_nonneg x)
          _ = N x := by rw [mul_inv_cancel_left₀ (norm_ne_zero_iff.2 hx)]
  let f : V → V := fun x => (N x / ‖x‖) • x
  let g : V → V := fun x => (‖x‖ / N x) • x
  have hfn : ∀ x, ‖f x‖ = N x := fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · simp [f, h0]
    · simp only [f, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hnn x) (norm_nonneg x))]
      field_simp [norm_ne_zero_iff.2 hx]
  have hgN : ∀ x, N (g x) = ‖x‖ := fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · simp [g, h0]
    · rw [hs _ (div_nonneg (norm_nonneg x) (hnn x))]
      field_simp [(hpos x hx).ne']
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · rw [ContinuousAt, show f 0 = 0 by simp [f], tendsto_zero_iff_norm_tendsto_zero]
      simpa [hfn, h0] using hc.tendsto 0
    · exact (hc.continuousAt.div continuous_norm.continuousAt (norm_ne_zero_iff.2 hx)).smul
        continuousAt_id
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · rw [ContinuousAt, show g 0 = 0 by simp [g]]
      refine squeeze_zero_norm (a := fun y => C * ‖y‖) (fun y => ?_) ?_
      · exact (hC (g y)).trans_eq (by rw [hgN])
      · exact (show Continuous fun y : V => C * ‖y‖ by fun_prop).tendsto' 0 0 (by simp)
    · exact (continuous_norm.continuousAt.div hc.continuousAt (hpos x hx).ne').smul continuousAt_id
  refine ⟨⟨⟨f, g, fun x => ?_, fun x => ?_⟩, hfc, hgc⟩, hfn, fun x => ?_⟩
  · rcases eq_or_ne x 0 with rfl | hx
    · simp [f, g]
    · show (‖f x‖ / N (f x)) • (N x / ‖x‖) • x = x
      rw [hfn, hs _ (div_nonneg (hnn x) (norm_nonneg x)), smul_smul]
      conv_rhs => rw [← one_smul ℝ x]
      congr 1
      field_simp [norm_ne_zero_iff.2 hx, (hpos x hx).ne']
  · rcases eq_or_ne x 0 with rfl | hx
    · simp [f, g]
    · show (N (g x) / ‖g x‖) • (‖x‖ / N x) • x = x
      rw [hgN, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg x) (hnn x)),
        smul_smul]
      conv_rhs => rw [← one_smul ℝ x]
      congr 1
      field_simp [norm_ne_zero_iff.2 hx, (hpos x hx).ne']
  · rcases eq_or_ne x 0 with rfl | hx
    · exact ⟨1, one_pos, by simp [f]⟩
    · exact ⟨_, div_pos (hpos x hx) (norm_pos_iff.2 hx), rfl⟩

end BallCut
