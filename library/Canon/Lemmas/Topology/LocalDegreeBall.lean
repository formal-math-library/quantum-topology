/-
Deformations of a map of local degree one on a whole ball.
-/
import Canon.Lemmas.Topology.LocalDegreeNormed

/-!
# Local degree one and deformations on a ball

A map of local degree one at `p` is deformed, on a ball around `p` with the centre included, to
the translation by `-p`, through maps that vanish only at the centre: the deformation on the
punctured ball is rescaled so that its length interpolates between the lengths at the two ends.

## Main results

* `IsOrientationPreservingAt.exists_ball_homotopy`
-/

open Metric Filter Set Topology

/-- A map of local degree one at `p` is deformed on a ball around `p` to `v ↦ v - p` through maps
that vanish only at `p`. -/
theorem IsOrientationPreservingAt.exists_ball_homotopy {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {g : E → E} {p : E}
    (hg : IsOrientationPreservingAt g p) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ K : ℝ × E → E, ContinuousOn K (Icc (0 : ℝ) 1 ×ˢ ball p ε) ∧
      (∀ v ∈ ball p ε, K (0, v) = g v - g p ∧ K (1, v) = v - p) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ v ∈ ball p ε, K (t, v) = 0 ↔ v = p := by
  obtain ⟨δ, hδ, hcont⟩ := Metric.eventually_nhds_iff_ball.1 hg.eventually_continuousAt
  obtain ⟨-, ε₀, hε₀, φ, χ, hφ, hχ, hom⟩ := hg
  obtain ⟨ε, hε, hεε₀, hεδ⟩ : ∃ ε, 0 < ε ∧ ε ≤ ε₀ ∧ ε ≤ δ :=
    ⟨min ε₀ δ, lt_min hε₀ hδ, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨φ', χ', hφ', hχ', hom'⟩ :=
    IsOrientationPreservingAt.exists_homotopic_of_le hφ hχ hom hεε₀
  obtain ⟨H, hH, hH0, hH1, hHne, hHoff⟩ :=
    NonvanishingHomotopy.exists_continuousOn_of_homotopic hom'
  let r : ℝ × E → ℝ := fun z => (1 - z.1) * ‖g z.2 - g p‖ + z.1 * ‖z.2 - p‖
  have hp : ∀ t, H (t, p) = 0 := fun t => hHoff t p fun h => h.2 rfl
  have hr : ContinuousOn r (Icc (0 : ℝ) 1 ×ˢ ball p ε) := fun z hz => by
    have h : ContinuousAt (fun z : ℝ × E => g z.2) z :=
      (hcont z.2 (ball_subset_ball hεδ hz.2)).comp (x := z) continuousAt_snd
    exact (((continuousAt_const.sub continuousAt_fst).mul (h.sub continuousAt_const).norm).add
      (continuousAt_fst.mul (continuousAt_snd.sub continuousAt_const).norm)).continuousWithinAt
  have hr0 : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ ball p ε, 0 ≤ r z := fun z hz =>
    add_nonneg (mul_nonneg (sub_nonneg.2 hz.1.2) (norm_nonneg _))
      (mul_nonneg hz.1.1 (norm_nonneg _))
  refine ⟨ε, hε, fun z => (r z / ‖H z‖) • H z, ?_, fun v hv => ?_, fun t ht v hv => ?_⟩
  · rintro ⟨t, v⟩ hz
    rcases eq_or_ne v p with rfl | hvp
    · rw [ContinuousWithinAt, hp, smul_zero]
      refine squeeze_zero_norm' (eventually_nhdsWithin_of_forall fun z hz => ?_)
        (show Tendsto r _ (𝓝 0) by simpa [r] using (hr (t, v) hz).tendsto)
      rcases eq_or_ne (H z) 0 with h | h
      · simpa [h] using hr0 z hz
      · rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hr0 z hz) (norm_nonneg _)),
          div_mul_cancel₀ _ (norm_ne_zero_iff.2 h)]
    · have hc : ContinuousAt H (t, v) := hH.continuousAt
        ((isOpen_univ.prod (isOpen_ball.sdiff isClosed_singleton)).mem_nhds
          ⟨mem_univ t, hz.2, hvp⟩)
      exact ((hr (t, v) hz).div hc.norm.continuousWithinAt
        (norm_ne_zero_iff.2 (hHne t v ⟨hz.2, hvp⟩))).smul hc.continuousWithinAt
  · rcases eq_or_ne v p with rfl | hvp
    · simp [hp]
    · have h0 : H (0, v) = g v - g p := (hH0 ⟨v, hv, hvp⟩).trans (hφ' ⟨v, hv, hvp⟩)
      have h1 : H (1, v) = v - p := (hH1 ⟨v, hv, hvp⟩).trans (hχ' ⟨v, hv, hvp⟩)
      have hne := hHne 0 v ⟨hv, hvp⟩
      rw [h0] at hne
      constructor
      · simp [r, h0, norm_ne_zero_iff.2 hne]
      · simp [r, h1, norm_ne_zero_iff.2 (sub_ne_zero.2 hvp)]
  · refine ⟨fun h => ?_, fun hvp => by simp [hvp, hp]⟩
    by_contra hvp
    have hne := hHne t v ⟨hv, hvp⟩
    have hg0 : 0 < ‖g v - g p‖ := by
      rw [← hφ' ⟨v, hv, hvp⟩]
      exact norm_pos_iff.2 (φ' ⟨v, hv, hvp⟩).2
    have hv0 : 0 < ‖v - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hvp)
    have hpos : 0 < r (t, v) := by
      rcases ht.1.eq_or_lt with h' | h'
      · simpa [r, ← h'] using hg0
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht.2) hg0.le) (mul_pos h' hv0)
    exact smul_ne_zero (div_ne_zero hpos.ne' (norm_ne_zero_iff.2 hne)) hne h
