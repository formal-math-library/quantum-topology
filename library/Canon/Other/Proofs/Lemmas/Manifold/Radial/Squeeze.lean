import Canon.Other.Proofs.Lemmas.Manifold.OrientationAt

/-!
# Squeezing space into a ball, fixing a smaller one

Space is carried onto the open ball of radius `1 + ε` by a map along the rays that fixes the
closed unit ball pointwise; it preserves orientation.

## Main results

* `exists_isOpenEmbedding_squeeze`.
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff

namespace Canon

/-- For every `ε > 0` an orientation-preserving open embedding of space into the ball of radius
`1 + ε` fixes the closed unit ball. -/
theorem exists_isOpenEmbedding_squeeze {n : ℕ} [NeZero n] {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n), IsOpenEmbedding ρ ∧
      (∀ v, ‖v‖ ≤ 1 → ρ v = v) ∧ (∀ v, ‖ρ v‖ < 1 + ε) ∧
      IsTopologicallyOrientationPreserving (standardOrientation n) (standardOrientation n) ρ := by
  set c : ℝ → ℝ := fun r => (1 + ε - ε / max 1 r) / max 1 r
  set d : ℝ → ℝ := fun s => (ε / (1 + ε - max 1 s)) / max 1 s
  set ρ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun v => c ‖v‖ • v
  have hc1 : ∀ r, r ≤ 1 → c r = 1 := fun r hr => by simp [c, max_eq_left hr]
  have hfix : ∀ v, ‖v‖ ≤ 1 → ρ v = v := fun v hv => by simp [ρ, hc1 _ hv]
  have hcpos : ∀ r, 0 < c r := fun r => by
    have hm : (1 : ℝ) ≤ max 1 r := le_max_left _ _
    have : ε / max 1 r ≤ ε := div_le_self hε.le hm
    exact div_pos (by linarith) (by linarith)
  have hnorm : ∀ v, ‖ρ v‖ = c ‖v‖ * ‖v‖ := fun v => by
    rw [norm_smul, Real.norm_of_nonneg (hcpos _).le]
  have hbig : ∀ r, 1 ≤ r → c r * r = 1 + ε - ε / r := fun r hr => by
    simp only [c, max_eq_right hr]
    field_simp
  have hlt : ∀ v, ‖ρ v‖ < 1 + ε := fun v => by
    rw [hnorm]
    rcases le_total ‖v‖ 1 with h | h
    · rw [hc1 _ h]; linarith
    · rw [hbig _ h]
      linarith [div_pos hε (by linarith : (0 : ℝ) < ‖v‖)]
  have hcont : Continuous ρ := by
    have hm : Continuous fun v : EuclideanSpace ℝ (Fin n) => max 1 ‖v‖ :=
      continuous_const.max continuous_norm
    have hm0 : ∀ v : EuclideanSpace ℝ (Fin n), max 1 ‖v‖ ≠ 0 := fun v =>
      (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'
    exact (((continuous_const.sub (continuous_const.div hm hm0)).div hm hm0)).smul continuous_id
  have hinv : ∀ v, d ‖ρ v‖ • ρ v = v := fun v => by
    rcases le_total ‖v‖ 1 with h | h
    · rw [hfix v h]
      simp [d, max_eq_left h, hε.ne']
    · have hv0 : (0 : ℝ) < ‖v‖ := by linarith
      have hs : ‖ρ v‖ = 1 + ε - ε / ‖v‖ := (hnorm v).trans (hbig _ h)
      have h1 : 1 ≤ ‖ρ v‖ := by rw [hs]; linarith [div_le_self hε.le h]
      rw [show ρ v = c ‖v‖ • v from rfl, smul_smul, show c ‖v‖ • v = ρ v from rfl]
      simp only [d, max_eq_right h1]
      rw [hs, show c ‖v‖ = (1 + ε - ε / ‖v‖) / ‖v‖ by simp [c, max_eq_right h]]
      rw [show (1 + ε - (1 + ε - ε / ‖v‖)) = ε / ‖v‖ by ring]
      have h2 : (1 + ε - ε / ‖v‖) ≠ 0 := by rw [← hs]; linarith
      rw [div_div_cancel₀ hε.ne', div_mul_div_cancel₀ h2, div_self hv0.ne', one_smul]
  have hinv' : ∀ w : EuclideanSpace ℝ (Fin n), ‖w‖ < 1 + ε → ρ (d ‖w‖ • w) = w := fun w hw => by
    rcases le_total ‖w‖ 1 with h | h
    · rw [show d ‖w‖ = 1 by simp [d, max_eq_left h, hε.ne'], one_smul, hfix w h]
    · have hw0 : (0 : ℝ) < ‖w‖ := by linarith
      have hg : 0 < 1 + ε - ‖w‖ := by linarith
      have hd : d ‖w‖ * ‖w‖ = ε / (1 + ε - ‖w‖) := by
        simp only [d, max_eq_right h]
        field_simp
      have hdpos : 0 < d ‖w‖ := by
        simp only [d, max_eq_right h]
        positivity
      have hn : ‖d ‖w‖ • w‖ = ε / (1 + ε - ‖w‖) := by
        rw [norm_smul, Real.norm_of_nonneg hdpos.le, hd]
      have h1 : 1 ≤ ε / (1 + ε - ‖w‖) := (one_le_div hg).2 (by linarith)
      show c ‖d ‖w‖ • w‖ • d ‖w‖ • w = w
      rw [hn, smul_smul]
      simp only [c, d, max_eq_right h, max_eq_right h1]
      have hgpos : ε / (1 + ε - ‖w‖) ≠ 0 := (div_pos hε hg).ne'
      rw [div_div_cancel₀ hε.ne', sub_sub_cancel, div_mul_div_cancel₀ hgpos, div_self hw0.ne',
        one_smul]
  let e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
    { toFun := ρ
      invFun := fun w => d ‖w‖ • w
      source := univ
      target := ball 0 (1 + ε)
      map_source' := fun v _ => mem_ball_zero_iff.2 (hlt v)
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun v _ => hinv v
      right_inv' := fun w hw => hinv' w (mem_ball_zero_iff.1 hw)
      open_source := isOpen_univ
      open_target := isOpen_ball
      continuousOn_toFun := hcont.continuousOn
      continuousOn_invFun := by
        have hm : Continuous fun w : EuclideanSpace ℝ (Fin n) => max 1 ‖w‖ :=
          continuous_const.max continuous_norm
        refine (ContinuousOn.div (continuousOn_const.div
          (continuous_const.sub hm).continuousOn fun w hw => ?_) hm.continuousOn
          fun w _ => (lt_of_lt_of_le one_pos (le_max_left _ _)).ne').smul continuousOn_id
        have : max 1 ‖w‖ < 1 + ε := max_lt (by linarith) (mem_ball_zero_iff.1 hw)
        exact (sub_pos.2 this).ne' }
  have hemb : IsOpenEmbedding ρ :=
    e.isOpenEmbedding rfl
  refine ⟨ρ, hemb, hfix, hlt, isTopologicallyOrientationPreserving_of_at hcont
    hemb.injective (x := 0) ?_⟩
  refine IsTopologicallyOrientationPreservingAt.congr (f := id)
    (eventually_of_mem (closedBall_mem_nhds 0 one_pos) fun v hv => (hfix v
      (mem_closedBall_zero_iff.1 hv)).symm) ?_
  exact (isTopologicallyOrientationPreserving_of_mdifferentiable mdifferentiable_id
    (isOrientationPreserving_id _)).at 0

end Canon
