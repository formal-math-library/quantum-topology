import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.BlockArcsPlace
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.PictureGauge

/-!
# Round the middle of an arc everything is a point of the model

An arc stays near the centre of its block and enters a leg only inside its cylinder, short of the
end, so all points round it are points of the model.

## Main results

* `Canon.ChainMail.eventually_isModelPoint_coreArc`
-/

open Set Real Filter
open scoped Topology

noncomputable section

namespace Canon.ChainMail

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Where the conditions on a point of the model hold strictly they hold nearby. -/
theorem eventually_isModelPoint {q : EuclideanSpace ℝ (Fin 3)} (h : |q 0| + |q 1| < 3)
    (hk : ∀ k, q ∈ legRegion k →
      (axisCoord k q).1 < 2 ∧ |(axisCoord k q).2.1| < 1 / 8 ∧ |(axisCoord k q).2.2| < 1 / 8) :
    ∀ᶠ q' in 𝓝 q, IsModelPoint q' := by
  have h₁ : ∀ᶠ q' in 𝓝 q, |q' 0| + |q' 1| < 3 :=
    (show Continuous fun q' : E3 => |q' 0| + |q' 1| by fun_prop).continuousAt.eventually_lt
      continuousAt_const h
  have h₂ : ∀ k, ∀ᶠ q' in 𝓝 q, q' ∈ legRegion k →
      (axisCoord k q').1 ≤ 2 ∧ |(axisCoord k q').2.1| < 1 / 8 ∧
        |(axisCoord k q').2.2| < 1 / 8 := fun k => by
    have hc := continuous_axisCoord k
    by_cases hq : q ∈ legRegion k
    · obtain ⟨a, b, c⟩ := hk k hq
      filter_upwards [hc.fst.continuousAt.eventually_lt continuousAt_const a,
        hc.snd.fst.abs.continuousAt.eventually_lt continuousAt_const b,
        hc.snd.snd.abs.continuousAt.eventually_lt continuousAt_const c] with q' a b c _
      exact ⟨a.le, b, c⟩
    · filter_upwards [(isClosed_legRegion k).isOpen_compl.mem_nhds hq] with q' h' h''
      exact absurd h'' h'
  filter_upwards [h₁, eventually_all.2 h₂] with q' a b
  exact ⟨a.le, b⟩

/-- A point on the cylinder of a leg short of its end is inside the model. -/
theorem eventually_isModelPoint_axisPoint (k : Fin 4) {s : ℝ} {p : ℝ × ℝ}
    (hp : planeLength p = 1 / 16) (h₀ : 0 ≤ s) (h₁ : s < 2) :
    ∀ᶠ q in 𝓝 (axisPoint k s p.1 p.2), IsModelPoint q := by
  obtain ⟨hu, hv⟩ := abs_le_of_planeLength hp
  obtain ⟨u0, u1⟩ := abs_le.1 hu
  refine eventually_isModelPoint ?_ fun j hj => ?_
  · have := abs_of_nonneg h₀
    fin_cases k <;> simp [axisPoint, axisDirection, this] <;> linarith
  · rcases axisCoord_axisPoint_sq k j s p.1 p.2 with ⟨-, rfl⟩ | e | e
    · rw [axisCoord_axisPoint]
      exact ⟨h₁, hu.trans_lt (by norm_num), hv.trans_lt (by norm_num)⟩
    · linarith [hj.1]
    · nlinarith [hj.1, mul_le_mul hu hu (abs_nonneg _) (by norm_num), sq_abs p.1]

/-- On the surface of height `1/2` a point is within `1/2` of the centre or within `1/16` of an
axis of legs. -/
theorem near_axis_or_centre {q : EuclideanSpace ℝ (Fin 3)} (hq : blockGauge q = 1 / 2) :
    |q 0| ≤ 1 / 16 ∧ |q 2| ≤ 1 / 16 ∨ |q 1| ≤ 1 / 16 ∧ |q 2| ≤ 1 / 16 ∨ ‖q‖ ≤ 1 / 2 := by
  have hn : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  obtain ⟨hne, h₁, h₀⟩ := off_axes_of_blockGauge_pos (x := q) (by linarith)
  have small : ∀ a : Fin 3, a = 0 ∨ a = 1 → ∀ b : Fin 3,
      0 < q b ^ 2 + q 2 ^ 2 → q b ^ 2 + q 2 ^ 2 + q a ^ 2 = ‖q‖ ^ 2 →
      8 * √(q b ^ 2 + q 2 ^ 2) ≤ ‖q‖ → |q b| ≤ 1 / 16 ∧ |q 2| ≤ 1 / 16 := by
    intro a ha b hb e hle
    have hsq := sq_sqrt (hb.le)
    have := eight_mul_le_blockGauge ha (sqrt_pos.2 hb) (by rw [hsq]; exact e) hle
    rw [hq] at this
    exact ⟨(abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg (q 2)))).trans (by linarith),
      (abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg (q b)))).trans (by linarith)⟩
  rcases le_or_gt (8 * √(q 1 ^ 2 + q 2 ^ 2)) ‖q‖ with hA | hA
  · exact .inr (.inl (small 0 (.inl rfl) 1 h₁ (by linarith) hA))
  rcases le_or_gt (8 * √(q 0 ^ 2 + q 2 ^ 2)) ‖q‖ with hB | hB
  · exact .inl (small 1 (.inr rfl) 0 h₀ (by linarith) hB)
  refine .inr (.inr ?_)
  have hn0 : 0 < ‖q‖ := norm_pos_iff.2 hne
  have zero : ∀ a : Fin 3, ‖q‖ < 8 * √(q a ^ 2 + q 2 ^ 2) →
      legBulge ((q a ^ 2 + q 2 ^ 2) / ‖q‖ ^ 2) = 0 := fun a h => by
    rw [legBulge, legShare, sqrt_div' _ (sq_nonneg _), sqrt_sq hn0.le,
      smoothTransition.one_of_one_le, sub_self, zero_mul]
    rw [one_le_div (by norm_num), le_sub_iff_add_le, le_div_iff₀ hn0]
    linarith
  rw [blockGauge, blockShape, zero 1 hA, zero 0 hB] at hq
  linarith

/-- **Round the middle of an arc everything is a point of the model.** -/
theorem eventually_isModelPoint_coreArc (b : Bool) (n : Fin 6) {τ : ℝ}
    (h : τ ∈ Ioo (3 / 16 : ℝ) (13 / 16)) : ∀ᶠ q in 𝓝 (coreArc b n τ), IsModelPoint q := by
  rcases lt_or_ge τ (1 / 4) with h₁ | h₁
  · obtain ⟨p, hp, e⟩ := coreArc_near_start b n (τ := τ) (by linarith)
    exact e ▸ eventually_isModelPoint_axisPoint _ hp (by linarith) (by linarith [h.1])
  rcases lt_or_ge (3 / 4 : ℝ) τ with h₂ | h₂
  · obtain ⟨p, hp, e⟩ := coreArc_near_finish b n (τ := τ) (by linarith)
    exact e ▸ eventually_isModelPoint_axisPoint _ hp (by linarith) (by linarith [h.2])
  have hcore := coreArc_mem_coreRegion b n ⟨h₁, h₂⟩
  have hq := blockGauge_coreArc b n τ
  set q := coreArc b n τ
  have hleg : ∀ k, q ∈ legRegion k → (axisCoord k q).1 ≤ 1 ∧
      |(axisCoord k q).2.1| ≤ 1 / 16 ∧ |(axisCoord k q).2.2| ≤ 1 / 16 := fun k hk => by
    have e := blockGauge_axisPoint k hk.1 hk.2.1 hk.2.2
      (.inl (by rw [axisPoint_axisCoord, hq]; norm_num))
    rw [axisPoint_axisCoord, hq, discGauge] at e
    have hu := abs_le_sqrt (show (axisCoord k q).2.1 ^ 2 ≤
      (axisCoord k q).2.1 ^ 2 + (axisCoord k q).2.2 ^ 2
        by nlinarith [sq_nonneg (axisCoord k q).2.2])
    have hv := abs_le_sqrt (show (axisCoord k q).2.2 ^ 2 ≤
      (axisCoord k q).2.1 ^ 2 + (axisCoord k q).2.2 ^ 2
        by nlinarith [sq_nonneg (axisCoord k q).2.1])
    refine ⟨?_, by linarith, by linarith⟩
    rcases hcore k with h' | h' | h' <;> linarith
  refine eventually_isModelPoint ?_ fun k hk => ?_
  · have hax : ∀ k : Fin 4, |(axisCoord k q).2.1| ≤ 1 / 16 → |(axisCoord k q).2.2| ≤ 1 / 16 →
        (axisCoord k q).1 ≤ 1 := fun k hu hv => by
      by_contra! hs
      exact hs.not_ge (hleg k ⟨hs.le, by linarith, by linarith⟩).1
    rcases near_axis_or_centre hq with ⟨ha, hz⟩ | ⟨ha, hz⟩ | hn
    · have h0 := hax 0 (by simpa [axisCoord, axisDirection] using ha)
        (by simpa [axisCoord] using hz)
      have h2 := hax 2 (by simpa [axisCoord, axisDirection] using ha)
        (by simpa [axisCoord] using hz)
      simp [axisCoord, axisDirection] at h0 h2
      have := abs_le.2 (show -1 ≤ q 1 ∧ q 1 ≤ 1 from ⟨by linarith, by linarith⟩)
      linarith
    · have h1 := hax 1 (by simpa [axisCoord, axisDirection] using ha)
        (by simpa [axisCoord] using hz)
      have h3 := hax 3 (by simpa [axisCoord, axisDirection] using ha)
        (by simpa [axisCoord] using hz)
      simp [axisCoord, axisDirection] at h1 h3
      have := abs_le.2 (show -1 ≤ q 0 ∧ q 0 ≤ 1 from ⟨by linarith, by linarith⟩)
      linarith
    · have a : |q 0| ≤ ‖q‖ := by simpa using PiLp.norm_apply_le q 0
      have c : |q 1| ≤ ‖q‖ := by simpa using PiLp.norm_apply_le q 1
      linarith
  · obtain ⟨a, c, d⟩ := hleg k hk
    exact ⟨by linarith, by linarith, by linarith⟩

end Canon.ChainMail

end
