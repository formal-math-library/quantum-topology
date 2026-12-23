/-
Uniform nets of balls in spaces with charts of uniform size.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Uniform nets without volume comparison

Let length spaces `X i` have, at every point of the ball of radius `m` about a base point, a chart
of a radius `ρ m` that is Lipschitz with a uniform constant and whose image contains metric balls
of half the size.  Then the closed balls about the base points are uniformly totally bounded: one
covers the ball of radius `R + δ` by finitely many charts centred at a net of that of radius `R`.

## Main results

* `LimitSpace.exists_uniform_net`: a bounded number of small balls covers each ball.
* `LimitSpace.exists_uniform_net_mem`: the centres may be taken in a slightly larger ball.
-/

open Filter Set Metric
open scoped Topology

namespace LimitSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : ℕ → Type*} [∀ i, MetricSpace (X i)] {x : ∀ i, X i} {Φ : ∀ i, X i → E → X i} {ρ : ℕ → ℝ}
  (hρ : ∀ m, 0 < ρ m)
  (hcentre : ∀ m : ℕ, ∀ᶠ i in atTop, ∀ p ∈ ball (x i) m, Φ i p 0 = p)
  (hlip : ∀ m : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ p ∈ ball (x i) m, ∀ y ∈ ball (0 : E) (ρ m),
    ∀ y' ∈ ball (0 : E) (ρ m), dist (Φ i p y) (Φ i p y') ≤ C * ‖y - y'‖)
  (hinner : ∀ m : ℕ, ∀ᶠ i in atTop, ∀ p ∈ ball (x i) m, ∀ y s, 0 < s →
    closedBall y s ⊆ ball (0 : E) (ρ m) → ball (Φ i p y) (s / 2) ⊆ Φ i p '' closedBall y s)
  (hlength : ∀ i y R δ, 0 ≤ R → 0 < δ → dist y (x i) ≤ R + δ →
    ∃ z, dist z (x i) ≤ R ∧ dist z y < 2 * δ)

include hρ hcentre hlip hinner hlength in
/-- **Uniform nets.** For each radius and each `ε` a bounded number of balls of radius `ε`
eventually covers the closed ball. -/
theorem exists_uniform_net (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ᶠ i in atTop, ∃ c : Fin N → X i, closedBall (x i) R ⊆ ⋃ j, ball (c j) ε := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  set m := ⌈max R 0⌉₊ + 1 with hm
  have hRm : max R 0 + 1 ≤ (m : ℝ) := by
    rw [hm]; push_cast; linarith [Nat.le_ceil (max R 0)]
  set δ := min (ρ m / 16) (1 / 8) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith [hρ m]) (by norm_num)
  have hδρ : 16 * δ ≤ ρ m := by linarith [min_le_left (ρ m / 16) (1 / 8 : ℝ)]
  have hδ1 : δ ≤ 1 / 8 := min_le_right _ _
  obtain ⟨C, hC⟩ := hlip m
  have key : ∀ k : ℕ, (k : ℝ) * δ + δ ≤ m → ∀ ε > 0, ∃ N : ℕ, ∀ᶠ i in atTop,
      ∃ c : Fin N → X i, closedBall (x i) (k * δ) ⊆ ⋃ j, ball (c j) ε := by
    intro k
    induction k with
    | zero =>
      intro _ ε hε
      refine ⟨1, Eventually.of_forall fun i => ⟨fun _ => x i, fun y hy => mem_iUnion.2 ⟨0, ?_⟩⟩⟩
      rw [Nat.cast_zero, zero_mul, closedBall_zero] at hy
      rw [hy]
      exact mem_ball_self hε
    | succ k ih =>
      intro hk ε hε
      push_cast at hk
      obtain ⟨N, hN⟩ := ih (by linarith) δ hδ0
      set η := ε / (|C| + 1) with hη
      have hη0 : 0 < η := by positivity
      obtain ⟨t, htK, htf, htc⟩ := finite_cover_balls_of_compact
        (isCompact_closedBall (0 : E) (7 * δ)) hη0
      have := htf.fintype
      refine ⟨Fintype.card (Fin N × t), ?_⟩
      filter_upwards [hN, hC, hcentre m, hinner m] with i ⟨c, hc⟩ h1 h2 h3
      let u := (Fintype.equivFin (Fin N × t)).symm
      refine ⟨fun j => Φ i (c (u j).1) (u j).2.1, fun y hy => ?_⟩
      rw [mem_closedBall, Nat.cast_succ, add_mul, one_mul] at hy
      obtain ⟨z, hz, hzy⟩ := hlength i y _ δ (by positivity) hδ0 hy
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hc (mem_closedBall.2 hz))
      rw [mem_ball] at hj
      have hcm : c j ∈ ball (x i) m := by
        rw [mem_ball]
        linarith [dist_triangle_left (c j) (x i) z]
      have hsub : closedBall (0 : E) (7 * δ) ⊆ ball 0 (ρ m) :=
        closedBall_subset_ball (by linarith)
      have hyb : y ∈ ball (Φ i (c j) 0) (7 * δ / 2) := by
        rw [h2 _ hcm, mem_ball]
        linarith [dist_triangle_left y (c j) z]
      obtain ⟨v, hv, rfl⟩ := h3 _ hcm 0 _ (by linarith) hsub hyb
      obtain ⟨e, he, hve⟩ := mem_iUnion₂.1 (htc hv)
      refine mem_iUnion.2 ⟨u.symm (j, ⟨e, he⟩), ?_⟩
      simp only [Equiv.apply_symm_apply, mem_ball]
      refine (h1 _ hcm v (hsub hv) e (hsub (htK he))).trans_lt ?_
      rw [mem_ball, dist_eq_norm] at hve
      calc C * ‖v - e‖ ≤ (|C| + 1) * ‖v - e‖ :=
            mul_le_mul_of_nonneg_right ((le_abs_self C).trans (by linarith)) (norm_nonneg _)
        _ < (|C| + 1) * η := mul_lt_mul_of_pos_left hve (by positivity)
        _ = ε := mul_div_cancel₀ _ (by positivity)
  obtain ⟨N, hN⟩ := key ⌈max R 0 / δ⌉₊ (by
    have := (Nat.ceil_lt_add_one (div_nonneg (le_max_right R 0) hδ0.le)).le
    have h' := mul_le_mul_of_nonneg_right this hδ0.le
    rw [add_mul, div_mul_cancel₀ _ hδ0.ne', one_mul] at h'
    linarith) ε hε
  refine ⟨N, hN.mono fun i ⟨c, hc⟩ => ⟨c, (closedBall_subset_closedBall ?_).trans hc⟩⟩
  have h' := mul_le_mul_of_nonneg_right (Nat.le_ceil (max R 0 / δ)) hδ0.le
  rw [div_mul_cancel₀ _ hδ0.ne'] at h'
  linarith [le_max_left R 0]

include hρ hcentre hlip hinner hlength in
/-- The centres of a uniform net may be taken in the ball of radius `R + ε`. -/
theorem exists_uniform_net_mem (R : ℝ) (hR : 0 ≤ R) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ᶠ i in atTop, ∃ c : Fin N → X i,
      (∀ j, c j ∈ ball (x i) (R + ε)) ∧ closedBall (x i) R ⊆ ⋃ j, ball (c j) ε := by
  classical
  obtain ⟨N, hN⟩ := exists_uniform_net hρ hcentre hlip hinner hlength R hε
  refine ⟨N, hN.mono fun i ⟨c, hc⟩ => ⟨fun j =>
    if c j ∈ ball (x i) (R + ε) then c j else x i, fun j => ?_, fun y hy => ?_⟩⟩
  · dsimp only
    split_ifs with h
    · exact h
    · exact mem_ball_self (by linarith)
  · obtain ⟨j, hj⟩ := mem_iUnion.1 (hc hy)
    have hcj : c j ∈ ball (x i) (R + ε) := by
      rw [mem_ball] at hj ⊢
      rw [mem_closedBall] at hy
      linarith [dist_triangle_left (c j) (x i) y]
    exact mem_iUnion.2 ⟨j, by simpa only [if_pos hcj] using hj⟩

end LimitSpace
