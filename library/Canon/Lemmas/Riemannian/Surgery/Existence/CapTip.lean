/-
Caps of bounded age are not cut by surgeries.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LocalControl.YoungCap
import Canon.Lemmas.Riemannian.Surgery.Existence.CapTrajectory
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.TipRicci

/-!
# Caps of bounded age are not cut

Along caps of vanishing quality, made at times `s` at scales `Q` with `Q (1 + s)` unbounded, with
bounded scalar curvature up to a bounded age, the Ricci curvature at the tip stays positive, while
at a point where a surgery cuts a chart of moderate size the tip would lie in a neck. So such charts
are eventually kept or removed as a whole by a surgery at the present time.

* `Riemannian.Surgery.History.eventually_mapsTo_target_of_caps`: the survival.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter

noncomputable section

set_option maxSynthPendingDepth 5

namespace Riemannian

open Coord (Space Form)

namespace Surgery.History

universe u

/-- **Caps of bounded age are not cut.** Charts of radii `R k → ∞`, `δ k R k → 0`, of caps of
quality `δ k → 0`, age at most `θ / Q k` and scale `Q k`, with `Q k (1 + s k) → ∞` and
`2 Q k ≥ (h k)⁻²`, on which the scalar curvature is at most a multiple of `Q k` since their making,
are eventually not cut by surgeries at the present time: if one point is kept, all are. -/
theorem eventually_mapsTo_target_of_caps {P : ℕ → SurgeryParams} {A B : ℕ → Stage.{u}}
    {H : ∀ k, History (A k)}
    {old : ∀ k, OpenPartialHomeomorph (B k).space.carrier (A k).space.carrier}
    (hbo : ∀ k, (H k).IsBubblingOff (P k)) (hsurg : ∀ k, IsSurgery (P k) (A k) (B k) (old k))
    (hδ0 : ∀ k, 0 < (P k).δ) (hδ : Tendsto (fun k => (P k).δ) atTop (𝓝 0))
    {ι : ∀ k, Space 3 → (A k).space.carrier} {s Q R : ℕ → ℝ} {θ q : ℝ}
    (hQh : ∀ k, ((P k).h ^ 2)⁻¹ ≤ 2 * Q k)
    (hQ : Tendsto (fun k => Q k * (1 + s k)) atTop atTop)
    (hR : Tendsto R atTop atTop) (hRδ : Tendsto (fun k => R k * (P k).δ) atTop (𝓝 0))
    (hs0 : ∀ k, 0 ≤ s k) (hsA : ∀ k, s k < (A k).finish)
    (hθ : ∀ k, ((A k).finish - s k) * Q k ≤ θ) (hQ0 : ∀ k, 0 < Q k)
    (hι : ∀ k, (H k).IsCapChart (s k) (P k).δ (Q k) (R k) (ι k))
    (hb : ∀ k, ∀ y ∈ Metric.ball (0 : Space 3) (R k), ∀ u ∈ Icc (s k) (A k).finish,
      (H k).scalBack u (ι k y) ≤ q * Q k) :
    ∀ᶠ k in atTop, (∃ y ∈ Metric.ball (0 : Space 3) (R k), ι k y ∈ (old k).target) →
      MapsTo (ι k) (Metric.ball 0 (R k)) (old k).target := by
  set G : ℕ → ℝ → Space 3 → Form 3 := fun k => (H k).capFlow (s k) (Q k) (ι k) with hG
  set τ : ℕ → ℝ := fun k => ((A k).finish - s k) * Q k
  have hτ0 : ∀ k, 0 < τ k := fun k => mul_pos (sub_pos.2 (hsA k)) (hQ0 k)
  have hflow : ∀ r : ℝ, ∀ᶠ k in atTop,
      Coord.IsFlowOn (G k) (Icc 0 (τ k)) (Metric.ball 0 r) := fun r =>
    (hR.eventually_ge_atTop r).mono fun k hk =>
      ((hι k).mono hk).isFlowOn_capFlow (hbo k) (hQ0 k)
  have hinit := fun K (hK : IsCompact K) l =>
    tendstoUniformlyOn_of_close_capCoord hδ0 hδ hR
      (fun r => (hflow r).mono fun k hk => (hk.isMetricOn 0).contDiffOn)
      (fun k j hj x hx => by
        simp only [hG, capFlow_zero]
        exact (hι k).close j hj x hx) hK l
  have hp := isPinchedScaled_capFlow hbo hR hs0 hQ0 hι (B := q) fun k t ht y hy => by
    rw [((hbo k).curvature_family Metric.isOpen_ball (hι k).contMDiffOn (hι k).injective_mfderiv
      (hι k).unscathed ht hy).1]
    exact hb k y hy t ht
  obtain ⟨c, hc, hev⟩ := hp.exists_pos_mul_le_ricci_tip (θ := θ) (fun k => ⟨hτ0 k, hθ k⟩) hflow
    hinit hQ
  obtain ⟨δF, hδF, hfrontier⟩ := exists_mapsTo_target_of_ricci_le.{u} hc
  -- the metrics are bounded by a multiple of the flat one
  obtain ⟨Λ, hΛ, hle⟩ := exists_family_le.{u} q θ
  have hsmall : ∀ᶠ k in atTop, (2 * Λ * R k + 1) * (P k).δ < 1 := by
    have h := (hRδ.const_mul (2 * Λ)).add hδ
    rw [mul_zero, add_zero] at h
    filter_upwards [h.eventually (gt_mem_nhds one_pos)] with k hk
    linarith
  filter_upwards [hev, hsmall, hδ.eventually (ge_mem_nhds (lt_min hδF one_pos)),
    hR.eventually_ge_atTop 1, hQ.eventually_ge_atTop 1] with k hk hks hkδ hkR hkQ hmeet
  rw [le_min_iff] at hkδ
  have hlast : G k (τ k) = fun z => Q k • pullback ((A k).metric (A k).finish) (ι k) z :=
    capFlow_last (H k) (hsA k).le (hQ0 k).ne' (ι k)
  have hpb := isMetricOn_pullback_of_injective_mfderiv ((A k).metric (A k).finish)
    Metric.isOpen_ball (hι k).contMDiffOn (hι k).injective_mfderiv
  refine hfrontier (hδ0 k) hkδ.1 (hsurg k) (r := R k) (Λ := Λ) (hQ0 k) (hQh k) hΛ hks
    (hι k).contMDiffOn (fun y hy v => ?_) (fun v => ?_) hmeet
  · have h := hle (hδ0 k) hkδ.2 (hbo k) (hι k) (hQ0 k) (hs0 k) hkQ (A k).finish
      ⟨(hsA k).le, le_rfl⟩ (hθ k) y hy (hb k y hy) v
    rwa [family_eq_of_start_le (A k).start_lt_finish.le] at h
  · have h0 : (0 : Space 3) ∈ Metric.ball (0 : Space 3) (R k) :=
      Metric.mem_ball_self (one_pos.trans_le hkR)
    let L : Space 3 →L[ℝ] Space 3 := mfderiv (𝓡 3) (𝓡 3) (ι k) 0
    obtain ⟨w, hw⟩ : ∃ w : Space 3, L w = v :=
      LinearMap.surjective_of_injective (f := L.toLinearMap) ((hι k).injective_mfderiv 0 h0) v
    have h : c * G k (τ k) 0 w w ≤ ricci (G k (τ k)) 0 w w := hk w
    rw [hlast, Neck.ricci_smul hpb (hQ0 k) h0, ricci_pullback_of_contMDiffOn _ Metric.isOpen_ball
      (hι k).contMDiffOn (hι k).injective_mfderiv h0] at h
    rw [← hw, mul_assoc]
    exact h

end Surgery.History

end Riemannian
