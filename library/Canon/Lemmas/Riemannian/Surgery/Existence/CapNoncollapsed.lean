/-
Non-collapsing of the limits of caps followed forwards.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LocalControl.Slice
import Canon.Lemmas.Riemannian.Surgery.Compactness.CoordinateLimit
import Canon.Lemmas.Riemannian.Surgery.Existence.CapChart
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.LimitKappa
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.AllTimes
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.CapDerivBounds

/-!
# Non-collapsing of limits of caps

* `Riemannian.Surgery.History.exists_isSlice_forallBack`: a slice that sees the conditions along
  trajectories also at the earliest time.
* `Riemannian.Surgery.History.isNoncollapsedBelow_of_caps_forallBack`: a standard solution that is
  the limit of caps followed forwards is non-collapsed below every scale, if the histories are so
  at bounded distance from the trajectory of one point in the unit ball of each cap.

Route: at each time the chart of a cap goes through a slice into a stage, and the rescaled metrics
there make the slice of the limit, which is complete, a pointed limit.
-/

open scoped Manifold ContDiff Topology ENNReal
open Bundle Set Filter MeasureTheory

noncomputable section

set_option maxSynthPendingDepth 3

namespace Riemannian.Surgery.History

open Coord (Space Form)

universe u

variable {P : SurgeryParams}

/-- At each time since `s` the points that exist back to `s` have a slice in which every condition
along their trajectories back to `s` holds at that time, the time `s` itself included. -/
theorem exists_isSlice_forallBack :
    ∀ {S : Stage.{u}} {H : History S} {U : Set S.space.carrier} {s t : ℝ}, H.IsBubblingOff P →
      0 ≤ s → t ∈ Icc s S.finish → (∀ x ∈ U, H.IsUnscathed s x) →
      ∃ (A : Stage.{u}) (Φ : OpenPartialHomeomorph S.space.carrier A.space.carrier),
        H.IsSlice U s t A Φ ∧
          ∀ (q : ∀ S : Stage.{u}, ℝ → S.space.carrier → Prop), ∀ x ∈ U,
            H.ForallBack q s x → q A t (Φ x)
  | S, .start _, U, s, t, hH, hs, ht, _ => ⟨S, _,
      isSlice_refl U ⟨hH.1.trans_le (hs.trans ht.1), ht.2⟩ fun h => (hH.1.trans_le hs).trans_lt h,
      fun q x _ hq => hq t ⟨max_le ht.1 (hH.1.trans_le (hs.trans ht.1)), ht.2⟩⟩
  | _, .surgery (A := A₀) H B old, U, s, t, hH, hs, ht, hU => by
    by_cases hB : B.start ≤ s ∨ B.start < t
    · have hBt : B.start ≤ t := hB.elim (fun h => h.trans ht.1) le_of_lt
      exact ⟨B, _, isSlice_refl U ⟨hBt, ht.2⟩ fun h => hB.elim (fun h' => h'.trans_lt h) id,
        fun q x _ hq => hq.1 t ⟨max_le ht.1 hBt, ht.2⟩⟩
    · rw [not_or, not_le, not_lt] at hB
      have hmem : ∀ x ∈ U, x ∈ old.source ∧ H.IsUnscathed s (old x) := fun x hx =>
        (hU x hx).resolve_left hB.1.not_ge
      obtain ⟨A, Φ, hA, hq⟩ := exists_isSlice_forallBack (U := old '' U) hH.1 hs
        ⟨ht.1, hB.2.trans hH.2.1.time_eq.le⟩
        (by rintro _ ⟨x, hx, rfl⟩; exact (hmem x hx).2)
      exact ⟨A, _, hA.comp_surgery hH.2.1 (fun x hx => (hmem x hx).1) hB.2, fun q x hx hq' =>
        hq q _ ⟨x, hx, rfl⟩ (hq'.2 hB.1 (hmem x hx).1)⟩

variable {P : ℕ → SurgeryParams} {S : ℕ → Stage.{u}} {H : ∀ k, History (S k)} {κ T : ℝ}
  {ι : ∀ k, Space 3 → (S k).space.carrier} {s δ Q R : ℕ → ℝ} {G : ℝ → Space 3 → Form 3}

/-- **Limits of caps are non-collapsed.** Let charts of caps made at the times `s k`, of scales
`Q k`, on exhausting balls, tend to a standard solution, and in each let balls at bounded distance
and scale from the trajectory of some point of the unit ball be `κ`-non-collapsed.  Then the
standard solution is `κ`-non-collapsed below every scale. -/
theorem isNoncollapsedBelow_of_caps_forallBack (hbo : ∀ k, (H k).IsBubblingOff (P k))
    (hnc : ∀ A : ℝ, 0 < A → ∀ᶠ k in atTop, ∃ y ∈ Metric.closedBall (0 : Space 3) 1,
      (H k).ForallBack (fun S t z => ∀ z₁ ∈ Riemannian.ball (S.metric t) z (A / √(Q k)),
        ∀ r₁, 0 < r₁ → r₁ * √(Q k) ≤ A → S.IsNoncollapsedAt κ t z₁ r₁) (s k) (ι k y))
    (hs : ∀ k, 0 ≤ s k) (hQ : ∀ k, 0 < Q k) (hR : Tendsto R atTop atTop)
    (hι : ∀ k, (H k).IsCapChart (s k) (δ k) (Q k) (R k) (ι k)) (hG : IsStandardSolution G T)
    (hlife : ∀ τ ∈ Ioo 0 T, ∀ᶠ k in atTop, s k + τ / Q k ≤ (S k).finish)
    (hlim : ∀ τ ∈ Ioo 0 T, ∀ K, IsCompact K → ∀ l,
      TendstoUniformlyOn (fun k (p : ℝ × Space 3) => iteratedFDeriv ℝ l
          (fun z => Q k • (H k).family (ι k) (s k + p.1 / Q k) z) p.2)
        (fun p => iteratedFDeriv ℝ l (G p.1) p.2) atTop (Icc 0 τ ×ˢ K))
    (ρ' : ℝ) : IsStandardSolution.IsNoncollapsedBelow κ ρ' G T := by
  intro t ht g hg x r hr _ hb
  obtain ⟨τ, hτ, htτ⟩ : ∃ τ ∈ Ioo 0 T, t < τ :=
    ⟨(t + T) / 2, ⟨by linarith [ht.1, ht.2], by linarith [ht.2]⟩, by linarith [ht.2]⟩
  obtain ⟨K₀, hK₀⟩ := hG.bounded t ht.2 0
  obtain ⟨Λ, hΛ, hexh⟩ := IsStandardSolution.exists_exhaustion K₀ t
  have hc : IsComplete g := IsStandardSolution.isComplete_of_inner_eq hg hΛ fun y v =>
    hexh G T hG ht.2 hK₀ t (right_mem_Icc.2 ht.1) y v
  set u : ℕ → ℝ := fun k => s k + t / Q k with hu
  have hsu : ∀ k, s k ≤ u k := fun k => le_add_of_nonneg_right (div_nonneg ht.1 (hQ k).le)
  have hlife' : ∀ᶠ k in atTop, u k ≤ (S k).finish :=
    (hlife τ hτ).mono fun k hk => le_trans
      (add_le_add le_rfl (div_le_div_of_nonneg_right htτ.le (hQ k).le)) hk
  set U : ∀ k, Set (S k).space.carrier := fun k => ι k '' Metric.ball 0 (R k)
  have hsl : ∀ k, ∃ (A : Stage.{u}) (Φ : OpenPartialHomeomorph (S k).space.carrier A.space.carrier),
      u k ≤ (S k).finish → (H k).IsSlice (U k) (s k) (u k) A Φ ∧
        ∀ (q : ∀ S : Stage.{u}, ℝ → S.space.carrier → Prop), ∀ z ∈ U k,
          (H k).ForallBack q (s k) z → q A (u k) (Φ z) := fun k => by
    by_cases h : u k ≤ (S k).finish
    · obtain ⟨A, Φ, hA⟩ := exists_isSlice_forallBack (hbo k) (hs k) (U := U k) ⟨hsu k, h⟩
        (by rintro _ ⟨y, hy, rfl⟩; exact (hι k).unscathed y hy)
      exact ⟨A, Φ, fun _ => hA⟩
    · exact ⟨S k, .refl _, fun h' => absurd h' h⟩
  choose A Φ hA using hsl
  set F : ∀ k, Space 3 → (A k).space.carrier := fun k => Φ k ∘ ι k with hF
  set gk := fun k => scaleMetric ((A k).metric (u k)) (Q k) with hgk
  have hev : ∀ ρ : ℝ, ∀ᶠ k in atTop,
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ (F k) (Metric.ball 0 ρ) ∧ InjOn (F k) (Metric.ball 0 ρ) ∧
      (∀ y ∈ Metric.ball (0 : Space 3) ρ, Function.Injective (mfderiv (𝓡 3) (𝓡 3) (F k) y)) ∧
      ∀ y ∈ Metric.ball (0 : Space 3) ρ,
        Q k • (H k).family (ι k) (u k) y = pullback (gk k) (F k) y := fun ρ => by
    filter_upwards [hlife', hR.eventually_ge_atTop ρ] with k hk hρ
    have hsub := Metric.ball_subset_ball (x := (0 : Space 3)) hρ
    have hmaps : MapsTo (ι k) (Metric.ball 0 (R k)) (U k) := mapsTo_image _ _
    obtain ⟨hc1, hc2, hc3⟩ := (hA k hk).1.contMDiffOn_comp Metric.isOpen_ball
      (hι k).contMDiffOn (hι k).injective_mfderiv hmaps
    refine ⟨hc1.mono hsub, fun y hy z hz he => (hι k).injOn (hsub hy) (hsub hz)
      ((Φ k).injOn ((hA k hk).1.subset_source (hmaps (hsub hy)))
        ((hA k hk).1.subset_source (hmaps (hsub hz))) he), fun y hy => hc2 y (hsub hy),
      fun y hy => ?_⟩
    rw [hc3 y (hsub hy)]
    ext v w
    show Q k * ((A k).metric (u k)).inner (F k y) _ _ = (gk k).inner (F k y) _ _
    exact (scaleMetric_inner (hQ k) _ _ _).symm
  have hGt : ContDiff ℝ ∞ (G t) := contDiffOn_univ.1 (hG.isFlowOn.isMetricOn t).contDiffOn
  have hnear : ∀ y, SmoothConvergence.TendstoNear atTop (fun k => pullback (gk k) (F k)) (G t) y :=
    tendstoNear_of_exhausting hGt
      (fun ρ => (hev ρ).mono fun k hk =>
        isMetricOn_pullback_of_injective_mfderiv (gk k) Metric.isOpen_ball hk.1 hk.2.2.1)
      fun K hK l => by
        obtain ⟨ρ, hρ⟩ := hK.isBounded.subset_ball 0
        have h := ((hlim τ hτ K hK l).comp (fun z : Space 3 => (t, z))).mono
          (s' := K) fun z hz => ⟨⟨ht.1, htτ.le⟩, hz⟩
        refine h.congr ((hev ρ).mono fun k hk z hz => ?_)
        exact ((eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds (hρ hz))
          hk.2.2.2).iteratedFDeriv ℝ l).eq_of_nhds
  have hPL : IsPointedLimit atTop gk (fun k => F k 0) g 0 F :=
    IsPointedLimit.of_coordinates (fun ρ => (hev ρ).mono fun k hk => ⟨hk.1, hk.2.1, hk.2.2.1⟩)
      hnear hg hc
  let _ : ∀ k, MeasurableSpace (A k).space.carrier := fun _ => borel _
  have : ∀ k, BorelSpace (A k).space.carrier := fun _ => ⟨rfl⟩
  refine hPL.noncollapsed_of_isComplete hc (fun D => ?_) x hr hb
  obtain ⟨W, hW⟩ : ∃ W : ℕ, Metric.closedBall (0 : Space 3) 1 ⊆ Riemannian.ball g 0 W :=
    (isCompact_closedBall (0 : Space 3) 1).elim_directed_cover (fun m : ℕ => Riemannian.ball g 0 m)
      (fun m => Riemannian.isOpen_ball g 0 m) (fun y _ => by
        obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt (riemannianEDist_ne_top_of_preconnected g 0 y)
        exact mem_iUnion.2 ⟨m, show _ < ENNReal.ofReal m by rwa [ENNReal.ofReal_natCast]⟩)
      (directed_of_isDirected_le fun a b h => ball_subset_ball (by exact_mod_cast h))
  obtain ⟨K, hK, hWK⟩ := hc.exists_isCompact_ball_subset 0 W
  obtain ⟨O, -, hKO, hOc, hΨ⟩ := hPL.eventually_exists_openPartialHomeomorph hK
  obtain ⟨B, hB, hDB, hrB⟩ : ∃ B > (0 : ℝ), max D 0 + 2 * W ≤ B ∧ r ≤ B :=
    ⟨max (max (max D 0 + 2 * W) r) 1, by positivity, by simp, by simp⟩
  filter_upwards [hnc B hB, hΨ, hPL.eventually_abs_comapForm_sub_le hOc one_pos, hlife',
    hR.eventually_gt_atTop 1] with k ⟨y, hy, hk⟩ ⟨Ψ, hΨs, hΨF, hΨc⟩ hcl hk' hR1
    z hz σ hσ hσr hcurv
  have hyU : ι k y ∈ U k := ⟨y, Metric.closedBall_subset_ball hR1 hy, rfl⟩
  have hq := (hA k hk').2 _ _ hyU hk
  have hsQ := Real.sqrt_pos.2 (hQ k)
  have hd0 := riemannianEDist_map_le (g := g) (h := gk k) (Φ := Ψ) (p := (0 : Space 3))
    (R := ENNReal.ofReal W) (q := y) hΨc zero_le_two (fun x hx v => by
      have h0 : (0 : ℝ) ≤ g.inner x v v := by
        rcases eq_or_ne v 0 with rfl | hv
        · simp
        · exact (g.pos x v hv).le
      rw [hΨF]
      show comapForm (F k) (gk k) x v v ≤ 2 ^ 2 * g.inner x v v
      linarith [(abs_le.1 (hcl x (subset_closure (hΨs ▸ hx)) v)).2])
    (fun x hx => hΨs ▸ hKO (hWK hx)) (hW hy)
  rw [hΨF] at hd0
  have hfar : z ∈ Riemannian.ball (gk k) (F k y) B := by
    show _ < ENNReal.ofReal B
    let _ : RiemannianBundle (fun x : (A k).space.carrier => TangentSpace (𝓡 3) x) :=
      ⟨(gk k).toRiemannianMetric⟩
    refine lt_of_le_of_lt (Manifold.riemannianEDist_triangle (y := F k 0)) ?_
    rw [Manifold.riemannianEDist_comm]
    have hd := hd0.trans (mul_le_mul_right (le_of_lt (hW hy)) _)
    refine lt_of_lt_of_le (ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hd) hd hz) ?_
    rw [← ENNReal.ofReal_mul zero_le_two]
    refine (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (le_max_left D 0))).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (le_max_right D 0)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  rw [hgk, ball_scaleMetric_eq _ (hQ k)] at hfar
  exact (hq z hfar (σ / √(Q k)) (div_pos hσ hsQ)
    (by rw [div_mul_cancel₀ _ hsQ.ne']; exact hσr.trans hrB)).scaleMetric (hQ k) hcurv

end Riemannian.Surgery.History

end
