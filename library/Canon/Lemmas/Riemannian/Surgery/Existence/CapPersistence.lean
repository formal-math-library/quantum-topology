/-
Caps persist up to every age below one.
-/
import Canon.Lemmas.Riemannian.Surgery.Existence.CapNoncollapsed
import Canon.Lemmas.Riemannian.Surgery.Existence.CapTip
import Canon.Lemmas.Riemannian.Surgery.Existence.CapTrajectory
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.CapContinuation

/-!
# Caps persist

Let caps of vanishing quality have made points `w k` at the times `s k` at scales `Q k`, with
`Q k (1 + s k) → ∞`. If near the trajectories of these points, at distances `A / √(Q k)` for each
`A`, eventually `|ΔR + 2|Ric|²| ≤ C R²` where `R ≥ η Q k` and balls are not collapsed, then the caps
exist as a whole up to every age `θ < 1` at their scale, with a bound of the scalar curvature that
does not depend on `C`.

* `Riemannian.Surgery.exists_radii_tendsto`: radii for properties that hold eventually at each.
* `Riemannian.Surgery.History.IsControlled`: the hypotheses on a sequence of caps.
* `Riemannian.Surgery.History.eventually_exists_isCapChart_of_step`: one step.
* `Riemannian.Surgery.History.exists_isCapChart_of_isControlled`: persistence.

Route: the age is cut into steps so short that the bound of the rate keeps `R` below twice a bound
`q`. Along a sequence with a bound up to an age, the caps have standard solutions as limits, whose
bound `q` holds shortly before that age; a surgery in the next step cannot cut the caps, as their
tips have positive Ricci curvature.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter

noncomputable section

set_option maxSynthPendingDepth 5

namespace Riemannian.Surgery

open Coord (Space Form)

universe u

/-- Radii tending to infinity, below given ones that do, at which properties hold that hold
eventually at each fixed radius. -/
theorem exists_radii_tendsto {p : ℝ → ℕ → Prop} (h : ∀ r, ∀ᶠ k in atTop, p r k) {M : ℕ → ℝ}
    (hM : Tendsto M atTop atTop) :
    ∃ R : ℕ → ℝ, Tendsto R atTop atTop ∧ ∀ᶠ k in atTop, p (R k) k ∧ R k ≤ M k := by
  choose N hN using fun m : ℕ => eventually_atTop.1 ((h m).and (hM.eventually_ge_atTop (m : ℝ)))
  classical
  refine ⟨fun k => (Nat.findGreatest (fun m => N m ≤ k) k : ℕ),
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop.2 fun m => ?_), ?_⟩
  · filter_upwards [eventually_ge_atTop m, eventually_ge_atTop (N m)] with k hk hk'
    exact Nat.le_findGreatest hk hk'
  · filter_upwards [eventually_ge_atTop (N 0)] with k hk
    exact hN _ k (Nat.findGreatest_spec (P := fun m => N m ≤ k) (Nat.zero_le k) hk)

namespace History

/-- Caps of vanishing quality made the points `w k` at the times `s k` at the scales `Q k`, with
`Q k (1 + s k) → ∞`. Near their trajectories, at every multiple of `Q k ^ (-1/2)`, eventually the
rate is at most `C R²` where `R ≥ η Q k` and the balls are `κ`-non-collapsed. -/
structure IsControlled (P : ℕ → SurgeryParams) {S : ℕ → Stage.{u}} (H : ∀ k, History (S k))
    (s Q : ℕ → ℝ) (w : ∀ k, (S k).space.carrier) (C η κ : ℝ) : Prop where
  /-- They are bubbling-off solutions. -/
  bubbling : ∀ k, (H k).IsBubblingOff (P k)
  /-- The quality is positive. -/
  δ_pos : ∀ k, 0 < (P k).δ
  /-- It tends to zero. -/
  δ_tendsto : Tendsto (fun k => (P k).δ) atTop (𝓝 0)
  /-- The scale of the necks is positive. -/
  h_pos : ∀ k, 0 < (P k).h
  /-- Caps made the points. -/
  made : ∀ k, (H k).IsMadeByCap (P k) (s k) (Q k) (w k)
  /-- The time that has passed at the scale of the caps, or that scale, tends to infinity. -/
  scale_tendsto : Tendsto (fun k => Q k * (1 + s k)) atTop atTop
  /-- The rate is bounded near the trajectories. -/
  rate : ∀ A : ℝ, 0 < A → ∀ᶠ k in atTop, (H k).ForallBack (fun S' t x => S'.start < t →
    ∀ x₁ ∈ Riemannian.ball (S'.metric t) x (A / √(Q k)),
      η * Q k ≤ Global.scal (S'.metric t) x₁ →
        |Global.lap (S'.metric t) (Global.scal (S'.metric t)) x₁ +
          2 * Global.ricNormSq (S'.metric t) x₁| ≤ C * Global.scal (S'.metric t) x₁ ^ 2) (s k) (w k)
  /-- Balls near the trajectories are not collapsed. -/
  noncollapsed : ∀ A : ℝ, 0 < A → ∀ᶠ k in atTop, (H k).ForallBack (fun S' t x =>
    ∀ x₁ ∈ Riemannian.ball (S'.metric t) x (A / √(Q k)),
      ∀ r, 0 < r → r * √(Q k) ≤ A → S'.IsNoncollapsedAt κ t x₁ r) (s k) (w k)

/-- A point made by a cap was made at a time in `[0, S.finish)`. -/
theorem IsMadeByCap.mem_Ico {P : SurgeryParams} {S : Stage.{u}} {H : History S} {s Q : ℝ}
    {w : S.space.carrier} (h : H.IsMadeByCap P s Q w) (hH : H.IsBubblingOff P) :
    s ∈ Ico 0 S.finish :=
  ⟨hH.nonneg_of_isUnscathed h.isNewAt.isUnscathed, h.isNewAt.le_start.trans_lt S.start_lt_finish⟩

variable {θ κ C η q : ℝ} {P : ℕ → SurgeryParams} {S : ℕ → Stage.{u}} {H : ∀ k, History (S k)}
  {s Q : ℕ → ℝ} {w : ∀ k, (S k).space.carrier}

/-- The scales of controlled caps are positive, and at least half of `h⁻²`. -/
theorem IsControlled.scale_pos (hc : IsControlled P H s Q w C η κ) (k : ℕ) :
    0 < Q k ∧ ((P k).h ^ 2)⁻¹ ≤ 2 * Q k :=
  ⟨lt_of_lt_of_le (by have := hc.h_pos k; positivity) (hc.made k).scale_mem.1,
    by linarith [(hc.made k).scale_mem.1]⟩

/-- Control passes to subsequences, and to earlier histories that reach beyond the making. -/
theorem IsControlled.comp (hc : IsControlled P H s Q w C η κ) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) {A : ℕ → Stage.{u}} {HA : ∀ k, History (A k)}
    {Φ : ∀ k, OpenPartialHomeomorph (S (φ k)).space.carrier (A k).space.carrier}
    (hE : ∀ k, IsEarlier (HA k) (H (φ k)) (Φ k)) (hs : ∀ k, s (φ k) < (A k).finish) :
    IsControlled (fun k => P (φ k)) HA (fun k => s (φ k)) (fun k => Q (φ k))
      (fun k => Φ k (w (φ k))) C η κ where
  bubbling k := ((hE k).isBubblingOff (hc.bubbling _)).1
  δ_pos _ := hc.δ_pos _
  δ_tendsto := hc.δ_tendsto.comp hφ
  h_pos _ := hc.h_pos _
  made k := (hE k).isMadeByCap (hc.bubbling _) (hs k) (hc.made _)
  scale_tendsto := hc.scale_tendsto.comp hφ
  rate A' hA' := (hφ.eventually (hc.rate A' hA')).mono fun k hk =>
    (hE k).forallBack (hc.bubbling _) (hs k) (fun _ _ _ _ _ h => h)
      ((hE k).mem_source (hc.bubbling _) (hs k) (hc.made _).isNewAt.isUnscathed) hk
  noncollapsed A' hA' := (hφ.eventually (hc.noncollapsed A' hA')).mono fun k hk =>
    (hE k).forallBack (hc.bubbling _) (hs k) (fun _ _ _ _ _ h => h)
      ((hE k).mem_source (hc.bubbling _) (hs k) (hc.made _).isNewAt.isUnscathed) hk

/-- **One step.** Let charts of caps in earlier histories, of radii tending to infinity, have
`R ≤ 2 q Q` up to the times `a k` and `R ≤ q Q` at them, and let such bounds continue along any
charts that continue these. Then eventually the charts exist at the presents, with `R ≤ 2 q Q`. -/
theorem eventually_exists_isCapChart_of_step {A : ℕ → Stage.{u}} {HA : ∀ k, History (A k)}
    {Φ : ∀ k, OpenPartialHomeomorph (S k).space.carrier (A k).space.carrier}
    (hE : ∀ k, IsEarlier (HA k) (H k) (Φ k)) (hc : IsControlled P H s Q w C η κ)
    {R a : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hRδ : Tendsto (fun k => R k * (P k).δ) atTop (𝓝 0))
    (hsA : ∀ k, s k < (A k).finish) (ha : ∀ k, a k ∈ Icc (s k) (A k).finish)
    (hθ : ∀ k, ((S k).finish - s k) * Q k ≤ θ)
    {ιA : ∀ k, Space 3 → (A k).space.carrier}
    (hι : ∀ k, (HA k).IsCapChart (s k) (P k).δ (Q k) (R k) (ιA k))
    (hw : ∀ k, Φ k (w k) ∈ ιA k '' Metric.closedBall 0 1)
    (hlow : ∀ k, ∀ y ∈ Metric.ball (0 : Space 3) (R k), ∀ u ∈ Icc (s k) (a k),
      (HA k).scalBack u (ιA k y) ≤ 2 * q * Q k)
    (hat : ∀ k, ∀ y ∈ Metric.ball (0 : Space 3) (R k), (HA k).scalBack (a k) (ιA k y) ≤ q * Q k)
    (hcont : ∀ k, ∀ {S' : Stage.{u}} {H' : History S'}
      {Φ' : OpenPartialHomeomorph (S k).space.carrier S'.space.carrier}
      {ι : Space 3 → S'.space.carrier}, IsEarlier H' (H k) Φ' → (A k).finish ≤ S'.finish →
      H'.IsCapChart (s k) (P k).δ (Q k) (R k) ι → Φ' (w k) ∈ ι '' Metric.closedBall 0 1 →
      (∀ u ∈ Icc (s k) (a k), ∀ y ∈ Metric.ball (0 : Space 3) (R k),
        H'.scalBack u (ι y) ≤ 2 * q * Q k) →
      (∀ y ∈ Metric.ball (0 : Space 3) (R k), H'.scalBack (a k) (ι y) ≤ q * Q k) →
      ∀ u ∈ Icc (s k) S'.finish, ∀ y ∈ Metric.ball (0 : Space 3) (R k),
        H'.scalBack u (ι y) ≤ 2 * q * Q k) :
    ∀ᶠ k in atTop, ∃ ι : Space 3 → (S k).space.carrier,
      (H k).IsCapChart (s k) (P k).δ (Q k) (R k) ι ∧ w k ∈ ι '' Metric.closedBall 0 1 ∧
        ∀ u ∈ Icc (s k) (S k).finish, ∀ y ∈ Metric.ball (0 : Space 3) (R k),
          (H k).scalBack u (ι y) ≤ 2 * q * Q k := by
  have hwΦ : ∀ k, w k ∈ (Φ k).source := fun k =>
    (hE k).mem_source (hc.bubbling k) (hsA k) (hc.made k).isNewAt.isUnscathed
  have hHA := fun k => ((hE k).isBubblingOff (hc.bubbling k)).1
  -- the bounds along a continuation
  have hnew : ∀ k, ∀ {S' : Stage.{u}} {H' : History S'}
      {Φ' : OpenPartialHomeomorph (S k).space.carrier S'.space.carrier}
      {ι : Space 3 → S'.space.carrier}, IsEarlier H' (H k) Φ' → (A k).finish ≤ S'.finish →
      H'.IsCapChart (s k) (P k).δ (Q k) (R k) ι → Φ' (w k) ∈ ι '' Metric.closedBall 0 1 →
      (∀ y ∈ Metric.ball (0 : Space 3) (R k), ∀ t ≤ (A k).finish,
        H'.family ι t y = (HA k).family (ιA k) t y) →
      ∀ u ∈ Icc (s k) S'.finish, ∀ y ∈ Metric.ball (0 : Space 3) (R k),
        H'.scalBack u (ι y) ≤ 2 * q * Q k := by
    intro k S' H' Φ' ι hE' hle hι' hw' hfam
    have hH' := (hE'.isBubblingOff (hc.bubbling k)).1
    have heq : ∀ y ∈ Metric.ball (0 : Space 3) (R k), ∀ t ∈ Icc (s k) (A k).finish,
        H'.scalBack t (ι y) = (HA k).scalBack t (ιA k y) := fun y hy t ht =>
      hι'.scalBack_eq_of_family_eq hH' (hHA k) (hι k) ⟨ht.1, ht.2.trans hle⟩ ht
        (fun z hz => hfam z hz t ht.2) hy
    exact hcont k hE' hle hι' hw'
      (fun u hu y hy => (heq y hy u ⟨hu.1, hu.2.trans (ha k).2⟩).trans_le (hlow k y hy u hu))
      fun y hy => (heq y hy _ (ha k)).trans_le (hat k y hy)
  -- a chart is not cut
  by_contra hnot
  obtain ⟨σ, hσ, hσ'⟩ := extraction_of_frequently_atTop
    ((not_eventually.1 hnot).and_eventually (hR.eventually_gt_atTop 1))
  have hfail : ∀ j, ∃ (A' B : Stage.{u}) (H' : History A')
      (old : OpenPartialHomeomorph B.space.carrier A'.space.carrier)
      (ι : Space 3 → A'.space.carrier),
      H'.IsBubblingOff (P (σ j)) ∧ IsSurgery (P (σ j)) A' B old ∧ s (σ j) < A'.finish ∧
        A'.finish ≤ (S (σ j)).finish ∧
        H'.IsCapChart (s (σ j)) (P (σ j)).δ (Q (σ j)) (R (σ j)) ι ∧
        (∀ y ∈ Metric.ball (0 : Space 3) (R (σ j)), ∀ u ∈ Icc (s (σ j)) A'.finish,
          H'.scalBack u (ι y) ≤ 2 * q * Q (σ j)) ∧
        (∃ y ∈ Metric.ball (0 : Space 3) (R (σ j)), ι y ∈ old.target) ∧
        ∃ y ∈ Metric.ball (0 : Space 3) (R (σ j)), ι y ∉ old.target := by
    intro j
    obtain ⟨hbad, hR1⟩ := hσ' j
    set k := σ j
    obtain ⟨y₀, hy₀, he₀⟩ := hw k
    have hy₀R : y₀ ∈ Metric.ball (0 : Space 3) (R k) := Metric.closedBall_subset_ball hR1 hy₀
    rcases (hE k).exists_isCapChart (hc.bubbling k) (hsA k) (hι k) with ⟨ι, hι', hrel⟩ |
      ⟨A', H', B, old, Φ', ι, hE', hsurg, hA', hlt, hι', htar, hmiss, hfam⟩
    · have hwι : w k ∈ ι '' Metric.closedBall 0 1 := ⟨y₀, hy₀,
        (Φ k).injOn (hrel y₀ hy₀R).1 (hwΦ k) ((hrel y₀ hy₀R).2.1.trans he₀)⟩
      exact absurd ⟨ι, hι', hwι, hnew k (IsEarlier.refl (H k))
        ((hE k).isBubblingOff (hc.bubbling k)).2 hι' hwι fun y hy => (hrel y hy).2.2⟩ hbad
    · obtain ⟨-, he', hyt⟩ := htar _ (hwΦ k) y₀ hy₀R he₀.symm
      have hb := hnew k hE' hA' hι' ⟨y₀, hy₀, he'.symm⟩ hfam
      exact ⟨A', B, H', old, ι, (hE'.isBubblingOff (hc.bubbling k)).1, hsurg,
        (hsA k).trans_le hA', hlt.le, hι', fun y hy u hu => hb u hu y hy, ⟨y₀, hy₀R, hyt⟩, hmiss⟩
  choose A' B' H' old ι h1 h2 h3 h4 h5 h6 h7 h8 using hfail
  obtain ⟨j, hj⟩ := (eventually_mapsTo_target_of_caps (P := fun j => P (σ j)) (H := H') h1 h2
    (fun j => hc.δ_pos _) (hc.δ_tendsto.comp hσ.tendsto_atTop) (s := fun j => s (σ j))
    (R := fun j => R (σ j)) (θ := θ) (q := 2 * q) (fun j => (hc.scale_pos _).2)
    (hc.scale_tendsto.comp hσ.tendsto_atTop) (hR.comp hσ.tendsto_atTop)
    (hRδ.comp hσ.tendsto_atTop) (fun j => ((hc.made _).mem_Ico (hc.bubbling _)).1) h3
    (fun j => (mul_le_mul_of_nonneg_right (by linarith [h4 j]) (hc.scale_pos _).1.le).trans (hθ _))
    (fun j => (hc.scale_pos _).1) h5 h6).exists
  obtain ⟨y, hy, hyt⟩ := h8 j
  exact hyt (hj (h7 j) hy)

/-- **Radii for a step.** Where the rate is controlled there are arbitrarily large radii, growing
slowly, on which the bounds of a step continue. -/
theorem IsControlled.eventually_continue (hc : IsControlled P H s Q w C η κ) (hC : 0 ≤ C)
    (hq : 0 < q) (hηq : η ≤ q) (hθ : ∀ k, ((S k).finish - s k) * Q k ≤ θ) (r : ℝ) :
    ∀ᶠ k in atTop, ∀ a, s k ≤ a → C * q * (((S k).finish - a) * Q k) ≤ 1 / 4 →
      ∀ {S' : Stage.{u}} {H' : History S'}
        {Φ' : OpenPartialHomeomorph (S k).space.carrier S'.space.carrier}
        {ι : Space 3 → S'.space.carrier}, IsEarlier H' (H k) Φ' → s k < S'.finish →
        a ≤ S'.finish → ∀ r' ≤ r, 1 < r' → H'.IsCapChart (s k) (P k).δ (Q k) r' ι →
        Φ' (w k) ∈ ι '' Metric.closedBall 0 1 →
        (∀ u ∈ Icc (s k) a, ∀ y ∈ Metric.ball (0 : Space 3) r',
          H'.scalBack u (ι y) ≤ 2 * q * Q k) →
        (∀ y ∈ Metric.ball (0 : Space 3) r', H'.scalBack a (ι y) ≤ q * Q k) →
        ∀ u ∈ Icc (s k) S'.finish, ∀ y ∈ Metric.ball (0 : Space 3) r',
          H'.scalBack u (ι y) ≤ 2 * q * Q k := by
  obtain ⟨A, hA, hnear⟩ := exists_scalBack_le_two_mul_of_rate_near.{u} q θ r
  filter_upwards [hc.rate A hA, hc.δ_tendsto.eventually (ge_mem_nhds one_pos),
    hc.scale_tendsto.eventually_ge_atTop 1]
    with k hk hδ1 hk1 a hsa hsmall S' H' Φ' ι hE' hs' ha' r' hr' hr1 hι hw hlow hat
  obtain ⟨hH', hle⟩ := hE'.isBubblingOff (hc.bubbling k)
  obtain ⟨hQ, -⟩ := hc.scale_pos k
  have hu := (hc.made k).isNewAt.isUnscathed
  obtain ⟨z, hz, hze⟩ := hw
  have hback := hE'.forallBack (hc.bubbling k) hs' (fun _ _ _ _ _ h => h)
    (hE'.mem_source (hc.bubbling k) hs' hu) hk
  refine hnear (hc.δ_pos k) hδ1 (z := z) hH' hι hr'
    ((mem_closedBall_zero_iff.1 hz).trans_lt hr1) hQ hq hC
    ((hc.made k).mem_Ico (hc.bubbling k)).1 hk1 ⟨hsa, ha'⟩
    ((mul_le_mul_of_nonneg_right (by linarith) hQ.le).trans (hθ k))
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hQ.le)
      (mul_nonneg hC hq.le)).trans hsmall)
    (fun t ht => ?_) hlow hat
  rw [hze]
  exact valueBack_mono_at
    (fun _ _ h hst x₁ hx₁ hR => h hst x₁ hx₁ ((mul_le_mul_of_nonneg_right hηq hQ.le).trans hR))
    (hback.valueBack hH' (hE'.isUnscathed (hc.bubbling k) hs' hu)
      ⟨hsa.trans ht.1.le, ht.2.le⟩)

variable (θ κ C η q) in
/-- Controlled caps of age at most `θ` and `T` are eventually in charts of any radius with
`R ≤ 2 q Q`. -/
def PersistUpTo (T : ℝ) : Prop :=
  ∀ {P : ℕ → SurgeryParams} {S : ℕ → Stage.{u}} {H : ∀ k, History (S k)} {s Q : ℕ → ℝ}
    {w : ∀ k, (S k).space.carrier}, IsControlled P H s Q w C η κ →
    (∀ k, ((S k).finish - s k) * Q k ≤ θ) → (∀ k, ((S k).finish - s k) * Q k ≤ T) →
    ∀ L : ℝ, ∀ᶠ k in atTop, ∃ ι : Space 3 → (S k).space.carrier,
      (H k).IsCapChart (s k) (P k).δ (Q k) L ι ∧ w k ∈ ι '' Metric.closedBall 0 1 ∧
        ∀ u ∈ Icc (s k) (S k).finish, ∀ y ∈ Metric.ball (0 : Space 3) L,
          (H k).scalBack u (ι y) ≤ 2 * q * Q k

/-- `1 / √δ` tends to infinity with `δ → 0`. -/
theorem tendsto_one_div_sqrt {δ : ℕ → ℝ} (hδ0 : ∀ k, 0 < δ k) (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun k => 1 / √(δ k)) atTop atTop := by
  have hinv : Tendsto (fun k => (δ k)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hδ, Eventually.of_forall hδ0⟩)
  simpa [Function.comp_def, Real.sqrt_inv] using Real.tendsto_sqrt_atTop.comp hinv

/-- `R δ → 0` where `R ≤ 1 / √δ`. -/
theorem tendsto_mul_of_le_one_div_sqrt {δ R : ℕ → ℝ} (hδ0 : ∀ k, 0 < δ k)
    (hδ : Tendsto δ atTop (𝓝 0)) (hR0 : ∀ k, 0 ≤ R k) (hR : ∀ k, R k ≤ 1 / √(δ k)) :
    Tendsto (fun k => R k * δ k) atTop (𝓝 0) :=
  squeeze_zero (fun k => mul_nonneg (hR0 k) (hδ0 k).le)
    (fun k => (mul_le_mul_of_nonneg_right (hR k) (hδ0 k).le).trans_eq
      (by rw [one_div_mul_eq_div, Real.div_sqrt]))
    (by simpa using hδ.sqrt)

/-- The first step: from the making of the caps. -/
theorem persistUpTo_first (hC : 0 < C) (hq : 0 < q) (hηq : η ≤ q) {Kc : ℝ}
    (hKc : ∀ y, Coord.scal (StandardCap.capCoord (E := Space 3)) y ≤ Kc) (hKq : Kc + 1 ≤ q) :
    PersistUpTo.{u} θ κ C η q (1 / (4 * C * q)) := by
  intro P S H s Q w hc hθ hT L
  by_contra hne
  obtain ⟨σ₀, hσ₀, hbad⟩ := extraction_of_frequently_atTop
    ((not_eventually.1 hne).and_eventually (hc.δ_tendsto.eventually (gt_mem_nhds one_pos)))
  choose hbad hδ1 using hbad
  have hc' := hc.comp hσ₀.tendsto_atTop (HA := fun k => H (σ₀ k))
    (Φ := fun _ => OpenPartialHomeomorph.refl _) (fun k => IsEarlier.refl _)
    fun k => ((hc.made _).mem_Ico (hc.bubbling _)).2
  choose A HA Φ ψ hE hwΦ hAs hψ hwψ using fun k =>
    (hc'.made k).exists_isCapChart (hc'.δ_pos k) (hδ1 k) (hc'.bubbling k)
  have hsA : ∀ k, s (σ₀ k) < (A k).finish := fun k => hAs k ▸ (A k).start_lt_finish
  have hcA := hc'.comp tendsto_id (HA := HA) hE hsA
  have hexp : Tendsto (fun k => Real.exp (P (σ₀ k)).δ⁻¹) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.2 ⟨hc'.δ_tendsto, Eventually.of_forall hc'.δ_pos⟩))
  have hmet : ∀ k, IsMetricOn ((HA k).family (ψ k) (s (σ₀ k)))
      (Metric.ball 0 (Real.exp (P (σ₀ k)).δ⁻¹)) := fun k => by
    simpa only [max_self] using ((hcA.bubbling k).isFlowOn_family Metric.isOpen_ball
      (hψ k).contMDiffOn (hψ k).injective_mfderiv (hψ k).unscathed).isMetricOn (s (σ₀ k))
  have hev : ∀ r : ℝ, ∀ᶠ k in atTop, ∀ y ∈ Metric.ball (0 : Space 3) r,
      (HA k).scalBack (s (σ₀ k)) (ψ k y) ≤ q * Q (σ₀ k) := fun r => by
    have hF : ∀ r', ∀ᶠ k in atTop, IsMetricOn
        (fun z => Q (σ₀ k) • (HA k).family (ψ k) (s (σ₀ k)) z) (Metric.ball 0 r') := fun r' =>
      (hexp.eventually_ge_atTop r').mono fun k hk =>
        ⟨Metric.isOpen_ball, ((hmet k).smul (hcA.scale_pos k).1).contDiffOn.mono
          (Metric.ball_subset_ball hk), ((hmet k).smul (hcA.scale_pos k).1).symm,
          fun z hz => ((hmet k).smul (hcA.scale_pos k).1).pos z (Metric.ball_subset_ball hk hz)⟩
    have hlim := eventually_scal_le_add_one StandardCap.isMetricOn_capCoord hF (fun S hS l =>
      tendstoUniformlyOn_of_close_capCoord hc'.δ_pos hc'.δ_tendsto hexp
        (fun r' => (hF r').mono fun k hk => hk.contDiffOn) (fun k => (hψ k).close) hS l) hKc r
    filter_upwards [hlim, hexp.eventually_ge_atTop r] with k hk hkr y hy
    have hQ0 : 0 < Q (σ₀ k) := (hcA.scale_pos k).1
    have h := hk y hy
    have hy' := Metric.ball_subset_ball hkr hy
    rw [(hmet k).scal_const_smul hy' hQ0, inv_mul_le_iff₀ hQ0,
      ((hcA.bubbling k).curvature_family Metric.isOpen_ball (hψ k).contMDiffOn
        (hψ k).injective_mfderiv (hψ k).unscathed (left_mem_Icc.2 (hsA k).le) hy').1] at h
    exact h.trans (by nlinarith)
  obtain ⟨R, hR, hRk⟩ := exists_radii_tendsto
    (fun r => (hev r).and (hc'.eventually_continue hC.le hq hηq (fun k => hθ _) r))
    (M := fun k => min (Real.exp (P (σ₀ k)).δ⁻¹) (1 / √(P (σ₀ k)).δ))
    (tendsto_atTop.2 fun b => ((hexp.eventually_ge_atTop b).and
      ((tendsto_one_div_sqrt hc'.δ_pos hc'.δ_tendsto).eventually_ge_atTop b)).mono
        fun k hk => le_min hk.1 hk.2)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hRk.and (hR.eventually_gt_atTop (max L 1)))
  have hN' := fun k => hN (k + N) (Nat.le_add_left N k)
  simp only [le_min_iff, max_lt_iff] at hN'
  have hsh := tendsto_add_atTop_nat N
  obtain ⟨k, ι, hι, hwι, hb⟩ := (eventually_exists_isCapChart_of_step (θ := θ) (q := q)
    (H := fun k => H (σ₀ (k + N))) (fun k => hE (k + N))
    (hc'.comp hsh (HA := fun k => H (σ₀ (k + N))) (Φ := fun _ => OpenPartialHomeomorph.refl _)
      (fun k => IsEarlier.refl _) fun k => ((hc.made _).mem_Ico (hc.bubbling _)).2)
    (hR.comp hsh) (tendsto_mul_of_le_one_div_sqrt (fun k => hc'.δ_pos _)
      (hc'.δ_tendsto.comp hsh) (fun k => (one_pos.trans (hN' k).2.2).le) fun k => (hN' k).1.2.2)
    (fun k => hsA _) (a := fun k => s (σ₀ (k + N))) (fun k => left_mem_Icc.2 (hsA _).le)
    (fun k => hθ _) (fun k => (hψ _).mono (hN' k).1.2.1) (fun k => hwψ _)
    (fun k y hy u hu => by
      rw [le_antisymm hu.2 hu.1]
      exact ((hN' k).1.1.1 y hy).trans (by nlinarith [(hc'.scale_pos (k + N)).1]))
    (fun k y hy => (hN' k).1.1.1 y hy)
    (fun k {S' H' Φ' ι} hE' hle hι' hw' => (hN' k).1.1.2 (s (σ₀ (k + N))) le_rfl
      ((mul_le_mul_of_nonneg_left (hT _) (by positivity)).trans_eq (by field_simp))
      hE' ((hsA _).trans_le hle) ((hsA _).le.trans hle) _ le_rfl (hN' k).2.2 hι' hw')).exists
  exact hbad _ ⟨ι, hι.mono (hN' k).2.1.le, hwι,
    fun u hu y hy => hb u hu y (Metric.ball_subset_ball (hN' k).2.1.le hy)⟩

/-- The induction step: half a step beyond an age. -/
theorem persistUpTo_step (hC : 0 < C) (hq : 0 < q) (hηq : η ≤ q) {K : ℝ} (hKq : K + 1 ≤ q)
    (hK : ∀ (G : ℝ → Space 3 → Form 3) (T : ℝ), IsStandardSolution G T →
      IsStandardSolution.IsNoncollapsedBelow κ 1 G T →
      ∀ t ∈ Ico 0 T, t ≤ θ → ∀ y, Coord.scal (G t) y ≤ K)
    {T : ℝ} (hT : 1 / (4 * C * q) ≤ T) (hP : PersistUpTo.{u} θ κ C η q T) :
    PersistUpTo.{u} θ κ C η q (T + 1 / (4 * C * q) / 2) := by
  intro P S H s Q w hc hθ hT' L
  by_contra hne
  set η₀ : ℝ := 1 / (4 * C * q) with hη₀
  have hη₀0 : 0 < η₀ := by positivity
  have hT0 : 0 < T := hη₀0.trans_le hT
  obtain ⟨σ₀, hσ₀, hbad⟩ := extraction_of_frequently_atTop (not_eventually.1 hne)
  have hc' := hc.comp hσ₀.tendsto_atTop (HA := fun k => H (σ₀ k))
    (Φ := fun _ => OpenPartialHomeomorph.refl _) (fun k => IsEarlier.refl _)
    fun k => ((hc.made _).mem_Ico (hc.bubbling _)).2
  -- the caps are older than `T`
  have hlong : ∀ᶠ k in atTop, T < ((S (σ₀ k)).finish - s (σ₀ k)) * Q (σ₀ k) := by
    by_contra h
    obtain ⟨σ₁, hσ₁, hσ₁'⟩ := extraction_of_frequently_atTop (not_eventually.1 h)
    have hc'' := hc'.comp hσ₁.tendsto_atTop (HA := fun k => H (σ₀ (σ₁ k)))
      (Φ := fun _ => OpenPartialHomeomorph.refl _) (fun k => IsEarlier.refl _)
      fun k => ((hc.made _).mem_Ico (hc.bubbling _)).2
    obtain ⟨k, hk⟩ := (hP hc'' (fun k => hθ _) (fun k => not_lt.1 (hσ₁' k)) L).exists
    exact hbad _ hk
  obtain ⟨N, hN⟩ := eventually_atTop.1 hlong
  set b : ℕ → ℕ := fun k => σ₀ (k + N) with hb
  have hbt : Tendsto b atTop atTop := hσ₀.tendsto_atTop.comp (tendsto_add_atTop_nat N)
  have hQ0 : ∀ k, 0 < Q (b k) := fun k => (hc.scale_pos _).1
  have hTN : ∀ k, s (b k) < s (b k) + T / Q (b k) ∧ s (b k) + T / Q (b k) ≤ (S (b k)).finish :=
    fun k => by
      refine ⟨lt_add_of_pos_right _ (div_pos hT0 (hQ0 _)), ?_⟩
      rw [← le_sub_iff_add_le', div_le_iff₀ (hQ0 _)]
      exact (hN _ (Nat.le_add_left N k)).le
  -- the histories up to the age `T`
  choose A HA Φ hE hA hwΦ using fun k => IsUnscathed.exists_isEarlier (hTN k).1 (hc.bubbling _)
    (hTN k).2 (hc.made (b k)).isNewAt.isUnscathed
  have hsA : ∀ k, s (b k) < (A k).finish := fun k => (hA k).symm ▸ (hTN k).1
  have hcB := hc.comp hbt (HA := fun k => H (b k))
    (Φ := fun _ => OpenPartialHomeomorph.refl _) (fun k => IsEarlier.refl _)
    fun k => ((hc.made _).mem_Ico (hc.bubbling _)).2
  have hcA := hc.comp hbt (HA := HA) hE hsA
  have hage : ∀ k, ((A k).finish - s (b k)) * Q (b k) = T := fun k => by
    rw [hA k, add_sub_cancel_left, div_mul_cancel₀ _ (hQ0 _).ne']
  have hTθ : T ≤ θ := (hN N le_rfl).le.trans (hθ _)
  have hcharts := hP hcA (fun k => (hage k).trans_le hTθ) fun k => (hage k).le
  obtain ⟨R, hR, hRk⟩ := exists_radii_tendsto
    (fun r => (hcharts r).and (hcB.eventually_continue hC.le hq hηq (fun k => hθ _) r))
    (tendsto_one_div_sqrt hcB.δ_pos hcB.δ_tendsto)
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hRk.and (hR.eventually_gt_atTop 1))
  have hM' := fun k => hM (k + M) (Nat.le_add_left M k)
  choose ι hι hwι hbι using fun k => (hM' k).1.1.1
  have hshM := tendsto_add_atTop_nat M
  have hRM : Tendsto (fun k => R (k + M)) atTop atTop := hR.comp hshM
  set τ : ℝ := T - η₀ / 2 with hτ
  have hτI : τ ∈ Ioo 0 T := ⟨by linarith, by linarith⟩
  have htime : ∀ k, ∀ t ∈ Icc 0 T, s (b k) + t / Q (b k) ∈ Icc (s (b k)) (A k).finish :=
    fun k t ht => ⟨le_add_of_nonneg_right (div_nonneg ht.1 (hQ0 _).le), by
      rw [hA]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right ht.2 (hQ0 _).le)⟩
  have hτI' : τ ∈ Icc 0 T := Ioo_subset_Icc_self hτI
  -- shortly before the age `T` the bound `q` holds
  have hev : ∀ r : ℝ, ∀ᶠ k in atTop, ∀ y ∈ Metric.ball (0 : Space 3) r,
      (HA (k + M)).scalBack (s (b (k + M)) + τ / Q (b (k + M))) (ι k y) ≤ q * Q (b (k + M)) :=
    fun r => by
    by_contra hne'
    obtain ⟨σ, hσ, hσ'⟩ := extraction_of_frequently_atTop (not_eventually.1 hne')
    have hsM := hshM.comp hσ.tendsto_atTop
    obtain ⟨φ, G, hφ, hG, hlim⟩ := exists_isStandardSolution_of_capCharts
      (H := fun j => HA (σ j + M)) (fun j => hcA.bubbling _) (ι := fun j => ι (σ j))
      (Q := fun j => Q (b (σ j + M))) (δ := fun j => (P (b (σ j + M))).δ)
      (s := fun j => s (b (σ j + M))) (R := fun j => R (σ j + M)) (B := 2 * q) hT0
      (fun j => ((hc.made _).mem_Ico (hc.bubbling _)).1) (fun j => hQ0 _)
      (hcA.scale_tendsto.comp hsM) (fun j => hc.δ_pos _) (hcA.δ_tendsto.comp hsM)
      (hRM.comp hσ.tendsto_atTop) (fun j => hι _)
      (fun t ht => Eventually.of_forall fun j => (htime _ t (Ioo_subset_Icc_self ht)).2)
      fun j t ht y hy => by
        rw [((hcA.bubbling _).curvature_family Metric.isOpen_ball (hι _).contMDiffOn
          (hι _).injective_mfderiv (hι _).unscathed ht hy).1]
        exact hbι _ t ht y hy
    have hsφ := hsM.comp hφ.tendsto_atTop
    have hnb := isNoncollapsedBelow_of_caps_forallBack (H := fun j => HA (σ (φ j) + M))
      (P := fun j => P (b (σ (φ j) + M))) (κ := κ) (fun j => hcA.bubbling _)
      (ι := fun j => ι (σ (φ j))) (s := fun j => s (b (σ (φ j) + M)))
      (δ := fun j => (P (b (σ (φ j) + M))).δ) (Q := fun j => Q (b (σ (φ j) + M)))
      (R := fun j => R (σ (φ j) + M))
      (fun A₁ hA₁ => (hsφ.eventually (hcA.noncollapsed A₁ hA₁)).mono fun j hj =>
        let ⟨y, hy, hye⟩ := hwι (σ (φ j))
        ⟨y, hy, by rw [hye]; exact hj⟩)
      (fun j => ((hc.made _).mem_Ico (hc.bubbling _)).1) (fun j => hQ0 _)
      ((hRM.comp hσ.tendsto_atTop).comp hφ.tendsto_atTop) (fun j => hι _) hG
      (fun t ht => Eventually.of_forall fun j => (htime _ t (Ioo_subset_Icc_self ht)).2) hlim 1
    have hmet' : ∀ j, IsMetricOn
        ((HA (σ (φ j) + M)).family (ι (σ (φ j)))
          (s (b (σ (φ j) + M)) + τ / Q (b (σ (φ j) + M))))
        (Metric.ball 0 (R (σ (φ j) + M))) := fun j => by
      simpa only [max_eq_right (htime _ τ hτI').1] using ((hcA.bubbling _).isFlowOn_family
        Metric.isOpen_ball (hι (σ (φ j))).contMDiffOn (hι (σ (φ j))).injective_mfderiv
        (hι (σ (φ j))).unscathed).isMetricOn (s (b (σ (φ j) + M)) + τ / Q (b (σ (φ j) + M)))
    have hφσ := (hRM.comp hσ.tendsto_atTop).comp hφ.tendsto_atTop
    have hev' := eventually_scal_le_add_one (hG.isFlowOn.isMetricOn τ)
      (F := fun j z => Q (b (σ (φ j) + M)) • (HA (σ (φ j) + M)).family (ι (σ (φ j)))
        (s (b (σ (φ j) + M)) + τ / Q (b (σ (φ j) + M))) z)
      (fun r' => (hφσ.eventually_ge_atTop r').mono fun j hj =>
        have h := (hmet' j).smul (hQ0 _)
        ⟨Metric.isOpen_ball, h.contDiffOn.mono (Metric.ball_subset_ball hj), h.symm,
          fun z hz => h.pos z (Metric.ball_subset_ball hj hz)⟩)
      (fun S hS l => Metric.tendstoUniformlyOn_iff.2 fun e he => by
        filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hlim τ hτI S hS l) e he] with j hj y hy
        exact hj (τ, y) ⟨⟨hτI.1.le, le_rfl⟩, hy⟩)
      (hK G T hG hnb τ (Ioo_subset_Ico_self hτI) (hτI.2.le.trans hTθ)) r
    obtain ⟨j, hj, hjr⟩ := (hev'.and (hφσ.eventually_ge_atTop r)).exists
    refine hσ' (φ j) fun y hy => ?_
    have hy' := Metric.ball_subset_ball hjr hy
    have h := hj y hy
    rw [(hmet' j).scal_const_smul hy' (hQ0 _), inv_mul_le_iff₀ (hQ0 _),
      ((hcA.bubbling _).curvature_family Metric.isOpen_ball (hι _).contMDiffOn
        (hι _).injective_mfderiv (hι _).unscathed (htime _ τ hτI') hy').1] at h
    exact h.trans (by nlinarith [hQ0 (σ (φ j) + M)])
  obtain ⟨R', hR', hR'k⟩ := exists_radii_tendsto hev hRM
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (hR'k.and (hR'.eventually_gt_atTop (max L 1)))
  have hJ' := fun k => hJ (k + J) (Nat.le_add_left J k)
  simp only [max_lt_iff] at hJ'
  have hshJ : Tendsto (fun k => k + J + M) atTop atTop := hshM.comp (tendsto_add_atTop_nat J)
  obtain ⟨k, ι', hι', hwι', hb'⟩ := (eventually_exists_isCapChart_of_step (θ := θ) (q := q)
    (H := fun k => H (b (k + J + M))) (fun k => hE (k + J + M))
    (hcB.comp hshJ (HA := fun k => H (b (k + J + M)))
      (Φ := fun _ => OpenPartialHomeomorph.refl _)
      (fun k => IsEarlier.refl _) fun k => ((hc.made _).mem_Ico (hc.bubbling _)).2)
    (hR'.comp (tendsto_add_atTop_nat J)) (tendsto_mul_of_le_one_div_sqrt (fun k => hc.δ_pos _)
      (hcB.δ_tendsto.comp hshJ) (fun k => (one_pos.trans (hJ' k).2.2).le)
      fun k => (hJ' k).1.2.trans (hM' (k + J)).1.2)
    (fun k => hsA _) (a := fun k => s (b (k + J + M)) + τ / Q (b (k + J + M)))
    (fun k => htime _ τ hτI') (fun k => hθ _) (fun k => (hι _).mono (hJ' k).1.2)
    (fun k => hwι _)
    (fun k y hy u hu => hbι _ u ⟨hu.1, hu.2.trans (htime _ τ hτI').2⟩ y
      (Metric.ball_subset_ball (hJ' k).1.2 hy))
    (fun k y hy => (hJ' k).1.1 y hy)
    (fun k {S' H' Φ' ι} hE' hle hι' hw' => (hM' (k + J)).1.1.2 _ (htime _ τ hτI').1 (by
        rw [← sub_sub, sub_mul, div_mul_cancel₀ _ (hQ0 _).ne']
        have h2 : C * q * η₀ = 1 / 4 := by
          rw [hη₀]
          field_simp
        nlinarith [mul_le_mul_of_nonneg_left
          (show ((S (b (k + J + M))).finish - s (b (k + J + M))) * Q (b (k + J + M)) - τ ≤ η₀ by
            linarith [hT' (b (k + J + M))])
          (mul_nonneg hC.le hq.le)])
      hE' ((hsA _).trans_le hle) ((htime _ τ hτI').2.trans hle) _ (hJ' k).1.2 (hJ' k).2.2
      hι' hw')).exists
  exact hbad _ ⟨ι', hι'.mono (hJ' k).2.1.le, hwι',
    fun u hu y hy => hb' u hu y (Metric.ball_subset_ball (hJ' k).2.1.le hy)⟩

/-- **Caps persist.** For `θ < 1` and `κ` there is a bound `B` such that controlled caps, with any
constant `C` of the rate, persist up to the age `θ` on balls of any radius with the bound
`max B η` on the scale of the caps. -/
theorem exists_isCapChart_of_isControlled (hθ : θ < 1) (hκ : 0 < κ) :
    ∃ B : ℝ, ∀ {C η : ℝ} {P : ℕ → SurgeryParams} {S : ℕ → Stage.{u}} {H : ∀ k, History (S k)}
      {s Q : ℕ → ℝ} {w : ∀ k, (S k).space.carrier}, IsControlled P H s Q w C η κ →
      ∀ L : ℝ, ∀ᶠ k in atTop, ∀ ⦃A : Stage.{u}⦄ ⦃HA : History A⦄
        ⦃Φ : OpenPartialHomeomorph (S k).space.carrier A.space.carrier⦄, IsEarlier HA (H k) Φ →
        s k < A.finish → (A.finish - s k) * Q k ≤ θ →
          ∃ ι : Space 3 → A.space.carrier, HA.IsCapChart (s k) (P k).δ (Q k) L ι ∧
            Φ (w k) ∈ ι '' Metric.closedBall 0 1 ∧ ∀ t ∈ Icc (s k) A.finish,
              ∀ y ∈ Metric.ball (0 : Space 3) L,
                Coord.scal (HA.family ι t) y ≤ 2 * max B η * Q k := by
  obtain ⟨D, hD⟩ := IsStandardSolution.exists_derivSq_zero_le_of_noncollapsed hκ one_pos hθ
  obtain ⟨D₀, hD₀⟩ := StandardCap.exists_derivSq_capCoord_le (n := 3) 0
  have hcap := StandardCap.isMetricOn_capCoord (E := Space 3)
  refine ⟨max (9 * √D + 1) (9 * √D₀ + 1), fun {C η P S H s Q w} hc L => ?_⟩
  set q : ℝ := max (max (9 * √D + 1) (9 * √D₀ + 1)) η
  have hq : 0 < q := lt_max_of_lt_left (lt_max_of_lt_left (by positivity))
  have hηq : η ≤ q := le_max_right _ _
  set C' : ℝ := max C 1
  have hC' : 0 < C' := one_pos.trans_le (le_max_right _ _)
  have hc' : IsControlled P H s Q w C' η κ :=
    ⟨hc.bubbling, hc.δ_pos, hc.δ_tendsto, hc.h_pos, hc.made, hc.scale_tendsto,
      fun A hA => (hc.rate A hA).mono fun k hk =>
        hk.imp fun S' t x h hst x₁ hx₁ hR => (h hst x₁ hx₁ hR).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)),
      hc.noncollapsed⟩
  have hP : ∀ j : ℕ,
      PersistUpTo.{u} θ κ C' η q (1 / (4 * C' * q) + j * (1 / (4 * C' * q) / 2)) := by
    intro j
    induction j with
    | zero =>
      rw [Nat.cast_zero, zero_mul, add_zero]
      exact persistUpTo_first (θ := θ) (κ := κ) hC' hq hηq (Kc := 9 * √D₀)
        (fun y => (abs_le.1 (IsStandardSolution.abs_scal_le_of_derivSq_le hcap (hD₀ y))).2)
        ((le_max_right _ _).trans (le_max_left _ _))
    | succ j ih =>
      rw [Nat.cast_succ, add_one_mul, ← add_assoc]
      exact persistUpTo_step hC' hq hηq (K := 9 * √D)
        ((le_max_left _ _).trans (le_max_left _ _)) (fun G T hG hnb t ht htθ y =>
          (abs_le.1 (IsStandardSolution.abs_scal_le_of_derivSq_le (hG.isFlowOn.isMetricOn t)
            (hD G T hG hnb t ht htθ y))).2)
        (le_add_of_nonneg_right (by positivity)) ih
  obtain ⟨n, hn⟩ := exists_nat_ge (θ / (1 / (4 * C' * q) / 2))
  by_contra hne
  obtain ⟨σ, hσ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.1 hne)
  push Not at hbad
  choose A HA Φ hE hs hage hbad using hbad
  have hcA := hc'.comp hσ.tendsto_atTop (HA := HA) hE hs
  obtain ⟨k, ι, hι, hwι, hb⟩ := (hP n hcA hage (fun k => (hage k).trans
    (le_add_of_nonneg_of_le (by positivity) ((div_le_iff₀ (by positivity)).1 hn))) L).exists
  obtain ⟨t, ht, y, hy, hlt⟩ := hbad k ι hι hwι
  rw [((hcA.bubbling k).curvature_family Metric.isOpen_ball hι.contMDiffOn hι.injective_mfderiv
    hι.unscathed ht hy).1] at hlt
  exact (hb t ht y hy).not_gt hlt

end History

end Riemannian.Surgery
