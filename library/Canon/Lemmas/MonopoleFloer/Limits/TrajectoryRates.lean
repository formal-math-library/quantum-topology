/-
Bounds for the rates along trajectories.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.RateLimits
import Canon.Lemmas.MonopoleFloer.Limits.Energy
import Canon.Lemmas.MonopoleFloer.Limits.RateSpread
import Canon.Lemmas.MonopoleFloer.Push.LiftRates

/-!
# The rates along trajectories

Along a trajectory the rate grows by a bounded amount only, also if the perturbation has a small
hill.  So the rates along all trajectories between two points have a common bound.

## Main results

* `MonopoleFloer.exists_abs_rate_le_of_near`: the common bound.
* `MonopoleFloer.TendsToPerturbation.exists_abs_rate_le`: bounds for a sequence of perturbations.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter
open FurtherProofs.MonopoleKnot (TameFamily)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {q : Field Y → Field Y}
  (hq : IsTame he u q)

include hu hu0 hq

variable (hc : ∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c)
  (hf : HasFlatConnection he u) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E]

include hc hf

/-- The rates along trajectories are bounded by those at the ends. -/
private theorem exists_rate_bounds : ∃ M, ∀ (Q : TameFamily he u E) (k : ℝ → ℝ) (ε : ℕ → E)
    (δ : ℕ → ℝ) (q' : ℕ → Field Y → Field Y), TendsToPerturbation Q k q ε δ q' → ∀ L,
      ∀ᶠ n in atTop, ∀ (a b : CriticalClass he u (q' n)) γ, IsTrajectory he u (q' n) a b γ →
        ((∀ c, a.IsRepresentedBy he u (q' n) c → rate he u q c < L) →
          ∀ t, rate he u q (γ t) ≤ L + M) ∧
        ((∀ c, b.IsRepresentedBy he u (q' n) c → L + M < rate he u q c) →
          ∀ t, L < rate he u q (γ t)) := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  obtain ⟨A, hA⟩ := exists_integral_gradient_le (E := E) hu hu0 hq hf
  obtain ⟨M, hM⟩ := exists_rate_le hu hu0 hq E A hc
  refine ⟨M, fun Q k ε δ q' h L => ?_⟩
  filter_upwards [hA Q k ε δ q' h, hM Q k ε δ q' h L] with n hA hM a b γ hγ
  have h1 {s t : ℝ} (hst : s ≤ t) (hs : rate e.isFrame u q (γ s) ≤ L) :
      rate e.isFrame u q (γ t) ≤ L + M :=
    hM γ (s - 4) (t + 4) s t ⟨hγ.1, hγ.2.1, fun t _ => hγ.2.2.1 t⟩ (hA a b γ hγ _ _)
      (sub_add_cancel s 4).le hst le_rfl hs
  obtain ⟨c, hac, hc⟩ := hγ.2.2.2.1
  obtain ⟨c', hbc, hc'⟩ := hγ.2.2.2.2
  refine ⟨fun ha t => ?_, fun hb t => lt_of_not_ge fun ht => ?_⟩
  · obtain ⟨s, hs, hst⟩ := (((tendsto_rate_of_isConfiguration hu hu0 hq hγ.2.1 hac.1.1
      hc).eventually_lt_const (ha c hac)).and (eventually_le_atBot t)).exists
    exact h1 hst hs.le
  · exact (hb c' hbc).not_ge (le_of_tendsto (tendsto_rate_of_isConfiguration hu hu0 hq hγ.2.1
      hbc.1.1 hc') ((eventually_ge_atTop t).mono fun s hs => h1 hs ht))

/-- **The rates along trajectories** have a common bound, if those at the ends are near two given
numbers. -/
theorem exists_abs_rate_le_of_near (R R' : ℝ) : ∃ L, ∀ (Q : TameFamily he u E) (k : ℝ → ℝ)
    (ε : ℕ → E) (δ : ℕ → ℝ) (q' : ℕ → Field Y → Field Y), TendsToPerturbation Q k q ε δ q' →
      ∀ x y : ∀ n, CriticalClass he u (q' n),
      (∀ᶠ n in atTop, ∀ c, (x n).IsRepresentedBy he u (q' n) c → |rate he u q c - R| < 1) →
      (∀ᶠ n in atTop, ∀ c, (y n).IsRepresentedBy he u (q' n) c → |rate he u q c - R'| < 1) →
        ∀ᶠ n in atTop, ∀ γ, IsTrajectory he u (q' n) (x n) (y n) γ →
          ∀ t, |rate he u q (γ t)| ≤ L := by
  obtain ⟨M, hM⟩ := exists_rate_bounds hu hu0 hq hc hf E
  refine ⟨max (|R + 1 + M|) (|R' - 1 - M|), fun Q k ε δ q' h x y hx hy => ?_⟩
  filter_upwards [hM Q k ε δ q' h (R + 1), hM Q k ε δ q' h (R' - 1 - M), hx, hy]
    with n h1 h2 hx hy γ hγ t
  have h3 := (h1 _ _ γ hγ).1 (fun d hd => by linarith [(abs_lt.1 (hx d hd)).2]) t
  have h4 := (h2 _ _ γ hγ).2 (fun d hd => by linarith [(abs_lt.1 (hy d hd)).1]) t
  refine abs_le.2 ⟨?_, h3.trans ((le_abs_self _).trans (le_max_left _ _))⟩
  exact (neg_le_neg (le_max_right _ _)).trans ((neg_abs_le _).trans h4.le)

variable {E} in
/-- **The rates along trajectories** for a sequence of perturbations are bounded, if their ends
converge. -/
theorem TendsToPerturbation.exists_abs_rate_le {Q : TameFamily he u E} {k : ℝ → ℝ} {ε : ℕ → E}
    {δ : ℕ → ℝ} {q' : ℕ → Field Y → Field Y} (h : TendsToPerturbation Q k q ε δ q')
    {x y : ∀ n, CriticalClass he u (q' n)} {c d : ℕ → BlownUp Y} {c₀ d₀ : BlownUp Y}
    (hc₀ : IsConfiguration e c₀) (hd₀ : IsConfiguration e d₀) (hcc₀ : TendsToPair e c c₀)
    (hdd₀ : TendsToPair e d d₀) (hx : ∀ᶠ n in atTop, (x n).IsRepresentedBy he u (q' n) (c n) ∧
      (y n).IsRepresentedBy he u (q' n) (d n)) :
    ∃ L, ∀ᶠ n in atTop, ∀ γ, IsTrajectory he u (q' n) (x n) (y n) γ →
      ∀ t, |rate he u q (γ t)| ≤ L := by
  obtain ⟨L, hL⟩ := exists_abs_rate_le_of_near hu hu0 hq hc hf E (rate he u q c₀) (rate he u q d₀)
  exact ⟨L, hL Q k ε δ q' h x y
    (hcc₀.eventually_abs_rate_sub_lt hu hu0 hq hc₀ (hx.mono fun n hn => hn.1) one_pos)
    (hdd₀.eventually_abs_rate_sub_lt hu hu0 hq hd₀ (hx.mono fun n hn => hn.2) one_pos)⟩

end MonopoleFloer
