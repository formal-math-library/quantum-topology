/-
Trajectories near a given one have the same ends.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.RateLimits
import Canon.Lemmas.MonopoleFloer.Push.EndLimits
import Canon.Lemmas.MonopoleFloer.Push.GaugeLimits
import Canon.Lemmas.MonopoleFloer.Reducible.FiniteClasses

/-!
# The ends of nearby trajectories

If the critical points are not degenerate, then their classes are isolated.  So trajectories which
converge have the ends of the limit, from some index on.

## Main results

* `MonopoleFloer.TendsToPair.eventually_eq`: critical classes are isolated.
* `MonopoleFloer.TendsToPath.eventually_isTrajectory`: the ends of nearby trajectories.
-/

open scoped Manifold ContDiff Topology
open Filter Set Manifold FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  (hN : ∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c)

include hu hu0 hq hN

/-- **Critical classes are isolated**: those of critical points which tend to a critical point are
the class of this point. -/
theorem TendsToPair.eventually_eq {c : ℕ → BlownUp Y} {c₀ : BlownUp Y} (h : TendsToPair e c c₀)
    {a : ℕ → CriticalClass he u q} {a₀ : CriticalClass he u q} (hc₀ : a₀.IsRepresentedBy he u q c₀)
    (hc : ∀ᶠ n in atTop, (a n).IsRepresentedBy he u q (c n)) : ∀ᶠ n in atTop, a n = a₀ := by
  have h1 := (h.tendsto_rate hu hu0 hq (hc.mono fun n h => h.1.1) hc₀.1.1).abs
  have h2 := (finite_criticalClass hu hu0 hq hN (|rate he u q c₀| + 1)).eventually_all (l := atTop)
    (p := fun s (n : ℕ) => a n = s → s = a₀)
  have h3 := h2.2 fun s hs => by
    by_contra h3
    obtain ⟨c₁, hc₁, -⟩ := hs
    have h4 := h.areGaugeEquivalent (he := he) (u := u) hu hu0 (tendsToPair_const (he := he)
      hc₁.1.1.1) hc₀.1.1.1 hc₁.1.1.1 (((not_eventually.1 h3).and_eventually hc).mono
        fun n ⟨h4, h5⟩ => by
          obtain ⟨rfl, -⟩ := Classical.not_imp.1 h4
          exact ⟨h5.1.1.1, h5.areGaugeEquivalent hu0 hc₁⟩)
    obtain ⟨g, hg, rfl⟩ := h4
    refine h3 (.of_forall fun n _ => ?_)
    exact hc₁.unique (hc₀.gauge hu hu0 hq hg)
  filter_upwards [h3, hc, h1.eventually_le_const (lt_add_one _)] with n h4 h5 h6
  exact h4 _ ⟨_, h5, h6⟩ rfl

/-- **Trajectories which converge** have the ends of the limit. -/
theorem TendsToPath.eventually_isTrajectory {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y}
    (hγ : IsTrajectory he u q a b γ) {γ' : ℕ → ℝ → BlownUp Y} (h : TendsToPath he u γ' γ)
    (hγ' : ∀ᶠ n in atTop, ∃ a b : CriticalClass he u q, IsTrajectory he u q a b (γ' n)) :
    ∀ᶠ n in atTop, IsTrajectory he u q a b (γ' n) := by
  have h1 (n : ℕ) : ∃ a' b' : CriticalClass he u q,
      (∃ a b : CriticalClass he u q, IsTrajectory he u q a b (γ' n)) →
        IsTrajectory he u q a' b' (γ' n) := by
    by_cases h : ∃ a b : CriticalClass he u q, IsTrajectory he u q a b (γ' n)
    · exact h.imp fun a h => h.imp fun b h _ => h
    · exact ⟨a, b, fun h' => absurd h' h⟩
  choose a' b' h1 using h1
  have h2 := hγ'.mono h1
  obtain ⟨⟨c, c₀, hc₀, hc, h3⟩, d, d₀, hd₀, hd, h4⟩ :=
    h.exists_tendsToPair hu hu0 hq (fun _ => hq) hγ h2
  filter_upwards [h2, hc.eventually_eq hu hu0 hq hN hc₀ (h3.mono fun n h => h.1),
    hd.eventually_eq hu hu0 hq hN hd₀ (h4.mono fun n h => h.1)] with n h5 h6 h7
  rwa [h6, h7] at h5

end MonopoleFloer
