/-
The rates of the critical classes near small hills.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.RateLimits
import Canon.Lemmas.MonopoleFloer.Push.GaugeLimits
import Canon.Lemmas.MonopoleFloer.Push.Nearby

/-!
# The rates of lifts

The rate `Λ` is continuous on the blow-up.  So the rates of the lifts of a critical class tend to
the rate of the class.

## Main results

* `MonopoleFloer.TendsToPair.eventually_abs_rate_sub_lt`: classes with convergent representatives.
* `FurtherProofs.MonopoleKnot.SliceDatum.Push.IsLiftIn.eventually_exists_isRepresentedBy`: lifts.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter MonopoleFloer

noncomputable section

/-- **The rates of a convergent sequence of critical points** tend to that of the limit. -/
theorem MonopoleFloer.TendsToPair.eventually_abs_rate_sub_lt {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
    {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {q : Field Y → Field Y}
    (hq : IsTame he u q) {q' : ℕ → Field Y → Field Y} {x : ∀ n, CriticalClass he u (q' n)}
    {c : ℕ → BlownUp Y} {c₀ : BlownUp Y} (h : TendsToPair e c c₀) (hc₀ : IsConfiguration e c₀)
    (hx : ∀ᶠ n in atTop, (x n).IsRepresentedBy he u (q' n) (c n)) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, ∀ d, (x n).IsRepresentedBy he u (q' n) d →
      |rate he u q d - rate he u q c₀| < r := by
  filter_upwards [hx, (h.tendsto_rate hu hu0 hq (hx.mono fun n hn => hn.1.1) hc₀).eventually
    (Metric.ball_mem_nhds _ hr)] with n hn h1 d hd
  obtain ⟨g, hg, rfl⟩ := hn.areGaugeEquivalent hu0 hd
  rwa [rate_gauge hu hu0 hq hg hn.1.1.1]

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum}

/-- A hill which is higher and deeper than needed. -/
theorem IsHillFor.mono {R R' : ℝ} {k : ℝ → ℝ} (h : D.IsHillFor R k) (hR : R' ≤ R) :
    D.IsHillFor R' k where
  exists_isHillProfile := by
    obtain ⟨C, K, hC, hK, hk⟩ := h.exists_isHillProfile
    exact ⟨C, K, hR.trans hC, hR.trans hK, hk⟩
  rate_ne := h.rate_ne

/-- **Lifts have representatives** on and beyond the inner slope, with rates near that of the
class. -/
theorem Push.IsLiftIn.eventually_exists_isRepresentedBy {p : D.Slice} {σ : BlownUp D.Slice → ℂ}
    {k : ℝ → ℝ} {P : D.Push p σ k} {I : Set ℝ} {x : ∀ n, (P.datum n).BlownUpClass}
    {a : D.BlownUpClass} (h : P.IsLiftIn I x a) (hI : I ⊆ Ioi (1 / 4)) {R : ℝ}
    (hR : ∀ c, a.IsRepresentedBy _ _ _ c → rate D.isLocalFrameOn D.field D.perturbation c < R) :
    ∀ᶠ n in atTop, ∃ c, (x n).IsRepresentedBy _ _ _ c ∧ P.radius n / 2 ≤ c.radius ∧
      rate D.isLocalFrameOn D.field D.perturbation c ≤ R := by
  obtain ⟨c, c₀, h₀, hc, hx⟩ := h
  filter_upwards [hx, (hc.tendsto_rate D.contMDiff_field D.field_ne_zero D.isTame
    (hx.mono fun n hn => hn.1.1.1) h₀.1.1).eventually_lt_const (hR c₀ h₀)] with n hn h1
  refine ⟨c n, hn.1, ?_, h1.le⟩
  have h2 := P.isPush.pos n
  have h3 := hI hn.2
  rw [mem_Ioi, lt_div_iff₀ (by positivity)] at h3
  exact le_of_sq_le_sq (by linarith) hn.1.1.1.2.1

end FurtherProofs.MonopoleKnot.SliceDatum
