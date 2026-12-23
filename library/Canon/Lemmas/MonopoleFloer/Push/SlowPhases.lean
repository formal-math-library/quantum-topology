/-
Gauge transformations which move the trajectories near a hill to their limit.
-/
import Canon.Lemmas.MonopoleFloer.Push.EndPhases
import Canon.Lemmas.MonopoleFloer.Push.PathPhases

/-!
# Slow gauge transformations near a hill

If trajectories near a hill tend to a trajectory of the datum without a hill, then they are near it
after gauge transformations which depend slowly on the time.  These are fixed far out, where they
move the ends to given representatives of the classes.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.Push.exists_phase`: the gauge transformations.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold MonopoleFloer
open FarTopology.InstantonClosed (contMDiff_slice)
open SeibergWitten (contMDiff_direction)

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {p : D.Slice} {σ : BlownUp D.Slice → ℂ} {k : ℝ → ℝ}

/-- **Paths which tend to a path are near it after gauge transformations which depend slowly on the
time.** -/
theorem Push.exists_phase (hk : D.IsHillFor 0 k) (P : D.Push p σ k) {a b : D.BlownUpClass}
    {x y : ∀ n, (P.datum n).BlownUpClass} {γ : ℝ → BlownUp D.Slice}
    {γ' : ℕ → ℝ → BlownUp D.Slice} (hγ : IsTrajectory _ _ _ a b γ)
    (hγ' : ∀ᶠ n in atTop, IsTrajectory _ _ _ (x n) (y n) (γ' n))
    (h : MonopoleFloer.TendsToPath D.isLocalFrameOn D.field γ' γ) {c d : BlownUp D.Slice}
    (h₀ : TendsToPoint D.frame atBot γ c) (h₁ : TendsToPoint D.frame atTop γ d)
    {c' d' : ℕ → BlownUp D.Slice} (hc : TendsToPair D.frame c' c) (hd : TendsToPair D.frame d' d)
    (hx : ∀ᶠ n in atTop, (x n).IsRepresentedBy _ _ _ (c' n))
    (hy : ∀ᶠ n in atTop, (y n).IsRepresentedBy _ _ _ (d' n)) :
    ∃ (g : ℕ → D.Slice → ℂ) (η : ℕ → D.Phase),
      (∀ n, g n ∈ gaugeGroup D.Slice ∧ (η n).early = 0) ∧
      (∀ᶠ n in atTop,
        TendsToPoint D.frame atBot (fun t => (γ' n t).gauge D.isLocalFrameOn D.field (g n)) (c' n) ∧
        TendsToPoint D.frame atTop (fun t =>
          turnPhase (η n).late ((γ' n t).gauge D.isLocalFrameOn D.field (g n))) (d' n)) ∧
      ∀ m r, 0 < r → ∀ᶠ n in atTop, ∀ t,
        fieldNorm D.frame m (fun y _ => deriv (fun s => (η n).toFun s y) t, 0) < r ∧
        MonopoleFloer.IsNear D.frame m r (γ t)
          (turnPhase ((η n).toFun t) ((γ' n t).gauge D.isLocalFrameOn D.field (g n))) := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hn := contMDiff_direction D.isLocalFrameOn D.field hu hu0
  have hexp {f : D.Slice → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
      (fun y => Complex.exp (f y * Complex.I)) ∈ gaugeGroup D.Slice := by
    simpa only [one_mul] using exp_mem_gaugeGroup hf 1
  obtain ⟨G, ζ, hG, hnear⟩ := P.exists_slow_phase hk hγ hγ' h
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hγ'.and (hx.and hy))
  have hN' (n : ℕ) := hN (n + N) le_add_self
  have hend {q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
      {x : MonopoleFloer.CriticalClass D.isLocalFrameOn D.field q} {l : Filter ℝ}
      {δ : ℝ → BlownUp D.Slice} (hδ : ∀ t, IsConfiguration D.frame (δ t))
      (h : ∃ c, x.IsRepresentedBy _ _ _ c ∧ TendsToPoint D.frame l δ c) {c : BlownUp D.Slice}
      (hc : x.IsRepresentedBy _ _ _ c) : ∃ v ∈ gaugeGroup D.Slice,
        TendsToPoint D.frame l (fun t => (δ t).gauge D.isLocalFrameOn D.field v) c := by
    obtain ⟨e, he, h1⟩ := h
    obtain ⟨v, hv, rfl⟩ := CriticalClass.IsRepresentedBy.areGaugeEquivalent hu0 he hc
    exact ⟨v, hv, h1.gauge hn hv (fun t => (hδ t).1) he.1.1.1⟩
  choose v hv hv' using fun n => hend (hN' n).1.2.1 (hN' n).1.2.2.2.1 (hN' n).2.1
  choose w hw hw' using fun n => hend (hN' n).1.2.1 (hN' n).1.2.2.2.2 (hN' n).2.2
  obtain ⟨c₀, hc₀, h2⟩ := hγ.2.2.2.1
  obtain ⟨d₀, hd₀, h3⟩ := hγ.2.2.2.2
  obtain rfl := h2.unique h₀
  obtain rfl := h3.unique h₁
  have hN1 := tendsto_add_atTop_nat N
  obtain ⟨η, L, hη, hL, hηn⟩ := exists_end_phases D.isLocalFrameOn hu hu0 hγ h₀ h₁ hc₀.1.1
    hd₀.1.1 (fun n => (hN' n).1.2.1) (fun n => (hG (n + N)).1) (fun n => (hG (n + N)).2)
    (fun m r hr => hN1.eventually (hnear m r hr)) (fun n => (hN' n).2.1.1.1)
    (fun n => (hN' n).2.2.1.1) (hc.comp hN1) (hd.comp hN1) hv hw hv' hw'
  have hLs (n : ℕ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (L n) := by
    obtain ⟨t, ht⟩ := (hη n).2.2.exists
    exact ht ▸ contMDiff_slice (hη n).1 t
  refine ⟨fun n => v (n - N), fun n => ⟨η (n - N), 0, L (n - N), (hη _).1, (hη _).2.1, (hη _).2.2⟩,
    fun n => ⟨hv _, rfl⟩, ?_, fun m r hr => ?_⟩
  · rw [← map_add_atTop_eq_nat N, eventually_map]
    simp only [Nat.add_sub_cancel]
    filter_upwards [hL] with n h4
    refine ⟨hv' n, ?_⟩
    simp only [turnPhase, gauge_gauge_point hu0 (hexp (hLs n)) (hv n), h4]
    exact hw' n
  · rw [← map_add_atTop_eq_nat N, eventually_map]
    simp only [Nat.add_sub_cancel]
    filter_upwards [hηn m r hr] with n h4 t
    refine ⟨(h4 t).1, ?_⟩
    rw [turnPhase, gauge_gauge_point hu0 (hexp (contMDiff_slice (hη n).1 t)) (hv n)]
    exact (h4 t).2

end FurtherProofs.MonopoleKnot.SliceDatum
