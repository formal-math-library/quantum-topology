/-
Limits of trajectories between lifts, and of those of one datum.
-/
import Canon.Lemmas.MonopoleFloer.Limits.TrajectoryLimits
import Canon.Lemmas.MonopoleFloer.Push.RateBounds

/-!
# Limits of trajectories between lifts

Trajectories between two critical classes, or between their lifts near small hills, subconverge up
to gauge transformations after translations.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_subseq`: trajectories of one datum.
* `FurtherProofs.MonopoleKnot.SliceDatum.Push.exists_subseq`: **trajectories between lifts**.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} (hf : HasFlatConnection D.isLocalFrameOn D.field)
  (ha : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation) {a b : D.BlownUpClass}

include hf ha

/-- **Limits of trajectories** between two classes. -/
theorem exists_subseq {γ : ℕ → ℝ → BlownUp D.Slice} (hγ : ∀ i, IsTrajectory _ _ _ a b (γ i))
    {I : Set ℝ} (hI : I = univ ∨ I = {0} ∧ ∀ i t, (γ i t).radius = 0) :
    (∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ (a' b' : D.BlownUpClass) (γ₀ : ℝ → BlownUp D.Slice),
      IsTrajectory _ _ _ a' b' γ₀ ∧ (∀ t, (γ₀ t).radius ∈ I) ∧ Reaches I a a' ∧ Reaches I b' b ∧
      (∃ g : ℕ → D.Slice → ℂ, (∀ i, g i ∈ gaugeGroup D.Slice) ∧
        TendsToPair D.frame (fun i => (γ (ψ i) 0).gauge D.isLocalFrameOn D.field (g i)) (γ₀ 0)) ∧
      (a' = a → b' = b →
        MonopoleFloer.TendsToPath D.isLocalFrameOn D.field (fun i => γ (ψ i)) γ₀)) ∧
    (a ≠ b → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ (s : ℕ → ℝ) (a' b' : D.BlownUpClass)
      (γ₀ : ℝ → BlownUp D.Slice), IsTrajectory _ _ _ a' b' γ₀ ∧
      ¬ IsConstantModuloGauge D.isLocalFrameOn D.field γ₀ ∧ (∀ t, (γ₀ t).radius ∈ I) ∧
      Reaches I a a' ∧ Reaches I b' b ∧ (a' = a → b' = b →
        MonopoleFloer.TendsToPath D.isLocalFrameOn D.field (fun i t => γ (ψ i) (t + s i)) γ₀)) := by
  obtain ⟨B, hB, -⟩ := exists_abs_rate_le hf ha a b
  obtain ⟨⟨c, hc⟩, rfl⟩ := Quot.exists_rep a
  obtain ⟨⟨d, hd⟩, rfl⟩ := Quot.exists_rep b
  obtain ⟨Q, -⟩ := D.isTame.exists_tameFamily
  have h : TendsToPerturbation Q 0 D.perturbation 0 (fun n => 1 / ((n : ℝ) + 1))
      fun _ => D.perturbation :=
    ⟨contDiff_const, fun _ _ => rfl, tendsto_const_nhds, fun n => Nat.one_div_pos_of_nat,
      tendsto_one_div_add_atTop_nhds_zero_nat, fun n => by
        funext x
        simp [radialTerm]⟩
  exact h.exists_subseq_isTrajectory D.contMDiff_field D.field_ne_zero D.isTame ha.1 hf
    (c₀ := c) (d₀ := d) ⟨hc, rfl⟩ ⟨hd, rfl⟩
    (tendsToPair_const (he := D.isLocalFrameOn) hc.1.1)
    (tendsToPair_const (he := D.isLocalFrameOn) hd.1.1) (.of_forall fun _ => ⟨hc, rfl⟩)
    (.of_forall fun _ => ⟨hd, rfl⟩) hγ (.of_forall fun n => hB _ (hγ n))
    (hI.imp_right fun hI => ⟨hI.1, fun r hr => .of_forall fun n t => (hI.2 n t).trans_le hr.le⟩)

/-- **Limits of trajectories between lifts.** -/
theorem Push.exists_subseq {p : D.Slice} {σ : BlownUp D.Slice → ℂ} {k : ℝ → ℝ}
    (hk : D.IsHillFor 0 k) {P : D.Push p σ k} {x y : ∀ n, (P.datum n).BlownUpClass}
    (hx : P.IsLiftIn univ x a) (hy : P.IsLiftIn univ y b) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {γ : ℕ → ℝ → BlownUp D.Slice} (hγ : ∀ i, IsTrajectory _ _ _ (x (φ i)) (y (φ i)) (γ i))
    {I : Set ℝ} (hI : I = univ ∨ I = {0} ∧ ∀ i t, (γ i t).radius ≤ P.radius (φ i)) :
    (∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ (a' b' : D.BlownUpClass) (γ₀ : ℝ → BlownUp D.Slice),
      IsTrajectory _ _ _ a' b' γ₀ ∧ (∀ t, (γ₀ t).radius ∈ I) ∧ Reaches I a a' ∧ Reaches I b' b ∧
      (∃ g : ℕ → D.Slice → ℂ, (∀ i, g i ∈ gaugeGroup D.Slice) ∧
        TendsToPair D.frame (fun i => (γ (ψ i) 0).gauge D.isLocalFrameOn D.field (g i)) (γ₀ 0)) ∧
      (a' = a → b' = b →
        MonopoleFloer.TendsToPath D.isLocalFrameOn D.field (fun i => γ (ψ i)) γ₀)) ∧
    (a ≠ b → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ (s : ℕ → ℝ) (a' b' : D.BlownUpClass)
      (γ₀ : ℝ → BlownUp D.Slice), IsTrajectory _ _ _ a' b' γ₀ ∧
      ¬ IsConstantModuloGauge D.isLocalFrameOn D.field γ₀ ∧ (∀ t, (γ₀ t).radius ∈ I) ∧
      Reaches I a a' ∧ Reaches I b' b ∧ (a' = a → b' = b →
        MonopoleFloer.TendsToPath D.isLocalFrameOn D.field (fun i t => γ (ψ i) (t + s i)) γ₀)) := by
  obtain ⟨B, -, hB⟩ := exists_abs_rate_le hf ha a b
  obtain ⟨C, K, -, -, hk'⟩ := hk.exists_isHillProfile
  replace hB := hB P x y hk hx hy
  obtain ⟨c, c₀, hc₀, hc, hxc⟩ := hx
  obtain ⟨d, d₀, hd₀, hd, hyd⟩ := hy
  exact ((P.tendsToPerturbation hk').comp hφ.tendsto_atTop).exists_subseq_isTrajectory
    D.contMDiff_field D.field_ne_zero D.isTame ha.1 hf hc₀ hd₀
    ⟨fun m => (hc.tendsto_fieldNorm m).comp hφ.tendsto_atTop,
      hc.tendsto_radius.comp hφ.tendsto_atTop⟩
    ⟨fun m => (hd.tendsto_fieldNorm m).comp hφ.tendsto_atTop,
      hd.tendsto_radius.comp hφ.tendsto_atTop⟩
    ((hφ.tendsto_atTop.eventually hxc).mono fun n hn => hn.1)
    ((hφ.tendsto_atTop.eventually hyd).mono fun n hn => hn.1) hγ
    ((hφ.tendsto_atTop.eventually hB).mono fun n hn => hn _ (hγ n))
    (hI.imp_right fun hI => ⟨hI.1, fun r hr => ((P.isPush.tendsto.comp
      hφ.tendsto_atTop).eventually_le_const hr).mono fun n hn t => (hI.2 n t).trans hn⟩)

end FurtherProofs.MonopoleKnot.SliceDatum
