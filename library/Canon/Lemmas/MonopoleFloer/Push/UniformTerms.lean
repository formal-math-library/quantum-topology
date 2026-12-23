/-
The terms along trajectories near a hill are near those without it, uniformly in the time.
-/
import Canon.Lemmas.MonopoleFloer.Push.NormalLimits
import Canon.Lemmas.MonopoleFloer.Push.PhaseTurns
import Canon.Lemmas.MonopoleFloer.Push.PointLimits
import Canon.Lemmas.MonopoleFloer.Push.Subsequence
import Canon.Lemmas.MonopoleFloer.Push.TermLimits
import Canon.Lemmas.MonopoleFloer.Signs.PlacedTerms

/-!
# The terms along trajectories near a hill

Let trajectories near smaller and smaller hills converge to a trajectory of the datum without a
hill, uniformly in the time and up to gauge transformations which depend slowly on the time.  Then
the terms of order zero of their linearised equations converge uniformly in the time as well, up to
the change of the equation for the radius.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.Push.eventually_norm_turned_le`: the terms converge.
-/

open scoped Manifold ContDiff BoundedContinuousFunction Topology
open Set Filter Manifold MonopoleFloer
open SeibergWitten (contMDiff_direction)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

attribute [local instance] normedSections innerSections

variable {D : SliceDatum} {p : D.Slice} {σ : BlownUp D.Slice → ℂ} {k : ℝ → ℝ}

/-- The terms of points exist, on the sections over the slice. -/
private theorem exists_pointTerm {c : BlownUp D.Slice} (hc : IsConfiguration D.frame c) :
    ∃ β, D.IsPointTerm c β :=
  (MonopoleFloer.exists_isPointTerm (contMDiff_direction D.isLocalFrameOn _ D.contMDiff_field
    D.field_ne_zero) D.contMDiff_field D.field_ne_zero D.isTame hc).elim fun _ h =>
      ⟨_, isPointTerm_termCongr h⟩

/-- The terms of gauge transforms of points near a hill. -/
private theorem isPointTerm_turnTerm (P : D.Push p σ k) (n : ℕ) (g : D.turns) {c : BlownUp D.Slice}
    (hc : IsConfiguration D.frame c) {β : D.ZeroTerm} (h : (P.datum n).IsPointTerm c β) :
    (P.datum n).IsPointTerm (c.gauge (e := D.frame) D.isLocalFrameOn D.field fun y => (g.1 y : ℂ))
      (turnTerm g β) := by
  obtain ⟨B, hB⟩ := exists_pointTerm (D := P.datum n) (hc.gauge (contMDiff_direction
    D.isLocalFrameOn _ D.contMDiff_field D.field_ne_zero) (coe_mem_gaugeGroup g) D.field_ne_zero)
  have h1 : B = turnTerm g β := (h.carriesTerm (D := P.datum n) g hc hB).eq
    (carriesTerm_turnTerm g β)
  exact h1 ▸ hB

/-- The terms of points which converge, on the sections over the slice. -/
private theorem tendsto_term {c : BlownUp D.Slice} (hc : IsConfiguration D.frame c)
    {x : ℕ → BlownUp D.Slice} (hx : ∀ i, IsConfiguration D.frame (x i))
    (h : TendsToPair D.frame x c) {β : D.ZeroTerm} (hβ : D.IsPointTerm c β) {b : ℕ → D.ZeroTerm}
    (hb : ∀ i, D.IsPointTerm (x i) (b i)) : Tendsto b atTop (𝓝 β) := by
  have hn := contMDiff_direction D.isLocalFrameOn _ D.contMDiff_field D.field_ne_zero
  have h0 {x : BlownUp D.Slice} (hx : IsConfiguration D.frame x) :=
    MonopoleFloer.exists_isPointTerm hn D.contMDiff_field D.field_ne_zero D.isTame hx
  obtain ⟨B, hB⟩ := h0 hc
  choose B' hB' using fun i => h0 (hx i)
  rw [← (isPointTerm_termCongr hB).eq hβ]
  exact (((termCongr D.sectionEquiv).continuous.tendsto B).comp (tendsto_of_isPointTerm
    D.contMDiff_field D.field_ne_zero D.isTame hc (.of_forall hx) h (.of_forall hB') hB)).congr
      fun i => (isPointTerm_termCongr (hB' i)).eq (hb i)

/-- The rates of phases which depend slowly on the time. -/
private theorem eventually_abs_deriv_le {η : ℕ → D.Phase}
    (hη : ∀ r, 0 < r → ∀ᶠ n in atTop, ∀ t,
      fieldNorm D.frame 2 (fun y _ => deriv (fun s => (η n).toFun s y) t, 0) < r) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ t y, |deriv (fun s => (η n).toFun s y) t| ≤ ε := by
  obtain ⟨C, hC, h⟩ := exists_norm_le_fieldNorm D.isLocalFrameOn
  filter_upwards [hη (ε / (C + 1)) (by positivity)] with n hn t y
  have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => deriv (fun s => (η n).toFun s y) t :=
    (contMDiff_deriv_family (η n).contMDiff).comp (contMDiff_const.prodMk contMDiff_id)
  have h2 := (h (fun y _ => deriv (fun s => (η n).toFun s y) t, 0)
    ⟨contMDiff_pi_space.2 fun _ => h1, contMDiff_const⟩ y).1
  have h3 := (norm_le_pi_norm (fun _ : Fin 3 => deriv (fun s => (η n).toFun s y) t) 0).trans h2
  refine h3.trans ((mul_le_mul_of_nonneg_left (hn t).le hC).trans ?_)
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

variable (hk : D.IsHillFor 0 k) (P : D.Push p σ k) {a b : D.BlownUpClass}
  {x y : ∀ n, (P.datum n).BlownUpClass} {γ : ℝ → BlownUp D.Slice} {γ' : ℕ → ℝ → BlownUp D.Slice}
  (hγ : IsTrajectory _ _ _ a b γ)
  (hγ' : ∀ᶠ n in atTop, IsTrajectory _ _ _ (x n) (y n) (γ' n)) {η : ℕ → D.Phase}
  (hη : ∀ m r, 0 < r → ∀ᶠ n in atTop, ∀ t,
    fieldNorm D.frame m (fun y _ => deriv (fun s => (η n).toFun s y) t, 0) < r ∧
    MonopoleFloer.IsNear D.frame m r (γ t) (turnPhase ((η n).toFun t) (γ' n t)))
  {c : ℝ →ᵇ D.ZeroTerm} (hc : ∀ t, D.IsPointTerm (γ t) (c t)) {c' : ℕ → ℝ →ᵇ D.ZeroTerm}

include hk hγ hγ' hη hc

/-- **The terms along trajectories near a hill** are near those along the limit, uniformly in the
time, up to the change of the equation for the radius. -/
theorem Push.eventually_norm_turned_le {b' : ℕ → ℝ →ᵇ D.ZeroTerm}
    (hb' : ∀ᶠ n in atTop, ∀ t, (P.datum n).IsPointTerm (γ' n t) (b' n t))
    (hc' : ∀ n t C, (∀ y, |deriv (fun s => (η n).toFun s y) t| ≤ C) →
      ‖c' n t - turnTerm ((η n).turn t) (b' n t)‖ ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t, ‖c' n t - c t -
      hillRate k ((γ' n t).radius ^ 2 / P.radius n ^ 2) • D.normalTerm (γ t)‖ ≤ ε := by
  have hn := contMDiff_direction D.isLocalFrameOn _ D.contMDiff_field D.field_ne_zero
  have hη' {r : ℝ} := eventually_abs_deriv_le (ε := r) fun r hr =>
    (hη 2 r hr).mono fun n h t => (h t).1
  -- otherwise there are times at which the terms stay apart, and the points there converge
  by_contra h
  obtain ⟨φ, hφ, h1⟩ := extraction_of_frequently_atTop
    ((not_eventually.1 h).and_eventually (hγ'.and hb'))
  simp only [not_forall, not_le] at h1
  choose h1 h2 using h1
  choose t ht using h1
  obtain ⟨c₀, hc₀, ψ, hψ, h3⟩ := hγ.exists_subseq_tendsToPair t
  set n : ℕ → ℕ := fun i => φ (ψ i)
  set s : ℕ → ℝ := fun i => t (ψ i)
  have hn' : StrictMono n := hφ.comp hψ
  have h4 := hn'.tendsto_atTop
  have hx (i : ℕ) : IsConfiguration D.frame (turnPhase ((η (n i)).toFun (s i)) (γ' (n i) (s i))) :=
    ((h2 (ψ i)).1.2.1 _).gauge hn (coe_mem_gaugeGroup ((η (n i)).turn (s i))) D.field_ne_zero
  have h5 : TendsToPair D.frame (fun i => turnPhase ((η (n i)).toFun (s i)) (γ' (n i) (s i))) c₀ :=
    h3.of_isNear D.isLocalFrameOn (fun i => hγ.2.1 _) hx hc₀
      fun m r hr => (h4.eventually (hη m r hr)).mono fun i hi => (hi _).2
  -- so the terms at them have the same limit, up to the change of the equation for the radius
  obtain ⟨β, hβ⟩ := exists_pointTerm hc₀
  have h6 (i : ℕ) := isPointTerm_turnTerm P (n i) ((η (n i)).turn (s i)) ((h2 (ψ i)).1.2.1 (s i))
    ((h2 (ψ i)).2 (s i))
  have h7 : Tendsto (fun i => turnTerm ((η (n i)).turn (s i)) (b' (n i) (s i)) - β -
      hillRate k ((γ' (n i) (s i)).radius ^ 2 / P.radius (n i) ^ 2) • D.normalTerm c₀)
      atTop (𝓝 0) :=
    (P.comp hn').tendsto_pointTerm hk h5 hc₀ (.of_forall hx) hβ (.of_forall h6)
  have h8 := (tendsto_term hc₀ (fun i => hγ.2.1 (s i)) h3 hβ fun i => hc (s i)).sub_const β
  obtain ⟨C, hC, hC'⟩ := exists_norm_le_fieldNorm D.isLocalFrameOn
  have h9 := tendsto_normalTerm (fun i => hγ.2.1 (s i)) hc₀ fun ε hε => by
    have h := (h3.tendsto_fieldNorm 2).const_mul C
    rw [mul_zero] at h
    exact (h.eventually_lt_const hε).mono fun i hi y => ((hC' _ ⟨(hγ.2.1 (s i)).1.1.sub hc₀.1.1,
      (hγ.2.1 (s i)).1.2.sub hc₀.1.2⟩ y).2).trans_lt hi
  obtain ⟨_, _, -, -, hk'⟩ := hk.exists_isHillProfile
  obtain ⟨M, hM⟩ := exists_norm_hillRate_le hk'
  have h10 : IsBoundedUnder (· ≤ ·) atTop (norm ∘ fun i =>
      hillRate k ((γ' (n i) (s i)).radius ^ 2 / P.radius (n i) ^ 2)) :=
    isBoundedUnder_of ⟨M, fun i => hM _ (by positivity)⟩
  have h11 := h9.sub_const (D.normalTerm c₀)
  rw [sub_self] at h8 h11
  have h12 : Tendsto (fun i => c' (n i) (s i) - turnTerm ((η (n i)).turn (s i)) (b' (n i) (s i)))
      atTop (𝓝 0) := Metric.tendsto_nhds.2 fun r hr => by
    filter_upwards [h4.eventually (hη' (half_pos hr))] with i hi
    exact (dist_zero_right _).trans_lt ((hc' _ _ _ (hi (s i))).trans_lt (half_lt_self hr))
  have h13 := ((h12.add h7).sub h8).sub (h10.smul_tendsto_zero h11)
  rw [add_zero, sub_zero, sub_zero] at h13
  obtain ⟨i, hi⟩ := (Metric.tendsto_nhds.1 h13 ε hε).exists
  refine (ht (ψ i)).not_ge (le_trans (le_of_eq ?_) ((dist_zero_right _).symm.trans_lt hi).le)
  congr 1
  rw [smul_sub]
  abel

end FurtherProofs.MonopoleKnot.SliceDatum
