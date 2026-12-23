/-
Phases over the cylinder keep the signs of operators.
-/
import Canon.Lemmas.MonopoleFloer.Push.TurnedLines
import Canon.Lemmas.MonopoleFloer.Signs.PathSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.AppliedTwice

/-!
# Phases keep signs

Gauge transformations `exp (i η)` of the cylinder, for a phase `η` which does not depend on the time
far out, carry operators over the cylinder to such operators.  The signs in normal form stay the
same: `exp (i η)` is the square of `exp (i η / 2)`.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.Phase.earlyTurn`,
  `FurtherProofs.MonopoleKnot.SliceDatum.Phase.lateTurn`: the gauge transformations far out.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.Phase.eventually_eq_early`,
  `FurtherProofs.MonopoleKnot.SliceDatum.Phase.eventually_eq_late`: the terms far out.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsLimitLine.eq_carried`: **phases keep signs**.
-/

open scoped Manifold ContDiff BoundedContinuousFunction Topology
open Set Filter Manifold MeasureTheory MonopoleFloer UniformSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

attribute [local instance] normedSections innerSections

variable {D : SliceDatum}

namespace Phase

variable (η : D.Phase)

theorem contMDiff_early : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ η.early := by
  obtain ⟨t, ht⟩ := η.eventually_early.exists
  exact ht ▸ η.contMDiff_slice t

theorem contMDiff_late : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ η.late := by
  obtain ⟨t, ht⟩ := η.eventually_late.exists
  exact ht ▸ η.contMDiff_slice t

/-- The gauge transformation at early times. -/
def earlyTurn : D.turns := expTurn η.contMDiff_early

/-- The gauge transformation at late times. -/
def lateTurn : D.turns := expTurn η.contMDiff_late

/-- Half of a phase. -/
private def half : D.Phase where
  toFun t y := 2⁻¹ * η.toFun t y
  early y := 2⁻¹ * η.early y
  late y := 2⁻¹ * η.late y
  contMDiff := (contDiff_const.mul contDiff_id).comp_contMDiff η.contMDiff
  eventually_early := η.eventually_early.mono fun t ht => by rw [ht]
  eventually_late := η.eventually_late.mono fun t ht => by rw [ht]

private theorem half_mul_half : η.half.gauge * η.half.gauge = η.gauge :=
  Subtype.ext (funext fun p => (Circle.exp_add _ _).symm.trans (congrArg Circle.exp (by
    change 2⁻¹ * η.toFun p.1 p.2 + 2⁻¹ * η.toFun p.1 p.2 = _
    ring)))

private theorem half_earlyTurn : η.half.earlyTurn * η.half.earlyTurn = η.earlyTurn :=
  Subtype.ext (funext fun y => (Circle.exp_add _ _).symm.trans (congrArg Circle.exp (by
    change 2⁻¹ * η.early y + 2⁻¹ * η.early y = _
    ring)))

private theorem half_lateTurn : η.half.lateTurn * η.half.lateTurn = η.lateTurn :=
  Subtype.ext (funext fun y => (Circle.exp_add _ _).symm.trans (congrArg Circle.exp (by
    change 2⁻¹ * η.late y + 2⁻¹ * η.late y = _
    ring)))

/-- Where the phase does not depend on the time, terms are carried along. -/
private theorem eq_turnTerm {c c' : ℝ →ᵇ D.ZeroTerm} (h : ∀ t C,
      (∀ y, |deriv (fun s => η.toFun s y) t| ≤ C) → ‖c' t - turnTerm (η.turn t) (c t)‖ ≤ C) {t : ℝ}
    {f : D.Slice → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (ht : ∀ᶠ s in 𝓝 t, η.toFun s = f) :
    c' t = turnTerm (expTurn hf) (c t) := by
  have h1 : η.turn t = expTurn hf :=
    Subtype.ext (funext fun y => congrArg (fun f : D.Slice → ℝ => Circle.exp (f y)) ht.self_of_nhds)
  rw [← h1, ← sub_eq_zero, ← norm_le_zero_iff]
  refine h t 0 fun y => ?_
  have h2 : (fun s => η.toFun s y) =ᶠ[𝓝 t] fun _ => f y := ht.mono fun s hs => congrFun hs y
  rw [h2.deriv_eq, deriv_const, abs_zero]

section

variable {c c' : ℝ →ᵇ D.ZeroTerm} (h : ∀ t C, (∀ y, |deriv (fun s => η.toFun s y) t| ≤ C) →
  ‖c' t - turnTerm (η.turn t) (c t)‖ ≤ C)

include h

/-- At early times the terms are carried along by one gauge transformation. -/
theorem eventually_eq_early : ∀ᶠ t in atBot, turnTerm η.earlyTurn (c t) = c' t := by
  obtain ⟨R, hR⟩ := eventually_atBot.1 η.eventually_early
  filter_upwards [eventually_lt_atBot R] with t ht
  exact (η.eq_turnTerm h η.contMDiff_early
    ((eventually_lt_nhds ht).mono fun s hs => hR s hs.le)).symm

/-- At late times the terms are carried along by one gauge transformation. -/
theorem eventually_eq_late : ∀ᶠ t in atTop, turnTerm η.lateTurn (c t) = c' t := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 η.eventually_late
  filter_upwards [eventually_gt_atTop R] with t ht
  exact (η.eq_turnTerm h η.contMDiff_late
    ((eventually_gt_nhds ht).mono fun s hs => hR s hs.le)).symm

end

/-- **Gauge transformations which depend on the time** carry operators with limits to such
operators. -/
theorem comp_comp_mem_lines {β₀ β₁ : D.ZeroTerm}
    {K : D.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume}
    (hK : K ∈ D.lines (-1) (by norm_num) β₀ β₁) :
    (turnLp η.gauge).toContinuousLinearEquiv.toContinuousLinearMap ∘L K ∘L
      (turnJets D.spinc η.gauge).symm.toContinuousLinearMap ∈
        D.lines (-1) (by norm_num) (turnTerm η.lateTurn β₀) (turnTerm η.earlyTurn β₁) := by
  obtain ⟨c, h₀, h₁, rfl⟩ := hK
  obtain ⟨c', h1, h2⟩ := η.exists_line_turnJets c
  have h3 : Tendsto (fun t : ℝ => -1 * t) atBot atTop :=
    tendsto_neg_atBot_atTop.congr fun t => (neg_one_mul t).symm
  have h4 : Tendsto (fun t : ℝ => -1 * t) atTop atBot :=
    tendsto_neg_atTop_atBot.congr fun t => (neg_one_mul t).symm
  refine ⟨c', (((continuous_turnTerm _).tendsto _).comp h₀).congr'
    (h3.eventually (η.eventually_eq_late h2)), (((continuous_turnTerm _).tendsto _).comp h₁).congr'
      (h4.eventually (η.eventually_eq_early h2)), ContinuousLinearMap.ext fun v => ?_⟩
  have h5 := h1 ((turnJets D.spinc η.gauge).symm v)
  rw [ContinuousLinearEquiv.apply_symm_apply] at h5
  exact h5.symm

end Phase

private theorem coeFn_turnJets (g : boundedGaugeGroup D.metric.cylinder)
    (u : D.spinc.pairs.jets) : D.spinc.pairs.jetValue (turnJets D.spinc g u)
      =ᵐ[D.metric.cylinder.volume] fun p => turnPair (g.1 p) (D.spinc.pairs.jetValue u p) := by
  rw [jetValue_turnJets]
  exact coeFn_turnLp g _

private theorem coeFn_jetTurns (g : D.turns) (u : D.spinc.pairs.jets) :
    D.spinc.pairs.jetValue (D.jetTurns g u) =ᵐ[D.metric.cylinder.volume] fun p =>
      turnPair (g.1 p.2) (D.spinc.pairs.jetValue u p) :=
  coeFn_turnJets (D.constantTurn g) u

/-- The action on pairs respects the cuts at early times. -/
private theorem eventually_isCarried (η : D.Phase) (a : ℝ) : ∀ᶠ b in atTop,
    (D.cuts (-1) (by norm_num) a b).IsCarried (D.cuts (-1) (by norm_num) a b)
      (turnJets D.spinc η.gauge) (turnLp η.gauge).toContinuousLinearEquiv
      ((turnJets D.spinc η.gauge).prodCongr (D.jetTurns η.earlyTurn))
      ((turnLp η.gauge).toContinuousLinearEquiv.prodCongr (D.lpTurns η.earlyTurn)) := by
  obtain ⟨R, hR⟩ := eventually_atBot.1 η.eventually_early
  have h1 (p : ℝ × D.Slice) (hp : -R < -1 * p.1) : turnPair (η.gauge.1 p) =
      turnPair (η.earlyTurn.1 p.2) :=
    congrArg (fun f : D.Slice → ℝ => turnPair (Circle.exp (f p.2))) (hR p.1 (by linarith))
  have h2 := MetricFrame.End.eventually_isCarried_laterPieces
    (Ψ := D.metric.cylinderEnd (-1) (by norm_num)) (F₀ := D.spinc.pairs) (W := PairSpace)
    D.isIdentification_pairs
    (a := turnJets D.spinc η.gauge) (a₀ := D.jetTurns η.earlyTurn)
    (b := (turnLp η.gauge).toContinuousLinearEquiv) (b₀ := D.lpTurns η.earlyTurn)
    (A := fun p => turnPair (η.gauge.1 p)) (B := fun p => turnPair (η.gauge.1 p))
    (A₀ := fun y => turnPair (η.earlyTurn.1 y)) (B₀ := fun y => turnPair (η.earlyTurn.1 y))
    (coeFn_turnJets η.gauge) (coeFn_turnLp η.gauge) (coeFn_jetTurns η.earlyTurn)
    (coeFn_lpTurns η.earlyTurn) (R := -R) (fun p hp => ⟨h1 p hp, h1 p hp⟩) a
  exact h2

variable {ρ : D.Limit → D.Limit →
    BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
  (hρ : D.IsLimitLine ρ)

include hρ

/-- **Gauge transformations which depend on the time** keep the signs. -/
theorem IsLimitLine.eq_carried (η : D.Phase) {s t : D.Limit} {p q : ℕ}
    {S : D.spinc.pairs.jets × (Fin p → ℝ) →L[ℝ]
      Lp PairSpace 2 D.metric.cylinder.volume × (Fin q → ℝ)}
    (hS : corner S ∈ D.lines (-1) (by norm_num) s.term t.term) (hi : S.IsInvertible) :
    ρ (η.lateTurn • s) (η.earlyTurn • t) (carried (turnJets D.spinc η.gauge)
      (turnLp η.gauge).toContinuousLinearEquiv S) = ρ s t S := by
  have h1 := hρ.eq_carried_carried (a₁ := turnJets D.spinc η.half.gauge)
    (b₁ := (turnLp η.half.gauge).toContinuousLinearEquiv) (u := η.half.lateTurn)
    (v := η.half.earlyTurn) (isLineAction (-1) (by norm_num) Limit.carriesTerm_smul)
    (fun r s t => .of_forall fun a => isGlueing_limits a.1 r s t)
    (fun r s T hT => by
      rw [Limit.term_smul, Limit.term_smul]
      exact η.half.comp_comp_mem_lines hT)
    (.of_forall fun a => eventually_isCarried η.half a.1)
    (ContinuousLinearEquiv.ext (funext fun J => (turnJets_mul _ _ J).symm.trans
      ((congrArg (turnJets D.spinc · J) (mul_comm _ _)).trans (turnJets_mul _ _ J))))
    (ContinuousLinearEquiv.ext (funext fun f => (turnLp_mul _ _ f).symm.trans
      ((congrArg (turnLp · f) (mul_comm _ _)).trans (turnLp_mul _ _ f)))) hS hi
  have h2 : turnJets D.spinc η.half.gauge * turnJets D.spinc η.half.gauge =
      turnJets D.spinc η.gauge := ContinuousLinearEquiv.ext (funext fun J =>
    (turnJets_mul _ _ J).symm.trans (congrArg (turnJets D.spinc · J) η.half_mul_half))
  have h3 : (turnLp η.half.gauge).toContinuousLinearEquiv *
      (turnLp η.half.gauge).toContinuousLinearEquiv =
        ((turnLp η.gauge).toContinuousLinearEquiv : Lp PairSpace 2 D.metric.cylinder.volume ≃L[ℝ]
          Lp PairSpace 2 D.metric.cylinder.volume) := ContinuousLinearEquiv.ext (funext fun f =>
    (turnLp_mul _ _ f).symm.trans (congrArg (turnLp · f) η.half_mul_half))
  rw [smul_smul, smul_smul, η.half_lateTurn, η.half_earlyTurn] at h1
  rw [← h2, ← h3]
  exact h1

end FurtherProofs.MonopoleKnot.SliceDatum
