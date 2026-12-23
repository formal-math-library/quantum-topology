/-
Gauge transformations and the official signs of ends.
-/
import Canon.Lemmas.MonopoleFloer.Signs.OfficialSums
import Canon.Lemmas.MonopoleFloer.Signs.OppositeTurns
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.StaticPairs
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TurnedEnds

/-!
# Gauge transformations and the signs of ends

Operators over a line stand beside the adjoints of the linearised monopole equations, which are read
backwards.  If gauge transformations carry a limit of the equations along, then the official signs
of these direct sums do not jump.  A gauge transformation carries a whole path of limits to another
one, and both have the same sign beside a partner.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.AreEndSigns.isStaticSign`: **these signs do not jump.**
* `FurtherProofs.MonopoleKnot.SliceDatum.AreEndSigns.eq_of_isTurnedEnd`: **the signs of gauge
  transforms** beside a partner.
-/

open ContinuousLinearMap (adjoint)
open MeasureTheory UniformSpace
open FurtherProofs.InstantonKnot
open FarTopology.InstantonClosed.Cylinder (completionCongr)
open private injective_opposite denseRange_opposite from
  Canon.Lemmas.MonopoleFloer.Signs.OppositeTurns

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {β : D.ZeroTerm} {ρ : D.Limit → D.Limit →
    BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
  {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  {𝓛 : Type*} {R₁ : PathOperator H₁} {β₁ : 𝓛 → H₁ →L[ℝ] H₁}
  {σ₁ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H₁) (SquarePaths H₁)}
  {τ₀ : 𝓛 × D.Limit → 𝓛 × D.Limit →
    BorderFunction (SquarePaths (WithLp 2 (H₁ × Completion (SmoothSection D.pairs))))
      (SquarePaths (WithLp 2 (H₁ × Completion (SmoothSection D.pairs))))}

/-- **The official signs of ends do not jump** if gauge transformations carry a limit along. -/
theorem AreEndSigns.isStaticSign (h : D.AreEndSigns β ρ R₁ β₁ σ₁ τ₀) (hρ : D.IsLimitLine ρ)
    {u : unitInterval → D.turns} (hu0 : u 0 = 1)
    (hu : Continuous fun p : unitInterval × D.Slice => ((u p.1).1 p.2 : ℂ)) (l : 𝓛) {s : D.Limit}
    (hs : Continuous fun z => Limit.term (u z • s)) :
    IsStaticSign 1 (greenSum R₁ (adjoint (oppositeOperator (D.green β))))
      (fun z => termSum (β₁ l) (adjoint (β - Limit.term (u z • s)))) (τ₀ (l, s) (l, u 1 • s)) := by
  refine h.elim fun hβ h => h.elim fun σ h => h.elim fun hσ h => ?_
  have h0 : Continuous fun z => β - Limit.term (u z • s) := continuous_const.sub hs
  refine h.isStaticSign (H₂ := Completion (SmoothSection D.pairs)) (x := (l, s))
    (x' := (l, u 1 • s)) rfl rfl h0 ?_ rfl (fun z => ?_) fun {d υ} hυ => ?_
  · rw [hu0, one_smul]
  · exact h.isGreenLine_right.isInvertible (l, u z • s)
  · let b : D.ComplexTerm := Classical.arbitrary _
    let y : 𝓛 × D.Limit := (l, .inr b)
    let y' : 𝓛 × D.Limit := (l, u 1 • .inr b)
    exact hσ.isStaticSign_adjoint hβ (𝓛 := 𝓛 × D.Limit) (ℓ := Prod.snd) (x := (l, s))
      (x' := (l, u 1 • s)) (y := y) (y' := y') (b := b) hρ hυ hu0 hu hs rfl rfl rfl

/-! ### Images of ends -/

section Turned

variable {H₁ H' : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H'] {R₁ : PathOperator H₁}
  {R' : PathOperator H'} {β₁ : 𝓛 → H₁ →L[ℝ] H₁} {𝓜 : Type*} {β' : 𝓜 → H' →L[ℝ] H'}
  {σ₁ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H₁) (SquarePaths H₁)}
  {τ₀ : 𝓛 × D.Limit → 𝓛 × D.Limit →
    BorderFunction (SquarePaths (WithLp 2 (H₁ × Completion (SmoothSection D.pairs))))
      (SquarePaths (WithLp 2 (H₁ × Completion (SmoothSection D.pairs))))}
  {τ' : 𝓜 → 𝓜 → BorderFunction (SquarePaths H') (SquarePaths H')} {τ J C E}
  {s s' : MovedEnd H₁ (Completion (SmoothSection D.pairs))} {κ : ℝ}

omit [CompleteSpace H₁] in
/-- **Gauge transformations carry ends to ends.** -/
theorem exists_isTurnedEnd (u : D.turns) (β : D.ZeroTerm)
    (s : MovedEnd H₁ (Completion (SmoothSection D.pairs))) :
    ∃ s', IsTurnedEnd (turnValues u) ((turnTerm u β - β) ∘L turnValues u) s s' ∧
      ∀ t : D.Limit, s.start = β - t.term → s'.start = β - Limit.term (u • t) := by
  obtain ⟨s', h, h'⟩ := InstantonKnot.exists_isTurnedEnd
    (H₂ := Completion (SmoothSection D.pairs)) (completionCongr (D.turnSection u))
    (g := turnValues u) (fun _ => rfl) ((turnTerm u β - β) ∘L turnValues u) s
  exact ⟨s', h, fun t ht => h' (ht ▸ turnValues_comp_opposite u t)⟩

/-- **The official signs of ends and gauge transformations**: the sign beside a partner stays the
same, if both complex structures agree where the gauge transformation is not one. -/
theorem AreEndSigns.eq_of_isTurnedEnd (h : D.AreEndSigns β ρ R₁ β₁ σ₁ τ₀) (hρ : D.IsLimitLine ρ)
    (hE : ArePairSigns (one_mul (1 : ℝ)) (greenSum R₁ (adjoint (oppositeOperator (D.green β)))) R'
      J C (fun l : 𝓛 × D.Limit => termSum (β₁ l.1) (adjoint (β - l.2.term))) β' τ₀ τ' τ E)
    (i₁ : Function.Injective R₁ ∧ DenseRange R₁) (i' : Function.Injective R' ∧ DenseRange R')
    {u : D.turns} (hJ : ActsAs J D.isComplexField.term (turnValues u))
    (hs : IsTurnedEnd (turnValues u) ((turnTerm u β - β) ∘L turnValues u) s s') {l : 𝓛}
    {t : D.Limit} {p p' : InstantonKnot.LimitPath fun l : 𝓛 × D.Limit =>
      termSum (β₁ l.1) (adjoint (β - l.2.term))}
    (hp : p.1 = ((l, t), ⇑(s.path κ))) (hp' : p'.1 = ((l, u • t), ⇑(s'.path κ)))
    {q : InstantonKnot.LimitPath β'} (hq : ArePartnerPaths
      (greenSum R₁ (adjoint (oppositeOperator (D.green β)))) R' J C p.1.2 q.1.2) :
    E p' q = E p q := by
  refine h.elim fun hβ h => h.elim fun σ h => h.elim fun hσ h => ?_
  let b : D.ComplexTerm := Classical.arbitrary _
  refine (hσ.exists_isComplexTurn hβ (𝓛 := 𝓛 × D.Limit) (ℓ := Prod.snd) (x := (l, t))
    (x' := (l, u • t)) (y := (l, .inr b)) (y' := (l, u • .inr b)) (b := b) hρ u rfl rfl rfl).elim
      fun C₂ hC => ?_
  exact hE.eq_of_isTurnedEnd (H₂ := Completion (SmoothSection D.pairs)) h i₁
    ⟨injective_opposite (injective_green hβ), denseRange_opposite (denseRange_green hβ)⟩ i' hC hJ
    rfl rfl rfl rfl hs hp hp' hq

end Turned

end FurtherProofs.MonopoleKnot.SliceDatum
