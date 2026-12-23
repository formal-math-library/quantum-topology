/-
Partners of gauge transforms of ends.
-/
import Canon.Lemmas.MonopoleFloer.Signs.StaticEnds

/-!
# Partners of gauge transforms

Ends of coupled operators stand beside the linearised monopole equations, which are read backwards.
A gauge transformation of the slice carries such an end to another one. If it moves only values on
which the exchange of copies is the complex structure of the equations, then both ends have the same
partners, and the same sign beside them.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.AreEndSigns.partner_and_eq_of_isTurnedEnd`
-/

open ContinuousLinearMap (adjoint)
open MeasureTheory UniformSpace
open private injective_adjoint_of_denseRange from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.AdjointStatics
open private ActsAs.comp_termSum_termSum from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.ComplexTurns
open private IsTurnedEnd.termSum_comp_path from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TurnedEnds
open private injective_opposite denseRange_opposite from
  Canon.Lemmas.MonopoleFloer.Signs.OppositeTurns

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs

namespace InstantonKnot

universe u

variable {H₁ H₂ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] {H' : Type*}
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H'] {R₁ : PathOperator H₁}
  {R₂ : PathOperator H₂} {R' : PathOperator H'} {σ κ : ℝ} {hσ : σ * σ = 1} {𝓛 𝓜 : Type*}
  {β₁ : 𝓛 → H₁ →L[ℝ] H₁} {β₂ : 𝓛 → H₂ →L[ℝ] H₂} {β' : 𝓜 → H' →L[ℝ] H'}
  {σ₁ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H₁) (SquarePaths H₁)}
  {σ₂ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H₂) (SquarePaths H₂)}
  {τ₀ : 𝓛 → 𝓛 → BorderFunction (SquarePaths (WithLp 2 (H₁ × H₂)))
    (SquarePaths (WithLp 2 (H₁ × H₂)))}
  {τ' : 𝓜 → 𝓜 → BorderFunction (SquarePaths H') (SquarePaths H')}
  {τ : 𝓛 × 𝓜 → 𝓛 × 𝓜 → BorderFunction (SquarePaths (WithLp 2 (WithLp 2 (H₁ × H₂) × H')))
    (SquarePaths (WithLp 2 (WithLp 2 (H₁ × H₂) × H')))}
  {J C : WithLp 2 (WithLp 2 (H₁ × H₂) × H') →L[ℝ] WithLp 2 (WithLp 2 (H₁ × H₂) × H')}
  {E : LimitPath (fun s => termSum (β₁ s) (adjoint (β₂ s))) → LimitPath β' → ℤ} {x x' y y' : 𝓛}
  {g c I C₂ : H₂ →L[ℝ] H₂} {s s' : MovedEnd H₁ H₂}

/-- Turned ends have the same partners and the same signs. -/
private theorem ArePairSigns.partner_and_eq (h : ArePairSigns hσ (greenSum R₁ (adjoint R₂)) R' J C
      (fun s => termSum (β₁ s) (adjoint (β₂ s))) β' τ₀ τ' τ E)
    (h₀ : AreAdjointSums hσ R₁ R₂ β₁ β₂ σ₁ σ₂ τ₀)
    (i₁ : Function.Injective R₁ ∧ DenseRange R₁) (i₂ : Function.Injective R₂ ∧ DenseRange R₂)
    (i' : Function.Injective R' ∧ DenseRange R')
    (hg : IsComplexTurn R₂ σ β₂ σ₂ g c I C₂ x x' y y') (hJ : ActsAs J I g) (hx : β₁ x' = β₁ x)
    (hy : β₁ y' = β₁ y) (hσxy : σ₁ x' y' = σ₁ x y) (hσy : σ₁ y y' = σ₁ y y)
    (hs : IsTurnedEnd g c s s') {q : LimitPath β'}
    (hq : ArePartnerPaths (greenSum R₁ (adjoint R₂)) R' J C (s.path κ) q.1.2) :
    ArePartnerPaths (greenSum R₁ (adjoint R₂)) R' J C (s'.path κ) q.1.2 ∧
      ∀ p p' : LimitPath fun s => termSum (β₁ s) (adjoint (β₂ s)), p.1 = (x, ⇑(s.path κ)) →
        p'.1 = (x', ⇑(s'.path κ)) → E p' q = E p q := by
  have h1 := hg.isTurn.adjoint_const hg.norm_apply
  first
    | have h2 := (isTurn_id R₁).sum_of_const h1
    | have h2 := (isTurn_id R₁).termSum h1
    | have h2 := (isTurn_id R₁).sum h1
  exact ⟨hq.turned h2
    (injective_greenSum (injective_greenSum i₁.1 (injective_adjoint_of_denseRange i₂.2)) i'.1)
    h.isComplexFor (ActsAs.comp_termSum_termSum hJ hg.comp_complex)
    (IsTurnedEnd.termSum_comp_path hs hg.isTurn hg.norm_apply), fun p p' hp hp' =>
      h.eq_of_isTurnedEnd h₀ i₁ i₂ i' hg hJ hx hy hσxy hσy hs hp hp' (by rwa [hp])⟩

end InstantonKnot

namespace MonopoleKnot.SliceDatum

open InstantonKnot

/-- **Gauge transforms of ends** have the same partners and the same signs beside them, if both
complex structures agree where the gauge transformation is not one. -/
theorem AreEndSigns.partner_and_eq_of_isTurnedEnd {D : SliceDatum} {β : D.ZeroTerm}
    {ρ : D.Limit → D.Limit →
      BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
    {H₁ : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    {𝓛 𝓜 : Type*} {R₁ : PathOperator H₁} {β₁ : 𝓛 → H₁ →L[ℝ] H₁}
    {σ₁ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H₁) (SquarePaths H₁)}
    {τ₀ : 𝓛 × D.Limit → 𝓛 × D.Limit →
      BorderFunction (SquarePaths (WithLp 2 (H₁ × Completion (SmoothSection D.pairs))))
        (SquarePaths (WithLp 2 (H₁ × Completion (SmoothSection D.pairs))))}
    {H' : Type} [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
    {R' : PathOperator H'} {β' : 𝓜 → H' →L[ℝ] H'}
    {τ' : 𝓜 → 𝓜 → BorderFunction (SquarePaths H') (SquarePaths H')} {τ J C E}
    {s s' : MovedEnd H₁ (Completion (SmoothSection D.pairs))} {κ : ℝ}
    (h : D.AreEndSigns β ρ R₁ β₁ σ₁ τ₀) (hρ : D.IsLimitLine ρ)
    (hE : ArePairSigns (one_mul (1 : ℝ)) (greenSum R₁ (adjoint (oppositeOperator (D.green β)))) R'
      J C (fun l : 𝓛 × D.Limit => termSum (β₁ l.1) (adjoint (β - l.2.term))) β' τ₀ τ' τ E)
    (i₁ : Function.Injective R₁ ∧ DenseRange R₁) (i' : Function.Injective R' ∧ DenseRange R')
    {u : D.turns} (hJ : ActsAs J D.isComplexField.term (turnValues u))
    (hs : IsTurnedEnd (turnValues u) ((turnTerm u β - β) ∘L turnValues u) s s') {l : 𝓛}
    {t : D.Limit} {q : InstantonKnot.LimitPath β'}
    (hq : ArePartnerPaths (greenSum R₁ (adjoint (oppositeOperator (D.green β)))) R' J C (s.path κ)
      q.1.2) :
    ArePartnerPaths (greenSum R₁ (adjoint (oppositeOperator (D.green β)))) R' J C (s'.path κ)
        q.1.2 ∧
      ∀ p p' : InstantonKnot.LimitPath fun l : 𝓛 × D.Limit =>
        termSum (β₁ l.1) (adjoint (β - l.2.term)), p.1 = ((l, t), ⇑(s.path κ)) →
          p'.1 = ((l, u • t), ⇑(s'.path κ)) → E p' q = E p q := by
  refine h.elim fun hβ h => h.elim fun σ h => h.elim fun hσ h => ?_
  let b : D.ComplexTerm := Classical.arbitrary _
  refine (hσ.exists_isComplexTurn hβ (𝓛 := 𝓛 × D.Limit) (ℓ := Prod.snd) (x := (l, t))
    (x' := (l, u • t)) (y := (l, .inr b)) (y' := (l, u • .inr b)) (b := b) hρ u rfl rfl rfl).elim
      fun C₂ hC => ?_
  exact hE.partner_and_eq (H₂ := Completion (SmoothSection D.pairs)) h i₁
    ⟨injective_opposite (injective_green hβ), denseRange_opposite (denseRange_green hβ)⟩ i' hC hJ
    rfl rfl rfl rfl hs hq

end MonopoleKnot.SliceDatum

end FurtherProofs
