/-
Gauge transforms of the second end of a pair.
-/
import Canon.Lemmas.MonopoleFloer.Signs.TurnedPartnerEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.ExchangedSigns

/-!
# Gauge transforms of the second end

Two ends stand beside each other, and a gauge transformation of the slice carries the second one to
another end. If the exchange of copies is the complex structure of the equations where the gauge
transformation is not one, then both ends have the same partners. The signs beside a partner are the
same up to signs of the degrees.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.AreEndSigns.partner_and_eq_of_isTurnedEnd_snd`
-/

open ContinuousLinearMap (adjoint)
open MeasureTheory UniformSpace
open private ArePairSigns.partner_and_eq from Canon.Lemmas.MonopoleFloer.Signs.TurnedPartnerEnds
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
  {τ : 𝓜 × 𝓛 → 𝓜 × 𝓛 → BorderFunction (SquarePaths (WithLp 2 (H' × WithLp 2 (H₁ × H₂))))
    (SquarePaths (WithLp 2 (H' × WithLp 2 (H₁ × H₂))))}
  {J C : WithLp 2 (H' × WithLp 2 (H₁ × H₂)) →L[ℝ] WithLp 2 (H' × WithLp 2 (H₁ × H₂))}
  {E : LimitPath β' → LimitPath (fun s => termSum (β₁ s) (adjoint (β₂ s))) → ℤ} {x x' y y' : 𝓛}
  {g c I C₂ : H₂ →L[ℝ] H₂} {s s' : MovedEnd H₁ H₂}

/-- Turned ends in the second copy have the same partners, and the same signs up to signs of the
degrees. -/
private theorem ArePairSigns.partner_and_eq_snd (h : ArePairSigns hσ R' (greenSum R₁ (adjoint R₂)) J
      C β' (fun s => termSum (β₁ s) (adjoint (β₂ s))) τ' τ₀ τ E)
    (h₀ : AreAdjointSums hσ R₁ R₂ β₁ β₂ σ₁ σ₂ τ₀)
    (i₁ : Function.Injective R₁ ∧ DenseRange R₁) (i₂ : Function.Injective R₂ ∧ DenseRange R₂)
    (i' : Function.Injective R' ∧ DenseRange R')
    (hg : IsComplexTurn R₂ σ β₂ σ₂ g c I C₂ x x' y y')
    (hJ : ActsAs (-(swapCopies _ _).arrowCongr (swapCopies _ _) J) I g) (hx : β₁ x' = β₁ x)
    (hy : β₁ y' = β₁ y) (hσxy : σ₁ x' y' = σ₁ x y) (hσy : σ₁ y y' = σ₁ y y)
    (hs : IsTurnedEnd g c s s') {q : LimitPath β'}
    (hq : ArePartnerPaths R' (greenSum R₁ (adjoint R₂)) J C q.1.2 (s.path κ)) :
    ArePartnerPaths R' (greenSum R₁ (adjoint R₂)) J C q.1.2 (s'.path κ) ∧
      ∀ p p' : LimitPath fun s => termSum (β₁ s) (adjoint (β₂ s)), p.1 = (x, ⇑(s.path κ)) →
        p'.1 = (x', ⇑(s'.path κ)) → ∀ {T : PathOperator H₂} {i j : ℤ} {e : ℤˣ},
          T ∈ greenHull σ (adjoint R₂) (adjoint (β₂ x)) (adjoint (β₂ x')) →
            T.toLinearMap.index = i - j → E q p = ((i / 2).negOnePow * e : ℤˣ) →
              E q p' = ((j / 2).negOnePow * e : ℤˣ) := by
  obtain ⟨C', υ, E', hE', h1, h2⟩ := h.exists_swap
  obtain ⟨h3, h4⟩ := ArePairSigns.partner_and_eq hE' h₀ i₁ i₂ i' hg hJ hx hy hσxy hσy hs (h1.1 hq)
  refine ⟨h1.2 h3, fun p p' hp hp' {T i j e} hT hi he => ?_⟩
  have h5 := h4 p p' hp hp'
  obtain ⟨p, e₁⟩ := p
  obtain ⟨p', e₂⟩ := p'
  subst hp hp'
  obtain ⟨S, hS⟩ := h₀.isGreenLine_left.isInvertible x
  have h6 : greenOperator R₁ (.const ℝ (β₁ x)) ∈ greenHull σ R₁ (β₁ x) (β₁ x') := by
    rw [hx]
    exact subset_hull _ (const_mem_greenOperators σ R₁ (β₁ x))
  exact h2 hq (h1.2 h3) h5 (greenSum_mem_greenHull h6 hT) ((index_greenSum ⟨S, hS⟩ T).trans hi) he

end InstantonKnot

namespace MonopoleKnot.SliceDatum

open InstantonKnot

/-- **Gauge transforms of the second end** have the same partners, if both complex structures agree
where the gauge transformation is not one. Beside a partner both ends have the sign `e`, up to signs
of their degrees `i` and `j`. -/
theorem AreEndSigns.partner_and_eq_of_isTurnedEnd_snd {D : SliceDatum} {β : D.ZeroTerm}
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
    (hE : ArePairSigns (one_mul (1 : ℝ)) R'
      (greenSum R₁ (adjoint (oppositeOperator (D.green β)))) J C β'
      (fun l : 𝓛 × D.Limit => termSum (β₁ l.1) (adjoint (β - l.2.term))) τ' τ₀ τ E)
    (i₁ : Function.Injective R₁ ∧ DenseRange R₁) (i' : Function.Injective R' ∧ DenseRange R')
    {u : D.turns} (hJ : ActsAs (-(swapCopies _ _).arrowCongr (swapCopies _ _) J)
      D.isComplexField.term (turnValues u))
    (hs : IsTurnedEnd (turnValues u) ((turnTerm u β - β) ∘L turnValues u) s s') {l : 𝓛}
    {t : D.Limit} {q : InstantonKnot.LimitPath β'}
    (hq : ArePartnerPaths R' (greenSum R₁ (adjoint (oppositeOperator (D.green β)))) J C q.1.2
      (s.path κ)) :
    ArePartnerPaths R' (greenSum R₁ (adjoint (oppositeOperator (D.green β)))) J C q.1.2
        (s'.path κ) ∧
      ∀ p p' : InstantonKnot.LimitPath fun l : 𝓛 × D.Limit =>
        termSum (β₁ l.1) (adjoint (β - l.2.term)), p.1 = ((l, t), ⇑(s.path κ)) →
          p'.1 = ((l, u • t), ⇑(s'.path κ)) → ∀ {T i j} {e : ℤˣ},
            T ∈ greenHull 1 (adjoint (oppositeOperator (D.green β))) (adjoint (β - t.term))
              (adjoint (β - Limit.term (u • t))) → T.toLinearMap.index = i - j →
            E q p = ((i / 2).negOnePow * e : ℤˣ) → E q p' = ((j / 2).negOnePow * e : ℤˣ) := by
  refine h.elim fun hβ h => h.elim fun σ h => h.elim fun hσ h => ?_
  let b : D.ComplexTerm := Classical.arbitrary _
  refine (hσ.exists_isComplexTurn hβ (𝓛 := 𝓛 × D.Limit) (ℓ := Prod.snd) (x := (l, t))
    (x' := (l, u • t)) (y := (l, .inr b)) (y' := (l, u • .inr b)) (b := b) hρ u rfl rfl rfl).elim
      fun C₂ hC => ?_
  exact ArePairSigns.partner_and_eq_snd (H₂ := Completion (SmoothSection D.pairs)) hE h i₁
    ⟨injective_opposite (injective_green hβ), denseRange_opposite (denseRange_green hβ)⟩ i' hC hJ
    rfl rfl rfl rfl hs hq

end MonopoleKnot.SliceDatum

end FurtherProofs
