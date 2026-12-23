/-
Signs of pairs of ends beside the official signs, for two zero terms.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.MonopoleFloer.Signs.OfficialRatios
import Canon.Lemmas.MonopoleFloer.Signs.RebasedEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.AdjointPairs

/-!
# Signs of pairs of ends for two zero terms

Operators on a strip stand beside the linearised monopole equations of one of two data, which are
read backwards.  The signs of pairs of their ends do not depend on the zero terms of the equations.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_arePairSigns_of_areEndSigns`: **the signs of
  pairs** for other zero terms.
-/

open ContinuousLinearMap (adjoint)
open MeasureTheory FurtherProofs.InstantonKnot UniformSpace

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear NormedShortcuts.real NormedShortcuts.complex NormedShortcuts.realComplex

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs

/-- The signs of pairs of limits beside adjoint operators, for other Green operators.  The signs of
the second operators have the properties `P`, `P₁`, `P'` and `P₁'`. -/
private theorem InstantonKnot.ArePairSigns.exists_of_areAdjointSums {H S S' 𝓛 𝓜 𝓜' Γ Γ' : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup S]
    [InnerProductSpace ℝ S] [CompleteSpace S] [NormedAddCommGroup S'] [InnerProductSpace ℝ S']
    [CompleteSpace S'] {R : PathOperator H} {g g₁ : PathOperator S} {g' g₁' : PathOperator S'}
    {b : 𝓛 → H →L[ℝ] H} {β β₁ : S →L[ℝ] S} {β' β₁' : S' →L[ℝ] S'} {e : 𝓜 → S →L[ℝ] S}
    {e' : 𝓜' → S' →L[ℝ] S'} {σ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)}
    {o : Γ → 𝓜 → 𝓜 → BorderFunction (SquarePaths S) (SquarePaths S)}
    {o' : Γ' → 𝓜' → 𝓜' → BorderFunction (SquarePaths S') (SquarePaths S')} {P P₁ : Γ → Prop}
    {P' P₁' : Γ' → Prop} {Q Q₁ Q' Q₁' : Prop} {J C τ₀ τ₀' τ E υ₀ υ₀'}
    (h : Q ∧ ∃ ρ, P ρ ∧ AreAdjointSums (one_mul (1 : ℝ)) R g (fun l : 𝓛 × 𝓜 => b l.1)
      (fun l => β - e l.2) (fun l m => σ l.1 m.1) (fun l m => o ρ l.2 m.2) τ₀)
    (h₁ : Q₁ ∧ ∃ ρ, P₁ ρ ∧ AreAdjointSums (one_mul (1 : ℝ)) R g₁ (fun l : 𝓛 × 𝓜 => b l.1)
      (fun l => β₁ - e l.2) (fun l m => σ l.1 m.1) (fun l m => o ρ l.2 m.2) υ₀)
    (h' : Q' ∧ ∃ ρ, P' ρ ∧ AreAdjointSums (one_mul (1 : ℝ)) R g' (fun l : 𝓛 × 𝓜' => b l.1)
      (fun l => β' - e' l.2) (fun l m => σ l.1 m.1) (fun l m => o' ρ l.2 m.2) τ₀')
    (h₁' : Q₁' ∧ ∃ ρ, P₁' ρ ∧ AreAdjointSums (one_mul (1 : ℝ)) R g₁' (fun l : 𝓛 × 𝓜' => b l.1)
      (fun l => β₁' - e' l.2) (fun l m => σ l.1 m.1) (fun l m => o' ρ l.2 m.2) υ₀')
    (hg : IsOtherGreen (β - β₁) g g₁) (hg' : IsOtherGreen (β' - β₁') g' g₁')
    (ho : ∀ ρ ς, P ρ → P₁ ς → ∀ s t, AreOtherSigns (β - β₁) g (greenHull 1 g (β - e s) (β - e t))
      (o ρ s t) (o ς s t))
    (ho' : ∀ ρ ς, P' ρ → P₁' ς → ∀ s t, AreOtherSigns (β' - β₁') g'
      (greenHull 1 g' (β' - e' s) (β' - e' t)) (o' ρ s t) (o' ς s t))
    (hE : ArePairSigns (one_mul (1 : ℝ)) (greenSum R (adjoint g)) (greenSum R (adjoint g')) J C
      (fun l : 𝓛 × 𝓜 => termSum (b l.1) (adjoint (β - e l.2)))
      (fun l : 𝓛 × 𝓜' => termSum (b l.1) (adjoint (β' - e' l.2))) τ₀ τ₀' τ E) :
    ∃ C₁ υ E₁, ArePairSigns (one_mul (1 : ℝ)) (greenSum R (adjoint g₁)) (greenSum R (adjoint g₁'))
      J C₁ (fun l : 𝓛 × 𝓜 => termSum (b l.1) (adjoint (β₁ - e l.2)))
      (fun l : 𝓛 × 𝓜' => termSum (b l.1) (adjoint (β₁' - e' l.2))) υ₀ υ₀' υ E₁ ∧
      ∀ {l m p q} {x y} {x₁ y₁}, x.1 = (l, p) → y.1 = (m, q) →
        ArePartnerPaths (greenSum R (adjoint g)) (greenSum R (adjoint g')) J C x.1.2 y.1.2 →
        (∀ z, p z = x₁ z + termSum (0 : H →L[ℝ] H) (adjoint (β - β₁))) →
        (∀ z, q z = y₁ z + termSum (0 : H →L[ℝ] H) (adjoint (β' - β₁'))) →
          ∃ p₁ q₁, p₁.1 = (l, x₁) ∧ q₁.1 = (m, y₁) ∧ ArePartnerPaths (greenSum R (adjoint g₁))
            (greenSum R (adjoint g₁')) J C₁ p₁.1.2 q₁.1.2 ∧ E₁ p₁ q₁ = E x y := by
  obtain ⟨-, ρ, hρ, h⟩ := h
  obtain ⟨-, ς, hς, h₁⟩ := h₁
  obtain ⟨-, ρ', hρ', h'⟩ := h'
  obtain ⟨-, ς', hς', h₁'⟩ := h₁'
  have h2 (l : 𝓛 × 𝓜) : β₁ - e l.2 = β - e l.2 - (β - β₁) := (sub_sub_sub_cancel_left _ _ _).symm
  have h2' (l : 𝓛 × 𝓜') : β₁' - e' l.2 = β' - e' l.2 - (β' - β₁') :=
    (sub_sub_sub_cancel_left _ _ _).symm
  refine hE.exists_of_isOtherGreen_adjoint hg hg' h2 h2' h₁.isGreenLine h₁'.isGreenLine
    (fun s t he => ?_) fun s t he => ?_
  · simp only [h2] at h₁
    exact fun hS hSi => h.areOtherSigns h₁ hg (ho ρ ς hρ hς s.2 t.2) he hS hSi
  · simp only [h2'] at h₁'
    exact fun hS hSi => h'.areOtherSigns h₁' hg' (ho' ρ' ς' hρ' hς' s.2 t.2) he hS hSi

namespace MonopoleKnot.SliceDatum

variable {D D' : SliceDatum} {β β₁ : D.ZeroTerm} {β' β₁' : D'.ZeroTerm} {H : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {𝓛 : Type} {R : PathOperator H}
  {b : 𝓛 → H →L[ℝ] H} {σ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)}
  {ρ : D.Limit → D.Limit → BorderFunction D.spinc.pairs.jets
    (Lp PairSpace 2 D.metric.cylinder.volume)}
  {ρ' : D'.Limit → D'.Limit → BorderFunction D'.spinc.pairs.jets
    (Lp PairSpace 2 D'.metric.cylinder.volume)}

/-- **The signs of pairs of ends** for the zero terms `β₁` and `β₁'`. Partners stay partners, and
their signs do not change. -/
theorem exists_arePairSigns_of_areEndSigns {J C τ₀ τ₀' τ E υ₀ υ₀'}
    (h : D.AreEndSigns β ρ R b σ τ₀) (h' : D'.AreEndSigns β' ρ' R b σ τ₀')
    (h₁ : D.AreEndSigns β₁ ρ R b σ υ₀) (h₁' : D'.AreEndSigns β₁' ρ' R b σ υ₀')
    (hE : ArePairSigns (one_mul (1 : ℝ)) (D.besideGreen R β) (D'.besideGreen R β') J C
      (D.besideTerm β b) (D'.besideTerm β' b) τ₀ τ₀' τ E) :
    ∃ C₁ υ E₁, ArePairSigns (one_mul (1 : ℝ)) (D.besideGreen R β₁) (D'.besideGreen R β₁') J C₁
      (D.besideTerm β₁ b) (D'.besideTerm β₁' b) υ₀ υ₀' υ E₁ ∧
      ∀ {l m p q} {x y} {x₁ y₁}, x.1 = (l, p) → y.1 = (m, q) →
        ArePartnerPaths (D.besideGreen R β) (D'.besideGreen R β') J C x.1.2 y.1.2 →
        (∀ z, p z = x₁ z + termSum (0 : H →L[ℝ] H) (adjoint (β - β₁))) →
        (∀ z, q z = y₁ z + termSum (0 : H →L[ℝ] H) (adjoint (β' - β₁'))) →
          ∃ p₁ q₁, p₁.1 = (l, x₁) ∧ q₁.1 = (m, y₁) ∧ ArePartnerPaths (D.besideGreen R β₁)
            (D'.besideGreen R β₁') J C₁ p₁.1.2 q₁.1.2 ∧ E₁ p₁ q₁ = E x y :=
  InstantonKnot.ArePairSigns.exists_of_areAdjointSums (e := Limit.term) (e' := Limit.term)
    (o := oppositeSigns) (o' := oppositeSigns) h h₁ h' h₁' (isOtherGreen_opposite_green h.1 h₁.1)
    (isOtherGreen_opposite_green h'.1 h₁'.1)
    (fun _ _ hρ hς => hρ.areOtherSigns_opposite h.1 h₁.1 hς)
    (fun _ _ hρ hς => hρ.areOtherSigns_opposite h'.1 h₁'.1 hς) hE

end MonopoleKnot.SliceDatum

end FurtherProofs
