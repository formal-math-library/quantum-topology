import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Values.SweptStep
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Theory

/-!
# The maps of swept steps are stable values

If a rule for columns takes the maps of a step on the column over whose disc just that step
happens, and those of a relabelling on the columns over missed discs that move the crossings and
circles alike, then the class of a map of a swept step is a stable value in the theory of the
rule.

## Main results

* `LinkHomology.KhovanovRozansky.ColumnRule.isStableValue_stepClass`.
-/

noncomputable section

open Set

namespace Canon.LinkHomology.KhovanovRozansky

open CategoryTheory LinkCobordism

variable {n : ℕ} (R : ColumnRule n)

/-- The class of a map of a swept step is a stable value. -/
theorem ColumnRule.isStableValue_stepClass (hΘ : R.theory.IsLawful)
    (hplanar : ∀ ⦃L₀ L₁ : Link⦄ (G : LinkCobordism L₀ L₁) ⦃D D' : LinkDiagram⦄ ⦃L L' : Link⦄
      ⦃c : ℝ × ℝ⦄ ⦃r a b : ℝ⦄ (V : D.Drawing L) (V' : D'.Drawing L') (M : D.Relabelling D')
      (K : G.ColumnCut c r a b V V') φ,
        G.IsColumn c r a b → G.IsSliceAt a L → G.IsSliceAt b L' →
        (∀ τ ∈ Icc a b, G.IsGenericOver τ univ) →
        (∀ p ∈ G.carrier, p.2 ∈ Icc a b → shadowPoint p ∉ roundDisc c r) →
        (∀ x, V'.crossingPoint (M.crossing x) = K.motion.planeMap (V.crossingPoint x)) →
        (∀ z, V'.circleSet (M.circle z) = K.motion.spaceMap '' V.circleSet z) →
        IsStepMap n (.relabel M) φ → R (X := ⟨L, D, V⟩) (Y := ⟨L', D', V'⟩) K 0 φ)
    (hcolumn : ∀ ⦃L₀ L₁ : Link⦄ (T : LinkCobordism L₀ L₁) ⦃D D' : LinkDiagram⦄ ⦃L L' : Link⦄
      ⦃c : ℝ × ℝ⦄ ⦃r a b : ℝ⦄ (V : D.Drawing L) (V' : D'.Drawing L') (step : MovieStep D D')
      (K : T.ColumnCut c r a b V V') φ,
        T.IsColumn c r a b → T.IsSliceAt a L → T.IsSliceAt b L' →
        (∀ t ∈ Icc a b, ∀ x, (x 0, x 1) ∉ openRoundDisc c r →
          ((x, t) ∈ T.carrier ↔ x ∈ L.image)) →
        step.LiesInColumn T c r a b V V' →
        IsStepMap n step φ → R (X := ⟨L, D, V⟩) (Y := ⟨L', D', V'⟩) K step.degree φ)
    ⦃X Y : DrawnDiagram⦄ (T : LinkCobordism X.link Y.link) ⦃D D' : LinkDiagram⦄ ⦃L L' : Link⦄
    ⦃a b : ℝ⦄ (V : D.Drawing L) (V' : D'.Drawing L') (step : MovieStep D D')
    (χ : R.theory.obj ⟨L, D, V⟩ ⟶ R.theory.obj ⟨L', D', V'⟩) (hab : a < b)
    (hsub : Icc a b ⊆ Icc 0 1) (hL : T.IsSliceAt a L) (hL' : T.IsSliceAt b L')
    (hstep : step.IsSweptOut T a b V V') (hχ : stepClass n ⟨L, D, V⟩ ⟨L', D', V'⟩ step χ) :
    R.theory.IsStableValue T a ⟨L, D, V⟩ b ⟨L', D', V'⟩ χ := by
  obtain ⟨φ, hφ, rfl⟩ := hχ
  exact hΘ.isStableValue_of_isSweptOut hstep hab hsub hL hL'
    (fun M hM G c r K hG hGa hGb hgen hout hcross hcirc =>
      ⟨φ, hplanar G V V' M K φ hG hGa hGb hgen hout hcross hcirc (hM ▸ hφ), rfl⟩)
    (fun K hcol hrest hlies => ⟨φ, hcolumn T V V' step K φ hcol hL hL' hrest hlies hφ, rfl⟩)

end Canon.LinkHomology.KhovanovRozansky

end
