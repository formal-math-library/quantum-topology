import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.StratumWeights
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Strata

/-!
# The weights of complexes on the strata, on charts and on the lisse-étale site

## Main results

* `WebsterWilliamson.hasStratumWeights_iff`: the weights of a complex on one stratum.
-/

open CategoryTheory DerivedCategory

namespace WebsterWilliamson

open Charts QuotientStack Weil

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

/-- The weights of a complex on a stratum, on the charts and on the lisse-étale site. -/
theorem hasStratumWeights_iff {J : Finset (Fin w.length)} {b : Bool}
    {L : Plus (Charts.WeilSheaf (braidStack w k) F (IntegerRing E))} {j : ℤ} {U : Set ℤ} :
    HasStratumWeights ℓ J b L j U ↔
      (∃ (V : ModuleCat.{0} (IntegerRing E)) (φ : Aut V), IsConstantOn ℓ J
        ((Plus.homologyFunctor _ j).obj
          (Weil.stratumPart J b ((toSystem _ F _).mapDerivedPlus.obj L))) φ) ∧
      HasStalkWeights ((Plus.homologyFunctor _ j).obj
        (Weil.stratumPart J b ((toSystem _ F _).mapDerivedPlus.obj L))) U := by
  have h {V : ModuleCat.{0} (IntegerRing E)} {φ : Aut V} (hV : IsConstantOn ℓ J
      ((Plus.homologyFunctor _ j).obj
        (Weil.stratumPart J b ((toSystem _ F _).mapDerivedPlus.obj L))) φ) :=
    have := hV.1
    have := isAdicComplete_integerRing E V
    hasStalkWeights_iff_of_isConstantOn (U := U) (NeZero.ne ℓ) hV
  constructor
  · rintro ⟨V, φ, h₁, h₂⟩
    have h₁ := (isConstantOn_stratumPart_toSystem_iff J b L ℓ j φ).2 h₁
    exact ⟨⟨V, φ, h₁⟩, (h h₁).2 h₂⟩
  · rintro ⟨⟨V, φ, h₁⟩, h₂⟩
    exact ⟨V, φ, (isConstantOn_stratumPart_toSystem_iff J b L ℓ j φ).1 h₁, (h h₁).1 h₂⟩

end WebsterWilliamson
