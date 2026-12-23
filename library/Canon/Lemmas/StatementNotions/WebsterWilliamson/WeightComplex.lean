import Canon.StatementNotions.WebsterWilliamson.Charts.Weights
import Canon.StatementNotions.WebsterWilliamson.GradedComplex

/-!
# Local chromatographic complexes

The graded pieces of a weight filtration form the local chromatographic complex.

## Main definitions

* `WebsterWilliamson.Charts.IsWeightComplex B M`: the complex `M` is the local chromatographic
  complex of the complex `B`.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson

open Charts

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {Fq : Type} [Field Fq] [Fintype Fq] {F : Type}
  [Field F] [Algebra Fq F] [IsAlgClosure Fq F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : Fq)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

/-- The complex `M` is the local chromatographic complex of the shifted perverse complex `B`. So
`B[d]` is perverse for some `d`, and it has a weight filtration, that is a finite filtration with
perverse pieces that are pure. As a filtration of `B`, its piece of weight `-p` is `M.X p`, shifted
by `-p`, and the differentials of `M` are the boundary maps between neighbouring pieces. -/
def Charts.IsWeightComplex (B : RationalComplex (braidStack w Fq) F E)
    (M : CochainComplex (RationalComplex (braidStack w Fq) F E) ℤ) : Prop :=
  ∃ d : ℤ, IsPerverse (B⟦d⟧) ∧ IsGradedComplex B M ∧
    ∀ p, IsPerverse ((M.X p)⟦d - p⟧) ∧ IsPure (-p) ((M.X p)⟦-p⟧)

end WebsterWilliamson
