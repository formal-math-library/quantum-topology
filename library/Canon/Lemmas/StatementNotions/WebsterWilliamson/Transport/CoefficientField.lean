import Canon.Lemmas.StatementNotions.WebsterWilliamson.CoefficientField
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.RationalComplex

/-!
# Independence of the field of coefficients, on the lisse-étale site

The equivariant derived category with coefficients in the algebraic closure of the `ℓ`-adic numbers
does not depend on the finite extension `E` over which its lattices lie.

## Main result

* `WebsterWilliamson.Weil.nonempty_equivalence_coefficientField`
-/

open CategoryTheory

namespace WebsterWilliamson.Weil

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) [S.IsAlgebraic] (F : Type) [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]

/-- The categories for two finite extensions of the `ℓ`-adic numbers are equivalent. -/
theorem nonempty_equivalence_coefficientField
    (E E' : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) [FiniteDimensional ℚ_[ℓ] E]
    [FiniteDimensional ℚ_[ℓ] E'] : Nonempty (RationalComplex S F E ≌ RationalComplex S F E') := by
  obtain ⟨Ψ, -, -, _, -⟩ := exists_rationalComplex_equivalence S F E
  obtain ⟨Ψ', -, -, _, -⟩ := exists_rationalComplex_equivalence S F E'
  exact ⟨Ψ.asEquivalence.symm.trans ((nonempty_rationalComplex_equivalence S F E E').some.trans
    Ψ'.asEquivalence)⟩

end WebsterWilliamson.Weil
