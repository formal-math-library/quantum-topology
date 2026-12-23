import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.LatticeEquivalence

/-!
# The triangulated structure of the equivariant derived category

These instances also follow from the definition of the category. But then Lean finds them in several
ways, and takes minutes to see that they agree.
-/

open CategoryTheory Limits

noncomputable section

namespace WebsterWilliamson.Weil

open QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

instance : HasZeroObject (RationalComplex S F E) := inferInstance

instance : HasShift (RationalComplex S F E) ℤ := inferInstance

instance : Preadditive (RationalComplex S F E) := inferInstance

instance (n : ℤ) : (shiftFunctor (RationalComplex S F E) n).Additive := inferInstance

instance : Pretriangulated (RationalComplex S F E) := inferInstance

end WebsterWilliamson.Weil
