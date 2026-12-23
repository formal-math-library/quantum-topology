import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.Constructible
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.Strata

/-!
# The cohomology of equivariant complexes is uniform
-/

open CategoryTheory Limits Opposite DerivedCategory

noncomputable section

namespace WebsterWilliamson

open QuotientStack Weil

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

/-- The cohomology sheaves of an equivariant complex are uniform. -/
theorem cohomologyProperty_uniformSystem [S.IsAlgebraic] {L : Plus (WeilSystem S F (IntegerRing E))}
    (hL : latticeComplex S F E L) : cohomologyProperty (uniformSystem _ F _) L :=
  prop_homologyFunctor_obj (P := uniformSystem S F _) (fun _ ↦ isUniform_of_isConstructible) hL

end WebsterWilliamson
