import Canon.Lemmas.StatementNotions.WebsterWilliamson.DualComplex.DualHomology
import Canon.StatementNotions.WebsterWilliamson.Adic.Weights

/-!
# The weights from below and the sheaves `Ext^j`

The weights of a complex from below are read off the cohomology sheaves of its Verdier dual on the
charts of a quotient stack, the sheaves `Ext^j(i_* x^* K, Λ)`.

## Main results

* `WebsterWilliamson.Adic.hasWeightGE_iff`
-/

open CategoryTheory DerivedCategory

namespace WebsterWilliamson.Adic

open QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  {K : RationalComplex S F E} {v : ℤ}

/-- A complex has weights at least `v`, if it has a lattice `L` such that the pointwise weights of
the sheaves `Ext^j(i_* x^* L, Λ)` on the charts `x` are at most `-v + j`. -/
theorem hasWeightGE_iff : HasWeightGE v K ↔ HasLattice (fun L ↦ ∀ (B : Type) [CommRing B]
    [Algebra k B] [Algebra.Smooth k B] (I : Ideal B) (x : S.Points (B ⧸ I)) (hx : IsSmooth x)
      (j : ℤ), HasPointwiseWeights ((verdierDual F E hx j).obj (.op L)) (Set.Iic (-v + j))) K := by
  refine iff_of_eq (congrArg (HasLattice · K) (funext fun L ↦ propext ?_))
  exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun hx ↦ forall_congr' fun j ↦
      hasPointwiseWeights_chartDual_iff hx j

end WebsterWilliamson.Adic
