import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.MixedSheaves
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.LatticeEquivalence

/-!
# The weights of a lattice

If a complex over the algebraic closure has several lattices, then their cohomology sheaves have the
same weights.

## Main results

* `WebsterWilliamson.Weil.hasPointwiseWeights_of_retract`: direct summands over the algebraic
  closure.
-/

open CategoryTheory DerivedCategory

namespace WebsterWilliamson

open QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {U : Set ℤ}

/-- The weights of the lattices of a direct summand, after an additive functor. -/
theorem Weil.hasPointwiseWeights_of_retract [S.IsAlgebraic] {S' : QuotientStack k} {ℓ : ℕ}
    [Fact ℓ.Prime] [NeZero (ℓ : k)] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
    [FiniteDimensional ℚ_[ℓ] E] {L X : (latticeComplex S F E).FullSubcategory}
    (r : Retract ((ofLattice S F E).obj L) ((ofLattice S F E).obj X))
    (G : Plus (WeilSystem S F (IntegerRing E)) ⥤ WeilSystem S' F (IntegerRing E)) [G.Additive]
    (h : HasPointwiseWeights (G.obj X.obj) U) (hU : U.Nonempty) :
    HasPointwiseWeights (G.obj L.obj) U :=
  .of_isSummandUpTo (Fact.out : ℓ.Prime).ne_zero
    ((isSummandUpTo_of_retract r).map ((latticeComplex S F E).ι ⋙ G)) h hU

end WebsterWilliamson
