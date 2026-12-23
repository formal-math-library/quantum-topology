import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.Complexes
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.FiniteSections
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.FiniteType

/-!
# Lattices that are constructible along the strata have finite stalks

## Main result

* `WebsterWilliamson.Weil.IsConstructibleAlongStrata.isLocallyConstantOn`
-/

open CategoryTheory DerivedCategory StatementNotions.WebsterWilliamson

namespace WebsterWilliamson.Weil

open QuotientStack

/-- The cohomology sheaves of a lattice that is constructible along the strata have finite stalks on
every stratum. -/
theorem IsConstructibleAlongStrata.isLocallyConstantOn {k : Type} [Field k] [Fintype k] {F : Type}
    [Field F] [Algebra k F] [IsAlgClosure k F] {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    {ℓ : ℕ} [Fact ℓ.Prime] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
    [FiniteDimensional ℚ_[ℓ] E]
    {K : Plus (WeilSystem (braidStack w k) F (IntegerRing E))} (h : IsConstructibleAlongStrata K)
    (hK : latticeComplex _ F E K) (j : ℤ) (m : ℕᵒᵖ) (p : LisseEtale (braidStack w k) F)
    (J : Finset (Fin w.length)) :
    IsLocallyConstantOn (((Plus.homologyFunctor _ j).obj K).obj.a.obj m)
      (braidStack.stratum p.point J) :=
  (h j m p J).isLocallyConstantOn fun q ↦ finite_obj fun Z hZ hZ' ↦
    have ⟨U, hU, hZU, hm⟩ := cohomologyProperty_uniformSystem hK j q Z hZ hZ'
    ⟨U, hU, hZU, (hm m).isLocallyConstantOn hZ hU⟩

end WebsterWilliamson.Weil
