import Canon.StatementNotions.WebsterWilliamson.Charts.GlobalSections
import Canon.StatementNotions.WebsterWilliamson.WeilWeights

/-!
# The weights of a representation after an extension of scalars

## Main definitions

* `WebsterWilliamson.partOfWeight K q v`: the part of weight `v` of a representation of the Weil
  group, after the extension of scalars to `K`.
* `WebsterWilliamson.Charts.RationalComplex.weightCohomology`: the part of weight `v` of
  hypercohomology.
* `WebsterWilliamson.weightCohomologyLatticeIso`: the one of a complex with a given lattice.
-/

open CategoryTheory TensorProduct

noncomputable section

namespace WebsterWilliamson

open Charts

section

variable {R : Type} [CommRing R] (K : Type) [Field K] [Algebra R K]

/-- The geometric Frobenius automorphism of a representation of the Weil group, after the extension
of scalars to `K`. -/
def frobeniusEnd (V : Rep.{1} R (Multiplicative ℤ)) : Module.End K (K ⊗[R] V) :=
  LinearMap.baseChange K (V.ρ (.ofAdd 1))

variable [CharZero K] (q : ℕ) (v : ℤ)

/-- The part of weight `v` of a representation of the Weil group, after the extension of scalars to
`K`. -/
def weightSubspace (V : Rep.{1} R (Multiplicative ℤ)) : Submodule K (K ⊗[R] V) :=
  ⨆ (α : K) (_ : IsWeilNumber q v α), (frobeniusEnd K V).maxGenEigenspace α

/-- The part of weight `v` of a representation of the Weil group, after the extension of scalars to
`K`, as a functor. -/
def partOfWeight : Rep.{1} R (Multiplicative ℤ) ⥤ ModuleCat.{1} K :=
  extendRep R K _ ⋙ weightFunctor q v

instance : (partOfWeight K q v : Rep.{1} R (Multiplicative ℤ) ⥤ _).Additive :=
  inferInstanceAs (_ ⋙ _).Additive

end

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) [FiniteDimensional ℚ_[ℓ] E] (j v : ℤ)

/-- The hypercohomology of a complex with a given lattice. -/
def hypercohomologyLatticeIso :
    ofLattice S F E ⋙ hypercohomology S F E j ≅
      (constructibleComplex S F (IntegerRing E) ℓ).ι ⋙ derivedPushforward S F _ j ⋙
        extendRep _ (AlgebraicClosure ℚ_[ℓ]) _ :=
  ScalarExtension.extensionIso _ _

/-- The part of weight `v` of the hypercohomology in degree `j`. -/
def Charts.RationalComplex.weightCohomology :
    RationalComplex S F E ⥤ ModuleCat.{1} (AlgebraicClosure ℚ_[ℓ]) :=
  hypercohomology S F E j ⋙ weightFunctor (Nat.card k) v

instance : (RationalComplex.weightCohomology S F E j v).Additive :=
  inferInstanceAs (_ ⋙ _).Additive

/-- The weights of the hypercohomology of a complex with a given lattice. -/
def weightCohomologyLatticeIso :
    ofLattice S F E ⋙ RationalComplex.weightCohomology S F E j v ≅
      (constructibleComplex S F (IntegerRing E) ℓ).ι ⋙ derivedPushforward S F _ j ⋙
        partOfWeight (AlgebraicClosure ℚ_[ℓ]) (Nat.card k) v :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (hypercohomologyLatticeIso S F E j) (weightFunctor _ v) ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (Functor.associator _ _ _)

end WebsterWilliamson
