import Canon.Lemmas.StatementNotions.WebsterWilliamson.BaseChange.Equivalence
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedLinear
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.Maps
import Canon.Lemmas.WebsterWilliamson.GaloisDescent.ConstructibleComplexes
import Canon.StatementNotions.WebsterWilliamson.Adic.RationalComplex

/-!
# Galois descent for the equivariant derived category

Let `k` be a finite field with algebraic closure `F`. The equivariant derived category of Weil
sheaves with coefficients in the algebraic closure of the `ℓ`-adic numbers is equivalent to the
category of the constructible complexes of sheaves over `k`.

## Main definition

* `WebsterWilliamson.Adic.RationalBaseComplex S E`: the equivariant derived category over `k`.

## Main result

* `WebsterWilliamson.Adic.exists_rationalBaseComplex_equivalence`
-/

open CategoryTheory Idempotents FurtherNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.Adic

open QuotientStack Charts

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k)

section

variable [S.IsAlgebraic] (F : Type) [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] (R : Type)
  [CommRing R]

instance : (fixedSections S F R).Linear R where
  map_smul _ _ := rfl

instance : (toWeilSheaf S F R).Linear R := linear_leftAdjoint (toWeilSheafAdjunction S F R)

instance (ℓ : ℕ) : (extendModule S F R ℓ).Linear R where
  map_smul f r := ObjectProperty.hom_ext _
    (congrArg (toSystem S F R).map ((ObjectProperty.ι _ ⋙ toWeilSheaf S F R).map_smul r f))

end

variable {ℓ : ℕ} [Fact ℓ.Prime] (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))

/-- The equivariant derived category of sheaves over the finite field `k`, with coefficients in the
algebraic closure of the `ℓ`-adic numbers: the idempotent completion of the extension of scalars of
the category of the constructible complexes with coefficients in the ring of integers of `E`. -/
abbrev RationalBaseComplex : Type _ :=
  Karoubi (ScalarExtension (IntegerRing E) (AlgebraicClosure ℚ_[ℓ])
    (constructibleBaseComplex S E).FullSubcategory)

variable [S.IsAlgebraic] (F : Type) [Field F] [Algebra k F] [IsAlgClosure k F]
  [FiniteDimensional ℚ_[ℓ] E] [NeZero (ℓ : k)]

instance : (extendComplex S E F).CommShift ℤ :=
  inferInstanceAs ((ObjectProperty.lift _ _ _).CommShift ℤ)

instance : (extendComplex S E F).IsTriangulated :=
  inferInstanceAs (ObjectProperty.lift _ _ _).IsTriangulated

instance : (extendComplex S E F).Linear (IntegerRing E) where
  map_smul f r :=
    ObjectProperty.hom_ext _ ((extendModuleSystem S E F).mapDerivedPlus.map_smul r f.hom)

/-- The equivariant derived category of Weil sheaves is equivalent to that of sheaves over the
finite field `k`. The equivalence extends the inverse image. -/
theorem exists_rationalBaseComplex_equivalence :
    ∃ (Ψ : RationalBaseComplex S E ⥤ RationalComplex S F E) (_ : Ψ.CommShift ℤ),
      Ψ.IsTriangulated ∧ Ψ.IsEquivalence ∧ Ψ.Linear (AlgebraicClosure ℚ_[ℓ]) ∧
        Nonempty ((ScalarExtension.of _ _ _ ⋙ toKaroubi _) ⋙ Ψ ≅
          extendComplex S E F ⋙ ofLattice S F E) :=
  ⟨ScalarExtension.mapKaroubi _ _ (extendComplex S E F), inferInstance, inferInstance,
    inferInstance, inferInstance, ⟨ScalarExtension.ofKaroubiIso _ (extendComplex S E F)⟩⟩

end WebsterWilliamson.Adic
