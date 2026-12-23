import Canon.Lemmas.StatementNotions.WebsterWilliamson.BaseChange.Equivalence
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedLinear
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedSingle
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.TwistSystem
import Canon.StatementNotions.WebsterWilliamson.RationalSystem

/-!
# Twists of complexes of Weil sheaves

## Main definitions

* `WebsterWilliamson.Weil.complexTwist S F u`: the twist of complexes by the unit `u`.
-/

open CategoryTheory Idempotents StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.Weil

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]

instance [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] (u : Rˣ) :
    (unitTwist S F u).IsEquivalence :=
  (unitTwistEquivalence S F u).isEquivalence_functor

instance [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] (u : Rˣ) :
    (unitTwist S F u).Linear R where
  map_smul _ _ := rfl

section Adic

variable [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] (u : Rˣ)

/-- The twist of a complex whose cohomology is zero in the sense of Artin and Rees is such a
complex. -/
theorem isInvertedBy_unitTwist : (cohomologyProperty (nullSystem S F R)).trW.IsInvertedBy
    ((unitTwist S F u).mapDerivedPlus ⋙ AdicComplex.of S F R) := fun _ _ _ hf ↦ by
  have h : cohomologyProperty (nullSystem S F R) ≤
      (cohomologyProperty (nullSystem S F R)).inverseImage (unitTwist S F u).mapDerivedPlus :=
    fun K hK j ↦ (nullSystem S F R).prop_of_iso
      (((unitTwist S F u).mapDerivedPlusHomologyIso j).symm.app K) (hK j)
  exact ObjectProperty.inverseImage_trW_isInverted _ _ _ _ (ObjectProperty.trW_monotone h _ hf)

/-- The twist of complexes of `ℓ`-adic Weil sheaves by a unit. -/
def adicTwist : AdicComplex S F R ⥤ AdicComplex S F R :=
  Localization.lift ((unitTwist S F u).mapDerivedPlus ⋙ AdicComplex.of S F R)
    (isInvertedBy_unitTwist S F u) (AdicComplex.of S F R)

/-- The twist of the complex of a complex of projective systems. -/
def adicTwistIso : AdicComplex.of S F R ⋙ adicTwist S F u ≅
    (unitTwist S F u).mapDerivedPlus ⋙ AdicComplex.of S F R :=
  Localization.fac _ _ _

instance : Localization.Lifting (AdicComplex.of S F R) (cohomologyProperty (nullSystem S F R)).trW
    ((unitTwist S F u).mapDerivedPlus ⋙ AdicComplex.of S F R) (adicTwist S F u) :=
  ⟨adicTwistIso S F u⟩

instance : (adicTwist S F u).Additive :=
  (Localization.functor_additive_iff (AdicComplex.of S F R)
    (cohomologyProperty (nullSystem S F R)).trW _).2
      (Functor.additive_of_iso (adicTwistIso S F u).symm)

instance : (adicTwist S F u).Linear R :=
  (Localization.functor_linear_iff (AdicComplex.of S F R)
    (cohomologyProperty (nullSystem S F R)).trW R
      ((unitTwist S F u).mapDerivedPlus ⋙ AdicComplex.of S F R) _).1 inferInstance

instance : (adicTwist S F u).CommShift ℤ :=
  Functor.commShiftOfLocalization (AdicComplex.of S F R)
    (cohomologyProperty (nullSystem S F R)).trW ℤ
      ((unitTwist S F u).mapDerivedPlus ⋙ AdicComplex.of S F R) _

instance : (adicTwist S F u).IsTriangulated := by
  have := Localization.essSurj_mapArrow (AdicComplex.of S F R)
    (cohomologyProperty (nullSystem S F R)).trW
  exact Functor.isTriangulated_of_precomp_iso (Localization.Lifting.iso (AdicComplex.of S F R)
    (cohomologyProperty (nullSystem S F R)).trW
      ((unitTwist S F u).mapDerivedPlus ⋙ AdicComplex.of S F R) _)

end Adic

variable [S.IsAlgebraic] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

/-- The twist of an equivariant complex by a unit is an equivariant complex. -/
theorem latticeComplex_unitTwist (u : (IntegerRing E)ˣ)
    (K : (latticeComplex S F E).FullSubcategory) :
    latticeComplex S F E ((unitTwist S F u).mapDerivedPlus.obj K.obj) := by
  have : (latticeComplex S F E).IsClosedUnderIsomorphisms :=
    inferInstanceAs (ObjectProperty.triangEnvelope _).IsClosedUnderIsomorphisms
  have : ((latticeComplex S F E).inverseImage
      (unitTwist S F u).mapDerivedPlus).IsStableUnderRetracts :=
    ⟨fun r h ↦ (ObjectProperty.triangEnvelope _).prop_of_retract (r.map _) h⟩
  suffices h : latticeComplex S F E ≤
      (latticeComplex S F E).inverseImage (unitTwist S F u).mapDerivedPlus from
    h _ K.property
  refine (ObjectProperty.triangEnvelope_le_iff _).2 ?_
  rintro _ ⟨V, hV, ⟨e⟩⟩
  exact (latticeComplex S F E).prop_of_iso
    ((singlePlusIso (unitTwist S F u)).symm.app V ≪≫ (unitTwist S F u).mapDerivedPlus.mapIso e)
    (ObjectProperty.le_triangEnvelope _ _ (ObjectProperty.prop_map_obj _ _ hV))

/-- The twist of the constructible complexes of Weil sheaves by a unit. -/
def latticeTwist (u : (IntegerRing E)ˣ) :
    (latticeComplex S F E).FullSubcategory ⥤ (latticeComplex S F E).FullSubcategory :=
  (latticeComplex S F E).lift
    ((latticeComplex S F E).ι ⋙ (unitTwist S F u).mapDerivedPlus)
    (latticeComplex_unitTwist S F u)

instance (u : (IntegerRing E)ˣ) : (latticeTwist S F u).Additive :=
  inferInstanceAs (ObjectProperty.lift _ _ _).Additive

instance (u : (IntegerRing E)ˣ) : (latticeTwist S F u).Linear (IntegerRing E) where
  map_smul f c := ObjectProperty.hom_ext _ ((unitTwist S F u).mapDerivedPlus.map_smul c f.hom)

variable [NeZero (ℓ : k)]

/-- The twist of a constructible complex by a unit is constructible. -/
theorem constructibleComplex_adicTwist (u : (IntegerRing E)ˣ)
    (K : (constructibleComplex S F E).FullSubcategory) :
    constructibleComplex S F E (((constructibleComplex S F E).ι ⋙ adicTwist S F u).obj K) := by
  have : ((constructibleComplex S F E).inverseImage (adicTwist S F u)).IsStableUnderRetracts :=
    ⟨fun r h ↦ (constructibleComplex S F E).prop_of_retract (r.map _) h⟩
  suffices h : constructibleComplex S F E ≤
      (constructibleComplex S F E).inverseImage (adicTwist S F u) from h _ K.property
  refine (ObjectProperty.triangEnvelope_le_iff _).2 ?_
  rintro _ ⟨V, hV, ⟨e⟩⟩
  exact ObjectProperty.le_triangEnvelope _ _ ⟨(unitTwist S F u).obj V, hV,
    ⟨(AdicComplex.of S F _).mapIso ((singlePlusIso (unitTwist S F u)).symm.app V) ≪≫
      (adicTwistIso S F u).symm.app _ ≪≫ (adicTwist S F u).mapIso e⟩⟩

/-- The twist of the constructible complexes of Weil sheaves by a unit. -/
def constructibleTwist (u : (IntegerRing E)ˣ) : (constructibleComplex S F E).FullSubcategory ⥤
    (constructibleComplex S F E).FullSubcategory :=
  (constructibleComplex S F E).lift _ (constructibleComplex_adicTwist S F u)

instance (u : (IntegerRing E)ˣ) : (constructibleTwist S F u).Additive :=
  inferInstanceAs (ObjectProperty.lift _ _ _).Additive

instance (u : (IntegerRing E)ˣ) : (constructibleTwist S F u).Linear (IntegerRing E) where
  map_smul f c := ObjectProperty.hom_ext _ ((adicTwist S F u).map_smul c f.hom)

/-- The twist of the constructible complex of a lattice. -/
def constructibleTwistIso (u : (IntegerRing E)ˣ) :
    constructibleOfLattice S F E ⋙ constructibleTwist S F u ≅
      latticeTwist S F u ⋙ constructibleOfLattice S F E :=
  NatIso.ofComponents (fun L ↦ ObjectProperty.isoMk _ ((adicTwistIso S F u).app L.obj))
    fun f ↦ ObjectProperty.hom_ext _ ((adicTwistIso S F u).hom.naturality f.hom)

/-- The tensor product of complexes with the constant sheaf of rank one on which the geometric
Frobenius automorphism acts by the unit `u`. -/
def complexTwist (u : (IntegerRing E)ˣ) : RationalComplex S F E ⥤ RationalComplex S F E :=
  ScalarExtension.mapKaroubi _ _ (constructibleTwist S F u)

instance (u : (IntegerRing E)ˣ) : (complexTwist S F u).Additive :=
  inferInstanceAs (ScalarExtension.mapKaroubi _ _ _).Additive

instance (u : (IntegerRing E)ˣ) : (complexTwist S F u).Linear (AlgebraicClosure ℚ_[ℓ]) :=
  inferInstanceAs ((ScalarExtension.mapKaroubi _ _ _).Linear _)

/-- The twist of a complex with a lattice. -/
def complexTwistIso (u : (IntegerRing E)ˣ) :
    ofLattice S F E ⋙ complexTwist S F u ≅ latticeTwist S F u ⋙ ofLattice S F E :=
  Functor.isoWhiskerLeft (constructibleOfLattice S F E)
    (ScalarExtension.ofKaroubiIso _ (constructibleTwist S F u)) ≪≫
      Functor.isoWhiskerRight (constructibleTwistIso S F u) (ScalarExtension.of _ _ _ ⋙ toKaroubi _)

end WebsterWilliamson.Weil
