import Canon.Lemmas.CategoryTheory.CategoricalPullback
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.ForgetGroup
import Canon.Lemmas.WebsterWilliamson.Approximation.ConstructibleDescent
import Canon.Lemmas.WebsterWilliamson.Approximation.Intervals
import Canon.Lemmas.WebsterWilliamson.Approximation.SpaceSquare

/-!
# Equivariant complexes as triples

Let a group `G` act on varieties `X` and `P`, and let `P → X` be an equivariant map. Bernstein and
Lunts describe the equivariant complexes on `X` by triples: a complex on `X`, a complex on the
quotient of `P` by `G`, and an isomorphism between their inverse images on `P`.

## Main definitions

* `WebsterWilliamson.Adic.Triple`: the triples.
* `WebsterWilliamson.Adic.toTriple`: the triple of an equivariant complex.

## Main result

* `WebsterWilliamson.Adic.isEquivalence_toTriple`
-/

open CategoryTheory DerivedCategory Limits CategoricalPullback FurtherNotions.WebsterWilliamson
open Supplements.WebsterWilliamson (constructibleModule)

noncomputable section

namespace WebsterWilliamson.Adic

open QuotientStack

variable {k : Type} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]

/-- The constructible complexes with cohomology in the degrees from `a` to `b`. -/
abbrev IntervalComplex (S : QuotientStack k) [S.IsAlgebraic] (F : Type) [Field F] [Algebra k F]
    [IsAlgClosure k F] (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))
    [FiniteDimensional ℚ_[ℓ] E] (a b : ℤ) : Type _ :=
  ObjectProperty.FullSubcategory fun K : (constructibleComplex S F E).FullSubcategory ↦
    K.obj.IsGE a ∧ K.obj.IsLE b

variable {P S : QuotientStack k} [P.IsAlgebraic] [S.IsAlgebraic] {φ : Map P S} (hφ : φ.IsSmooth)
  (hφ' : φ.onSpace.IsSmooth) (F : Type) [Field F] [Algebra k F] [IsAlgClosure k F]
  (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) [FiniteDimensional ℚ_[ℓ] E] (a b : ℤ)

/-- The triples for an equivariant map `P → X`: a complex on `X` in the degrees from `a` to `b`, a
complex on the quotient of `P`, and an isomorphism between their inverse images on `P`. -/
abbrev Triple : Type _ :=
  CategoricalPullback (ObjectProperty.ι _ ⋙ latticeInverseImage F hφ' E :
    IntervalComplex S.spaceStack F E a b ⥤ _) (forgetGroup P F E)

/-- The underlying complex has its cohomology in the same degrees. -/
def forgetInterval (S : QuotientStack k) [S.IsAlgebraic] :
    IntervalComplex S F E a b ⥤ IntervalComplex S.spaceStack F E a b :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ forgetGroup S F E) fun K ↦
    ⟨(isGE_mapDerivedPlus_iff _).2 K.property.1, (isLE_mapDerivedPlus_iff _).2 K.property.2⟩

/-- The complexes on the quotient of `X`, with their inverse images on `X` and on the quotient of
`P`. -/
def tripleSquare : CatCommSqOver (ObjectProperty.ι _ ⋙ latticeInverseImage F hφ' E :
    IntervalComplex S.spaceStack F E a b ⥤ _) (forgetGroup P F E) (IntervalComplex S F E a b) where
  fst := forgetInterval F E a b S
  snd := ObjectProperty.ι _ ⋙ latticeInverseImage F hφ E
  iso := Functor.isoWhiskerLeft (ObjectProperty.ι _) (forgetGroupSquare hφ hφ' F E).symm

/-- The triple of an equivariant complex on `X`: the underlying complex and the inverse image on the
quotient of `P`. -/
def toTriple : IntervalComplex S F E a b ⥤ Triple hφ' F E a b :=
  (CatCommSqOver.toFunctorToCategoricalPullback _ _ _).obj (tripleSquare hφ hφ' F E a b)

variable {F E a b} {n : ℤ}

theorem cohomologyProperty_constructibleModule {K : Plus (ModuleSystem S F E)}
    (hK : constructibleComplex S F E K) : cohomologyProperty (constructibleModule S F E) K :=
  (Supplements.ModuleSystem.triangEnvelope_iff.1 hK).1

/-- Let the inverse image be fully faithful for maps to constructible sheaves up to degree `n`. Then
it is fully faithful on the complexes in an interval of length less than `n`. -/
theorem full_and_faithful_interval (h : ∀ V, constructibleModule S F E V →
      Plus.TStructure.t.IsFullUpTo (adicInverseImage F hφ E).mapDerivedPlus n
        ((Plus.singleFunctor _ 0).obj V)) (hab : b ≤ n + a) :
    (ObjectProperty.ι _ ⋙ latticeInverseImage F hφ E : IntervalComplex S F E a b ⥤ _).Full ∧
      (ObjectProperty.ι _ ⋙ latticeInverseImage F hφ E :
        IntervalComplex S F E a b ⥤ _).Faithful := by
  have key (K L : IntervalComplex S F E a b) :
      Function.Bijective
        ((adicInverseImage F hφ E).mapDerivedPlus.map : (K.obj.obj ⟶ L.obj.obj) → _) := by
    have hL := isFullUpTo_of_cohomologyProperty h
      (cohomologyProperty_constructibleModule L.obj.property) L.property.1 L.property.2
    have := K.property.2
    exact ⟨hL.injective _ (Plus.TStructure.t.isLE_of_le K.obj.obj b _),
      hL.surjective _ (Plus.TStructure.t.isLE_of_le K.obj.obj b _)⟩
  exact ⟨⟨fun {K L} f ↦ by
      obtain ⟨g, hg⟩ := (key K L).2 f.hom
      exact ⟨ObjectProperty.homMk (ObjectProperty.homMk g), ObjectProperty.hom_ext _ hg⟩⟩,
    ⟨fun {K L} f g h ↦ ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _
      ((key K L).1 congr(($h).hom)))⟩⟩

/-- Let `P → X` have the following properties. Up to degree `n`, the inverse images are fully
faithful for maps to constructible sheaves on `X`, with and without the group. A constructible sheaf
on the quotient of `P` comes from the quotient of `X`, if its inverse image on `P` comes from `X`.
Then the equivariant complexes in an interval of length less than `n` are the triples. -/
theorem isEquivalence_toTriple [(adicInverseImage F hφ' E).Faithful]
    (h : ∀ V, constructibleModule S F E V →
      Plus.TStructure.t.IsFullUpTo (adicInverseImage F hφ E).mapDerivedPlus n
        ((Plus.singleFunctor _ 0).obj V))
    (h' : ∀ V, constructibleModule S.spaceStack F E V →
      Plus.TStructure.t.IsFullUpTo (adicInverseImage F hφ' E).mapDerivedPlus n
        ((Plus.singleFunctor _ 0).obj V))
    (hd : ∀ W, (constructibleModule S.spaceStack F E).map (adicInverseImage F hφ' E)
        ((adicInverseImage F P.isSmooth_fromSpace E).obj W) →
      (constructibleModule S F E).map (adicInverseImage F hφ E) W) (hab : b < n + a) :
    (toTriple hφ hφ' F E a b).IsEquivalence := by
  obtain ⟨_, _⟩ := full_and_faithful_interval hφ h hab.le
  obtain ⟨_, _⟩ := full_and_faithful_interval hφ' h' hab.le
  have : (tripleSquare hφ hφ' F E a b).snd.Full := ‹_›
  have : (tripleSquare hφ hφ' F E a b).snd.Faithful := ‹_›
  have : (adicInverseImage F hφ E).Faithful :=
    Functor.Faithful.of_comp_iso (spaceSquare hφ hφ' F E)
  refine isEquivalence_of_fullyFaithful _ fun K N e ↦ ?_
  let G := adicInverseImage F hφ' E
  let T := adicInverseImage F P.isSmooth_fromSpace E
  let i : G.mapDerivedPlus.obj K.obj.obj ≅ T.mapDerivedPlus.obj N.obj :=
    (ObjectProperty.ι _).mapIso e
  have hN (j : ℤ) : (constructibleModule S F E).map (adicInverseImage F hφ E)
      ((Plus.homologyFunctor _ j).obj N.obj) :=
    hd _ ⟨_, cohomologyProperty_constructibleModule K.obj.property j,
      ⟨(G.mapDerivedPlusHomologyIso j).symm.app K.obj.obj ≪≫
        (Plus.homologyFunctor _ j).mapIso i ≪≫ (T.mapDerivedPlusHomologyIso j).app N.obj⟩⟩
  have := (isGE_mapDerivedPlus_iff G).2 K.property.1
  have := (isLE_mapDerivedPlus_iff G).2 K.property.2
  have ha : N.obj.IsGE a :=
    (isGE_mapDerivedPlus_iff T).1 (Plus.TStructure.t.isGE_of_iso i a)
  have hb : N.obj.IsLE b :=
    (isLE_mapDerivedPlus_iff T).1 (Plus.TStructure.t.isLE_of_iso i b)
  obtain ⟨L, hL, hLa, hLb, ⟨l⟩⟩ := exists_mapDerivedPlus_iso h hN ha hb hab
  have hL' : constructibleComplex S F E L :=
    constructibleComplex_of_inverseImage hφ hL (ObjectProperty.prop_of_iso _ l.symm N.property)
  exact ⟨⟨⟨L, hL'⟩, hLa, hLb⟩, ⟨ObjectProperty.isoMk _ l⟩⟩

end WebsterWilliamson.Adic
