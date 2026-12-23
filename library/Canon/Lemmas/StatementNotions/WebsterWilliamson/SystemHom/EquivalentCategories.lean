import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedHom.Criterion
import Canon.Lemmas.StatementNotions.WebsterWilliamson.SystemHom.DerivedEquivalence
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Derived

/-!
# Derived functors of two complexes in equivalent abelian categories

Let `T` be an equivalence of abelian categories. Let functors `H` and `H'` of two complexes, which
are contravariant in the first one, correspond to each other under `T`. Then their right derived
functors correspond to each other, and so do their cohomology functors.

## Main results

* `WebsterWilliamson.hasRightDerivedFunctor_of_equivalentCategories`: the functor `H'` has a right
  derived functor in both variables, if `H` has.
* `WebsterWilliamson.nonempty_derived_iso_of_equivalentCategories`: the right derived functors.
* `WebsterWilliamson.nonempty_homology_iso_of_equivalentCategories`: their cohomology functors.
-/

open CategoryTheory Functor Limits Opposite DerivedCategory

noncomputable section

namespace WebsterWilliamson

section

variable {C C' D D' : Type*} [Category* C] [Category* C'] [Category* D] [Category* D']

instance (F : C ⥤ D) (F' : C' ⥤ D') [F.IsEquivalence] [F'.IsEquivalence] :
    (F.prod F').IsEquivalence :=
  (F.asEquivalence.prod F'.asEquivalence).isEquivalence_functor

/-- Let `G` be inverse to `P`. The composition of a functor `E` of two variables with `G` before and
`T` after it, and with `P` before that, is the composition of `E` with `T`. -/
def compUncurryIso {P : C ⥤ D} {G : D ⥤ C} (e : P ⋙ G ≅ 𝟭 C) (E : Cᵒᵖ ⥤ C ⥤ C') (T : C' ⥤ D') :
    P.op.prod P ⋙ uncurry.obj (G.op ⋙ E ⋙ (whiskeringLeft _ _ _).obj G ⋙
      (whiskeringRight _ _ _).obj T) ≅ uncurry.obj E ⋙ T :=
  let e' : uncurry.obj (G.op ⋙ E ⋙ (whiskeringLeft _ _ _).obj G ⋙ (whiskeringRight _ _ _).obj T) ≅
      G.op.prod G ⋙ uncurry.obj E ⋙ T := NatIso.ofComponents fun _ ↦ Iso.refl _
  isoWhiskerLeft (P.op.prod P) e' ≪≫
    isoWhiskerRight (NatIso.prod (NatIso.op e).symm e) (uncurry.obj E ⋙ T)

end

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] (T : A ⥤ B)
  [T.Additive] [T.IsEquivalence]

instance : (T.mapHomologicalComplex (.up ℤ)).IsEquivalence :=
  have : T.asEquivalence.functor.PreservesZeroMorphisms := inferInstanceAs T.PreservesZeroMorphisms
  (T.asEquivalence.mapHomologicalComplex (.up ℤ)).isEquivalence_functor

instance : T.mapCochainComplexPlus.IsEquivalence where
  faithful := inferInstanceAs (ObjectProperty.lift _ _ _).Faithful
  full := inferInstanceAs (ObjectProperty.lift _ _ _).Full
  essSurj := ⟨fun K ↦
    have : T.asEquivalence.functor.Additive := inferInstanceAs T.Additive
    have : T.inv.Additive := T.asEquivalence.inverse_additive
    ⟨T.inv.mapCochainComplexPlus.obj K, ⟨ObjectProperty.isoMk _
      ((NatIso.mapHomologicalComplex T.asEquivalence.counitIso _ ≪≫
        mapHomologicalComplexIdIso _ _).app K.obj)⟩⟩⟩

variable [HasDerivedCategory A] [HasDerivedCategory B]

instance : T.mapDerivedCategory.IsEquivalence := by
  let Φ := T.mapHomologicalComplexUpToQuasiIsoLocalizerMorphism (.up ℤ)
  have : Φ.functor.IsEquivalence := inferInstanceAs (T.mapHomologicalComplex _).IsEquivalence
  have : Φ.IsInduced := ⟨by
    ext X Y f
    exact HomologicalComplex.quasiIso_map_iff_of_preservesHomology f T⟩
  have : Φ.IsLocalizedEquivalence := Φ.isLocalizedEquivalence_of_isInduced
  let : CatCommSq Φ.functor Q Q T.mapDerivedCategory := ⟨T.mapDerivedCategoryFactors.symm⟩
  exact Φ.isEquivalence Q Q _

/-- The functor on pairs of objects of the derived categories is the one on pairs of complexes. -/
def derivedPairsIso : derivedPairs A ⋙ T.mapDerivedPlus.op.prod T.mapDerivedPlus ≅
    T.mapCochainComplexPlus.op.prod T.mapCochainComplexPlus ⋙ derivedPairs B :=
  let e : Plus.Q ⋙ T.mapDerivedPlus ≅ T.mapCochainComplexPlus ⋙ Plus.Q :=
    isoWhiskerLeft (HomotopyCategory.Plus.quotient A) T.mapDerivedPlusFactors
  NatIso.prod (NatIso.op e.symm) e

variable [EnoughInjectives A] [EnoughInjectives B]
  {H : (CochainComplex A ℤ)ᵒᵖ × CochainComplex A ℤ ⥤ CochainComplex A ℤ}
  {H' : (CochainComplex B ℤ)ᵒᵖ × CochainComplex B ℤ ⥤ CochainComplex B ℤ}
  (φ : (T.mapHomologicalComplex _).op.prod (T.mapHomologicalComplex _) ⋙ H' ≅
    H ⋙ T.mapHomologicalComplex _)

/-- The functors `H` and `H'` correspond to each other, with values in the derived categories. -/
def boundedPairsIso :
    ((CochainComplex.Plus.ι A).op.prod (CochainComplex.Plus.ι A) ⋙ H ⋙ Q) ⋙ T.mapDerivedCategory ≅
      T.mapCochainComplexPlus.op.prod T.mapCochainComplexPlus ⋙
        (CochainComplex.Plus.ι B).op.prod (CochainComplex.Plus.ι B) ⋙ H' ⋙ Q :=
  isoWhiskerLeft ((CochainComplex.Plus.ι A).op.prod (CochainComplex.Plus.ι A))
    (isoWhiskerLeft H T.mapDerivedCategoryFactors ≪≫ isoWhiskerRight φ.symm Q)

include φ

/-- A functor of two complexes has a right derived functor, if it corresponds to such a functor
under an equivalence of abelian categories. -/
theorem hasRightDerivedFunctor_of_equivalentCategories
    [((CochainComplex.Plus.ι A).op.prod (CochainComplex.Plus.ι A) ⋙ H ⋙ Q).HasRightDerivedFunctor
      (quasiIsoPairs A)] :
    ((CochainComplex.Plus.ι B).op.prod (CochainComplex.Plus.ι B) ⋙ H' ⋙ Q).HasRightDerivedFunctor
      (quasiIsoPairs B) :=
  hasRightDerivedFunctor_of_equivalence (W := quasiIsoPairs A) (derivedPairsIso T)
    (boundedPairsIso T φ)

variable {RH : (Plus A)ᵒᵖ × Plus A ⥤ DerivedCategory A}
  (α : (CochainComplex.Plus.ι A).op.prod (CochainComplex.Plus.ι A) ⋙ H ⋙ Q ⟶ derivedPairs A ⋙ RH)
  [RH.IsRightDerivedFunctor α (quasiIsoPairs A)] {RH' : (Plus B)ᵒᵖ × Plus B ⥤ DerivedCategory B}
  (α' : (CochainComplex.Plus.ι B).op.prod (CochainComplex.Plus.ι B) ⋙ H' ⋙ Q ⟶
    derivedPairs B ⋙ RH') [RH'.IsRightDerivedFunctor α' (quasiIsoPairs B)]

include α α'

/-- The right derived functors of two functors of two complexes correspond to each other, if the
functors do under an equivalence of abelian categories. -/
theorem nonempty_derived_iso_of_equivalentCategories :
    Nonempty (RH ⋙ T.mapDerivedCategory ≅ T.mapDerivedPlus.op.prod T.mapDerivedPlus ⋙ RH') :=
  nonempty_iso_of_isRightDerivedFunctor (W := quasiIsoPairs A) (W' := quasiIsoPairs B)
    (derivedPairsIso T) (boundedPairsIso T φ) α α'

/-- Let `E` be the cohomology in degree `j` of the right derived functor of `H`. The one of `H'` is
the functor of two variables that corresponds to `E`. -/
theorem nonempty_homology_iso_of_equivalentCategories {j : ℤ} {E : (Plus A)ᵒᵖ ⥤ Plus A ⥤ A}
    (e : curry.obj (RH ⋙ DerivedCategory.homologyFunctor A j) ≅ E) {G : Plus B ⥤ Plus A}
    (e' : T.mapDerivedPlus ⋙ G ≅ 𝟭 _) :
    Nonempty (curry.obj (RH' ⋙ DerivedCategory.homologyFunctor B j) ≅ G.op ⋙ E ⋙
      (whiskeringLeft _ _ _).obj G ⋙ (whiskeringRight _ _ _).obj T) := by
  obtain ⟨ε⟩ := nonempty_derived_iso_of_equivalentCategories T φ α α'
  let ε' := isoWhiskerRight ε.symm (DerivedCategory.homologyFunctor B j) ≪≫
    isoWhiskerLeft RH (T.mapDerivedHomologyIso j) ≪≫
      isoWhiskerRight ((currying.counitIso.app _).symm ≪≫ uncurry.mapIso e) T ≪≫
        (compUncurryIso e' E T).symm
  exact ⟨curry.mapIso (((whiskeringLeft _ _ _).obj
    (T.mapDerivedPlus.op.prod T.mapDerivedPlus)).preimageIso ε') ≪≫ (currying.unitIso.app _).symm⟩

end WebsterWilliamson
