import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.DualHomology
import Canon.Lemmas.StatementNotions.WebsterWilliamson.SystemHom.Comparison
import Canon.Lemmas.StatementNotions.WebsterWilliamson.SystemHom.EquivalentCategories
import Canon.StatementNotions.WebsterWilliamson.WeightsSystem.DerivedHom

/-!
# The right derived functor of the complex of the maps between two complexes of Weil sheaves

The complex `Hom(K, L)` of the sheaves of maps between two complexes of Weil sheaves has a right
derived functor in both variables, for complexes that are bounded below. The sheaves `Ext^j(K, L)`
are its cohomology sheaves, naturally in `K` and `L`.

## Main results

* `WebsterWilliamson.Weil.hasRightDerivedFunctor_homSystem`: the right derived functor exists.
* `WebsterWilliamson.Weil.nonempty_homology_extSystem_iso`: the sheaves `Ext^j(K, L)` are the
  cohomology sheaves of every right derived functor.
-/

open CategoryTheory DerivedCategory Functor

namespace WebsterWilliamson

/-- Let a functor `H` of two complexes correspond to the complex of the sheaves of maps on a site,
under an equivalence `T` of abelian categories. The cohomology of its right derived functor is the
functor of two variables that corresponds to the sheaves `Ext^j`. -/
theorem nonempty_homology_iso_extSheaf {C : Type 1} [Category.{0} C] [EssentiallySmall.{0} C]
    {J : GrothendieckTopology C} {R : Type} [CommRing R]
    [HasDerivedCategory.{1} (Sheaf J (ModuleCat.{0} R))] {B : Type*} [Category* B] [Abelian B]
    [EnoughInjectives B] [HasDerivedCategory B] (T : Sheaf J (ModuleCat.{0} R) ⥤ B) [T.Additive]
    [T.IsEquivalence] {H : (CochainComplex B ℤ)ᵒᵖ × CochainComplex B ℤ ⥤ CochainComplex B ℤ}
    (φ : homFunctor J R ⋙ T.mapHomologicalComplex _ ≅
      (T.mapHomologicalComplex _).op.prod (T.mapHomologicalComplex _) ⋙ H)
    {RH : (Plus B)ᵒᵖ × Plus B ⥤ DerivedCategory B}
    (α : (CochainComplex.Plus.ι B).op.prod (CochainComplex.Plus.ι B) ⋙ H ⋙ Q ⟶
      derivedPairs B ⋙ RH) [RH.IsRightDerivedFunctor α (quasiIsoPairs B)]
    {G : Plus B ⥤ Plus (Sheaf J (ModuleCat.{0} R))} (e : T.mapDerivedPlus ⋙ G ≅ 𝟭 _) (j : ℤ) :
    Nonempty (curry.obj (RH ⋙ DerivedCategory.homologyFunctor B j) ≅
      G.op ⋙ extSheaf J R j ⋙ (whiskeringLeft _ _ _).obj G ⋙ (whiskeringRight _ _ _).obj T) := by
  obtain ⟨e', -⟩ := exists_homology_extSheaf_iso (derivedBifunctorUnit (homFunctor J R)) j
  exact nonempty_homology_iso_of_equivalentCategories T φ.symm
    (derivedBifunctorUnit (homFunctor J R)) α (curry.mapIso e' ≪≫ (currying.unitIso.app _).symm) e

namespace Weil

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

instance hasRightDerivedFunctor_homSystem :
    ((CochainComplex.Plus.ι (WeilSystem S F R)).op.prod (CochainComplex.Plus.ι _) ⋙
      homSystem S F R ⋙ Q).HasRightDerivedFunctor (quasiIsoPairs _) :=
  let _ := HasDerivedCategory.standard (Charts.WeilSheaf S F R)
  hasRightDerivedFunctor_of_equivalentCategories (toSystem S F R) (homSystemIso S F R).symm

/-- The sheaves `Ext^j(K, L)` are the cohomology sheaves of the right derived functor of the complex
`Hom(K, L)` of the sheaves of maps, naturally in `K` and `L`. -/
theorem nonempty_homology_extSystem_iso
    {RF : (Plus (WeilSystem S F R))ᵒᵖ × Plus (WeilSystem S F R) ⥤
      DerivedCategory (WeilSystem S F R)}
    (α : (CochainComplex.Plus.ι (WeilSystem S F R)).op.prod (CochainComplex.Plus.ι _) ⋙
      homSystem S F R ⋙ Q ⟶ derivedPairs _ ⋙ RF)
    [RF.IsRightDerivedFunctor α (quasiIsoPairs _)] (j : ℤ) :
    Nonempty (RF ⋙ DerivedCategory.homologyFunctor _ j ≅ uncurry.obj (extSystem S F R j)) := by
  let _ := HasDerivedCategory.standard (Charts.WeilSheaf S F R)
  obtain ⟨e⟩ : Nonempty (curry.obj (RF ⋙ _) ≅ extSystem S F R j) :=
    nonempty_homology_iso_extSheaf (toSystem S F R) (homSystemIso S F R) α
      (derivedInverseIso S F R) j
  exact ⟨(currying.counitIso.app _).symm ≪≫ uncurry.mapIso e⟩

end Weil

end WebsterWilliamson
