import Canon.Lemmas.LanglandsSatake.DerivedCategory.ExactBifunctor
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedShift
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedSingle

/-!
# Families of exact functors on complexes and derived categories

A family of exact functors gives a family of functors of derived categories that is given by
complexes, commutes with shifts and is the given one on objects in degree zero, naturally in the
parameter of the family.

## Main definitions

* `SatakeTheory.complexFamily`, `SatakeTheory.complexFamilyFactors`: complexes.
* `SatakeTheory.familyShiftIso`: shifts.
* `SatakeTheory.familySingleIso`: objects in degree zero.
-/

noncomputable section

universe t t'

open CategoryTheory Limits HomologicalComplex
open ComplexShape (up)
open DerivedCategory (singleFunctor)
open LanglandsSatake (derivedBifunctor)
open StatementNotions.WebsterWilliamson (map_comp_singleComplexIso)

namespace SatakeTheory

variable {J A B : Type*} [Category* J] [Category* A] [Category* B]

/-- A family of additive functors on complexes. -/
def complexFamily [Preadditive A] [Preadditive B] (E : J ⥤ A ⥤ B) [∀ j, (E.obj j).Additive] :
    J × CochainComplex A ℤ ⥤ CochainComplex B ℤ where
  obj K := ((E.obj K.1).mapHomologicalComplex (up ℤ)).obj K.2
  map {K _} φ := (NatTrans.mapHomologicalComplex (E.map φ.1) (up ℤ)).app K.2 ≫
    ((E.obj _).mapHomologicalComplex (up ℤ)).map φ.2
  map_id K := by ext; simp
  map_comp φ ψ := by ext; simp

variable [Abelian A] [Abelian B] [HasDerivedCategory.{t} A] [HasDerivedCategory.{t'} B]

section

variable {F G : A ⥤ B} [F.Additive] [G.Additive] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] [PreservesFiniteLimits G] [PreservesFiniteColimits G] (α : F ⟶ G)

/-- A transformation of exact functors on derived categories is given by complexes. -/
theorem mapDerived_comp_factors (K : CochainComplex A ℤ) :
    (NatTrans.mapDerived α).app (DerivedCategory.Q.obj K) ≫ G.mapDerivedCategoryFactors.hom.app K =
      F.mapDerivedCategoryFactors.hom.app K ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex α (up ℤ)).app K) :=
  (Iso.eq_comp_inv (G.mapDerivedCategoryFactors.app K)).1
    ((NatTrans.mapDerived_app α K).trans (Category.assoc _ _ _).symm)

/-- A transformation of exact functors on objects in degree zero. -/
theorem mapDerived_comp_single (X : A) :
    (NatTrans.mapDerived α).app ((singleFunctor A 0).obj X) ≫
        (G.mapDerivedCategorySingleFunctor 0).hom.app X =
      (F.mapDerivedCategorySingleFunctor 0).hom.app X ≫ (singleFunctor B 0).map (α.app X) := by
  let S := (single A (up ℤ) 0).obj X
  have h (H : A ⥤ B) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H] :
      (H.mapDerivedCategorySingleFunctor 0).hom.app X = H.mapDerivedCategoryFactors.hom.app S ≫
        DerivedCategory.Q.map ((singleMapHomologicalComplex H (up ℤ) 0).hom.app X) :=
    (Iso.inv_comp_eq (H.mapDerivedCategoryFactors.app _)).1
      (H.mapDerivedCategoryFactors_inv_app_mapDerivedCategorySingleFunctor_hom_app X)
  rw [h, h]
  exact (CommSq.vert_comp ⟨mapDerived_comp_factors α S⟩
    ((CommSq.mk (map_comp_singleComplexIso X α)).map DerivedCategory.Q)).w

end

variable (E : J ⥤ A ⥤ B) [∀ j, (E.obj j).Additive] [∀ j, PreservesFiniteLimits (E.obj j)]
  [∀ j, PreservesFiniteColimits (E.obj j)]

/-- A family of exact functors on derived categories is given by complexes. -/
def complexFamilyFactors : (𝟭 J).prod DerivedCategory.Q ⋙
    Functor.uncurry.obj (derivedBifunctor E) ≅ complexFamily E ⋙ DerivedCategory.Q :=
  NatIso.ofComponents (fun K => (E.obj K.1).mapDerivedCategoryFactors.app K.2) fun {K L} φ =>
    (CommSq.horiz_comp ⟨mapDerived_comp_factors (E.map φ.1) K.2⟩
      ⟨(E.obj L.1).mapDerivedCategoryFactors_hom_naturality φ.2⟩).w.trans
        (congrArg (_ ≫ ·) (DerivedCategory.Q.map_comp _ _).symm)

/-- A family of exact functors on derived categories commutes with shifts. -/
def familyShiftIso (r : ℤ) : (𝟭 J).prod (shiftFunctor _ r) ⋙
      Functor.uncurry.obj (derivedBifunctor E) ≅
    Functor.uncurry.obj (derivedBifunctor E) ⋙ shiftFunctor _ r :=
  NatIso.ofComponents (fun K => ((E.obj K.1).mapDerivedCategory.commShiftIso r).app K.2)
    fun {K L} φ => (CommSq.horiz_comp
      ⟨(NatTrans.shift_app_comm (NatTrans.mapDerived (E.map φ.1)) r K.2).symm⟩
      ⟨(E.obj L.1).mapDerivedCategory.commShiftIso_hom_naturality φ.2 r⟩).w.trans
        (congrArg (_ ≫ ·) (Functor.map_comp _ _ _).symm)

/-- A family of exact functors on objects in degree zero. -/
def familySingleIso : (𝟭 J).prod (singleFunctor A 0) ⋙
      Functor.uncurry.obj (derivedBifunctor E) ≅ Functor.uncurry.obj E ⋙ singleFunctor B 0 :=
  NatIso.ofComponents (fun X => ((E.obj X.1).mapDerivedCategorySingleFunctor 0).app X.2)
    fun {X Y} φ => (CommSq.horiz_comp ⟨mapDerived_comp_single (E.map φ.1) X.2⟩
      ⟨((E.obj Y.1).mapDerivedCategorySingleFunctor 0).hom.naturality φ.2⟩).w.trans
        (congrArg (_ ≫ ·) (Functor.map_comp _ _ _).symm)

end SatakeTheory
