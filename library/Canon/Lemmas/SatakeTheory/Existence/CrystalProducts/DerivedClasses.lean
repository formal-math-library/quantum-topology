import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.DerivedSingle
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.ClassMaps
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-!
# Derived products and classes

The derived product of shifts of two objects is the shift of their product, naturally in both.  If
the product is exact in one variable, this carries products with classes in this variable to the
images of the classes.

## Main results

* `SatakeTheory.exists_derivedPairs_iso_left`: classes on the left.
* `SatakeTheory.exists_derivedPairs_iso_right`: classes on the right.
-/

universe w₁ w₂ w₃ w w' w''

open CategoryTheory Limits Abelian HomologicalComplex
open ComplexShape (up)
open DerivedCategory (singleFunctor)
open LanglandsSatake (derivedBifunctor)

noncomputable section

namespace SatakeTheory

section

variable {J A B : Type*} [Category* J] [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w'} B] [HasExt.{w₁} A] [HasExt.{w₂} B]
  (E : J ⥤ A ⥤ B) [∀ j, (E.obj j).Additive] [∀ j, PreservesFiniteLimits (E.obj j)]
  [∀ j, PreservesFiniteColimits (E.obj j)]

variable {E} {Λ : J × DerivedCategory A ⥤ DerivedCategory B} {d r s : ℤ}
  (i : Λ ≅ Functor.uncurry.obj (derivedBifunctor E) ⋙ shiftFunctor _ d)

/-- A shift of a family of exact functors on shifts of objects. -/
def familyShiftedIso (h : r + d = s) : (𝟭 J).prod (singleFunctor A 0 ⋙ shiftFunctor _ r) ⋙ Λ ≅
    Functor.uncurry.obj E ⋙ singleFunctor B 0 ⋙ shiftFunctor _ s :=
  Functor.isoWhiskerLeft ((𝟭 J).prod (singleFunctor A 0 ⋙ shiftFunctor _ r)) i ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft ((𝟭 J).prod (singleFunctor A 0))
      (familyShiftIso E r) ≪≫ Functor.isoWhiskerRight (familySingleIso E) (shiftFunctor _ r))
    (shiftFunctor _ d) ≪≫ Functor.isoWhiskerLeft (Functor.uncurry.obj E ⋙ singleFunctor B 0)
      (shiftFunctorAdd' _ r d s h).symm

/-- **Shifts of exact functors carry classes to classes.** -/
theorem map_classMap_comp {X Y : A} {n : ℕ} (x : Ext X Y n) (j : J) {r' s' : ℤ} (h : n + r = s)
    (hr : r + d = r') (hs : s + d = s') (h' : n + r' = s') :
    Λ.map (Prod.mkHom (𝟙 j) (classMap x h)) ≫ (familyShiftedIso i hs).hom.app (j, Y) =
      (familyShiftedIso i hr).hom.app (j, X) ≫ classMap (x.mapExactFunctor (E.obj j)) h' := by
  let F := E.obj j
  let σ (X : A) := (F.mapDerivedCategorySingleFunctor 0).hom.app X
  have e₁ : σ X ≫ (x.mapExactFunctor F).hom = x.hom.map F.mapDerivedCategory ≫ (σ Y)⟦(n : ℤ)⟧' := by
    rw [Ext.mapExactFunctor_hom]
    exact Iso.hom_inv_id_app_assoc _ _ _
  have e₂ : shiftedMap (x.hom.map F.mapDerivedCategory) h ≫ (σ Y)⟦s⟧' =
      (σ X)⟦r⟧' ≫ classMap (x.mapExactFunctor F) h := by
    rw [shiftedMap_comp_map, classMap, map_shiftedMap_comp, e₁]
  have e₃ : (Functor.uncurry.obj (derivedBifunctor E)).map (Prod.mkHom (𝟙 j) (classMap x h)) =
      F.mapDerivedCategory.map (classMap x h) :=
    (congrArg (· ≫ _) (congr_app ((derivedBifunctor E).map_id j) _)).trans (Category.id_comp _)
  exact (CommSq.vert_comp ⟨(i.hom.naturality _).trans (congrArg (_ ≫ (shiftFunctor _ d).map ·) e₃)⟩
    (CommSq.vert_comp ((CommSq.vert_comp ⟨map_shiftedMap F.mapDerivedCategory x.hom h⟩
      ⟨e₂⟩).map (shiftFunctor _ d)) ⟨shiftedMap_shift _ h hr hs h'⟩)).w

end

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D] [Abelian C₁] [Abelian C₂]
  [Abelian D] (F : C₁ ⥤ C₂ ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
  [∀ K : HomologicalComplex₂ D (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [HasDerivedCategory.{w} C₁] [HasDerivedCategory.{w'} C₂] [HasDerivedCategory.{w''} D]
  [HasExt.{w₃} D] (hF : ((quasiIso C₁ (up ℤ)).prod (quasiIso C₂ (up ℤ))).IsInvertedBy
    (totalPairs F ⋙ DerivedCategory.Q))

/-- **Derived products of objects in one degree, compatible with classes on the left.** -/
theorem exists_derivedPairs_iso_left [HasExt.{w₁} C₁] [∀ N, (F.flip.obj N).Additive]
    [∀ N, PreservesFiniteLimits (F.flip.obj N)] [∀ N, PreservesFiniteColimits (F.flip.obj N)] :
    ∃ β : ∀ {r s t : ℤ} (_ : r + s = t), (singleFunctor C₁ 0 ⋙ shiftFunctor _ r).prod
        (singleFunctor C₂ 0 ⋙ shiftFunctor _ s) ⋙ derivedPairs F hF ≅
          Functor.uncurry.obj F ⋙ singleFunctor D 0 ⋙ shiftFunctor _ t,
      ∀ {M M' : C₁} {n : ℕ} (x : Ext M M' n) (N : C₂) {r r' s t t' : ℤ} (h : r + s = t)
        (h' : r' + s = t') (hr : n + r = r') (ht : n + t = t'),
        (derivedPairs F hF).map (Prod.mkHom (classMap x hr) (𝟙 (((singleFunctor C₂ 0).obj N)⟦s⟧))) ≫
            (β h').hom.app (M', N) =
          (β h).hom.app (M, N) ≫ classMap (x.mapExactFunctor (F.flip.obj N)) ht := by
  let e {r s t : ℤ} (h : r + s = t) := familyShiftedIso (derivedSingleRightIso F hF s) h
  refine ⟨fun {r s t} h => NatIso.ofComponents (fun X => (e h).app (X.2, X.1)) fun φ =>
    ((e h).hom.naturality (Prod.mkHom φ.2 φ.1)).trans (congrArg
      (_ ≫ (singleFunctor D 0 ⋙ shiftFunctor _ t).map ·) ((F.map φ.1).naturality φ.2)), ?_⟩
  intro M M' n x N r r' s t t' h h' hr ht
  refine Eq.trans ?_ (map_classMap_comp (derivedSingleRightIso F hF s) x N hr h h' ht)
  exact congrArg (fun f => (derivedPairs F hF).map (Prod.mkHom (classMap x hr) f) ≫ _)
    ((singleFunctor C₂ 0 ⋙ shiftFunctor _ s).map_id N).symm

/-- **Derived products of objects in one degree, compatible with classes on the right.** -/
theorem exists_derivedPairs_iso_right [HasExt.{w₂} C₂] [∀ M, PreservesFiniteLimits (F.obj M)]
    [∀ M, PreservesFiniteColimits (F.obj M)] :
    ∃ β : ∀ {r s t : ℤ} (_ : r + s = t), (singleFunctor C₁ 0 ⋙ shiftFunctor _ r).prod
        (singleFunctor C₂ 0 ⋙ shiftFunctor _ s) ⋙ derivedPairs F hF ≅
          Functor.uncurry.obj F ⋙ singleFunctor D 0 ⋙ shiftFunctor _ t,
      ∀ (M : C₁) {N N' : C₂} {n : ℕ} (x : Ext N N' n) {r s s' t t' : ℤ} (h : r + s = t)
        (h' : r + s' = t') (hs : n + s = s') (ht : n + t = t'),
        (derivedPairs F hF).map (Prod.mkHom (𝟙 (((singleFunctor C₁ 0).obj M)⟦r⟧)) (classMap x hs)) ≫
            (β h').hom.app (M, N') =
          (β h).hom.app (M, N) ≫ classMap (x.mapExactFunctor (F.obj M)) ht := by
  refine ⟨fun {r s t} h => familyShiftedIso (derivedSingleLeftIso F hF r)
    ((add_comm s r).trans h), ?_⟩
  intro M N N' n x r s s' t t' h h' hs ht
  refine Eq.trans ?_ (map_classMap_comp (derivedSingleLeftIso F hF r) x M hs
    ((add_comm s r).trans h) ((add_comm s' r).trans h') ht)
  exact congrArg (fun f => (derivedPairs F hF).map (Prod.mkHom f (classMap x hs)) ≫ _)
    ((singleFunctor C₁ 0 ⋙ shiftFunctor _ r).map_id M).symm

end SatakeTheory

end
