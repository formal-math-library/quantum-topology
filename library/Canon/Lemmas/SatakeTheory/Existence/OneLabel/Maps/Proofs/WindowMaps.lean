import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.WindowCrystals
import Canon.Lemmas.SatakeTheory.Existence.Proofs.SingleCrystals
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.PrestackWindow
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.WindowBounds

/-!
# Maps of crystals from D-modules, seen through windows

Let a window of a prestack in a smooth scheme have a smooth map to another smooth scheme, along
which the inverse image of some D-modules is fully faithful.  If half-twisted crystals on the
prestack are at the window the pullbacks of the crystals of these D-modules in one degree, then
their maps are those of the D-modules, and the degree bounds them at smooth charts.

## Main results

* `SatakeTheory.bijective_map_of_comp`: maps of composites of functors.
* `SatakeTheory.SchemeWindow.bijective_map_of_modules`: maps of the crystals.
* `SatakeTheory.SchemeWindow.hasChartBound_of_modules`: their bounds at smooth charts.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsTheory LanglandsTheory.CrystalPoint
open DerivedGeometry.SmoothCrystals (fromKFlat qcQuasiIso)
open SatakeTheory.OneLabel (Crystals crystalPullback)

namespace SatakeTheory

/-- A functor is bijective on maps if a second one is so on their images and the composite is
isomorphic to one that is. -/
theorem bijective_map_of_comp {A B C : Type*} [Category* A] [Category* B] [Category* C]
    {G : A ⥤ B} {U : B ⥤ C} {R : A ⥤ C} (e : G ⋙ U ≅ R) {a b : A}
    (hU : Function.Bijective (U.map : (G.obj a ⟶ G.obj b) → _))
    (hR : Function.Bijective (R.map : (a ⟶ b) → _)) : Function.Bijective (G.map : (a ⟶ b) → _) := by
  refine (Function.Bijective.of_comp_iff' hU _).1 ?_
  have h : U.map ∘ (G.map : (a ⟶ b) → _) = (e.symm.app a).homCongr (e.symm.app b) ∘ R.map :=
    funext fun f => by simp [Iso.homCongr]
  rw [h]
  exact ((e.symm.app a).homCongr (e.symm.app b)).bijective.comp hR

section Composites

variable {A B C D M N L K : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Category* M] [Category* N] [Category* L] [Category* K] {G : A ⥤ B} {U : B ⥤ C} {I : A ⥤ M}
  {F : M ⥤ N} {W : N ⥤ D} {R : D ⥤ C} {T : M ⥤ L} {S : L ⥤ K} {V : K ⥤ D}
  (e : G ⋙ U ≅ ((I ⋙ F) ⋙ W) ⋙ R) (j : F ⋙ W ≅ T ⋙ S ⋙ V)

include e j

/-- Values of a functor whose composite is isomorphic to a longer one. -/
theorem nonempty_obj_iso_of_comp (a : A) :
    Nonempty (U.obj (G.obj a) ≅ (V ⋙ R).obj (S.obj (T.obj (I.obj a)))) :=
  ⟨e.app a ≪≫ R.mapIso (j.app (I.obj a))⟩

/-- Maps of a functor whose composite is isomorphic to a longer one. -/
theorem bijective_map_of_comp_comp {a b : A}
    (hU : Function.Bijective (U.map : (G.obj a ⟶ G.obj b) → _))
    (hV : Function.Bijective ((V ⋙ R).map :
      (S.obj (T.obj (I.obj a)) ⟶ S.obj (T.obj (I.obj b))) → _))
    (hS : Function.Bijective (S.map : (T.obj (I.obj a) ⟶ T.obj (I.obj b)) → _))
    (hT : Function.Bijective (T.map : (I.obj a ⟶ I.obj b) → _))
    (hI : Function.Bijective (I.map : (a ⟶ b) → _)) :
    Function.Bijective (G.map : (a ⟶ b) → _) :=
  bijective_map_of_comp (e ≪≫ Functor.isoWhiskerRight (Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft I j) R) hU (hV.comp (hS.comp (hT.comp hI)))

end Composites

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k : Type u} [Field k] [CharZero k]

/-- The map of points of a map of schemes. -/
@[reducible] def schemeMapPoints {Y Z : (smoothSeparatedFiniteType k).FullSubcategory} (f : Z ⟶ Y) :
    (schemePrestack Z.obj).toBasedCategory ⥤ᵇ (schemePrestack Y.obj).toBasedCategory :=
  ClassicalPrestack.ofFunctorMap ((Scheme.schemePoints (.of k)).map f.hom)

theorem crystalPullback_schemeMapPoints {Y Z : (smoothSeparatedFiniteType k).FullSubcategory}
    (f : Z ⟶ Y) : crystalPullback (schemeMapPoints f) =
      (SSet.hoFunctor.map (Prestack.underlyingPullback
        ((Prestack.schemeDeRham k).map f.hom))).toFunctor :=
  rfl

variable [IsAlgClosed k]
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    SSet.hoFunctor.obj (Prestack.QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}
  (hE : ∀ Y, IsCrystalComparison Y (E Y))
  (hloc : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    (fromKFlat Y.obj ⋙ DerivedCategory.Q).IsLocalization
      ((qcQuasiIso Y.obj).inverseImage (fromKFlat Y.obj)))
  (hpull : ∀ {Y Z : (smoothSeparatedFiniteType k).FullSubcategory} (f : Z ⟶ Y),
    Nonempty (transferKFlat f.hom ⋙ (fromKFlat Z.obj ⋙ DerivedCategory.Q) ⋙ E Z ≅
      ((fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y) ⋙
        (SSet.hoFunctor.map (Prestack.underlyingPullback
          ((Prestack.schemeDeRham k).map f.hom))).toFunctor))
  {P : ClassicalPrestack k} {β : P.baseCenter} (hβ : β * β = 1) (V : SchemeWindow P β)
  {Y : (smoothSeparatedFiniteType k).FullSubcategory} (p : V.scheme ⟶ Y) [Smooth p.hom.left]
  {A : Type*} [Category* A] {I : A ⥤ DModule Y.obj} {d : ℤ} {G : A ⥤ Crystals P}
  (e : G ⋙ crystalPullback V.toPoints ≅
    ((I ⋙ DerivedCategory.singleFunctor (DModule Y.obj) d ⋙ E Y) ⋙
      crystalPullback (schemeMapPoints p)) ⋙ crystalPullback V.toScheme) {a b : A}

include hE hloc hpull hβ e in
/-- **Maps of crystals from D-modules**, seen through windows. -/
theorem SchemeWindow.bijective_map_of_modules [I.Full] [I.Faithful]
    [SSet.Quasicategory (Prestack.QCoh P.deRham : SSet.{u + 1})]
    (ha : negatedCrystalsOff (P.hoCentre β) V.off (G.obj a))
    (hb : negatedCrystals (P.hoCentre β) (G.obj b))
    (ha' : dModulesOff V.scheme V.compl ((transferDModule p.hom).obj (I.obj a)))
    (hp : Function.Bijective ((transferDModule p.hom).map : (I.obj a ⟶ I.obj b) → _)) :
    Function.Bijective (G.map : (a ⟶ b) → _) := by
  have h := V.isCrystalWindow (hE V.scheme) hβ
  obtain ⟨i⟩ := hpull p
  obtain ⟨j⟩ := nonempty_singleCrystal_pullback_iso p (hloc _) i d
  rw [crystalPullback_schemeMapPoints] at e
  exact bijective_map_of_comp_comp (S := DerivedCategory.singleFunctor (DModule V.scheme.obj) d) e j
    (h.bijective_source ha hb)
    (h.bijective_window ((withCohomology_singleFunctor_iff (fun i _ => dModulesOff_of_mono i) d).2
      ha')) ((Functor.FullyFaithful.ofFullyFaithful _).map_bijective _ _) hp
    ((Functor.FullyFaithful.ofFullyFaithful I).map_bijective _ _)

include hE hloc hpull hβ e in
/-- **Bounds of crystals from D-modules**, seen through windows. -/
theorem SchemeWindow.hasChartBound_of_modules
    [SSet.Quasicategory (Prestack.QCoh P.deRham : SSet.{u + 1})]
    (ha : negatedCrystalsOff (P.hoCentre β) V.off (G.obj a))
    (ha' : dModulesOff V.scheme V.compl ((transferDModule p.hom).obj (I.obj a))) {n : ℤ}
    (hn : d = V.dim - n) : HasChartBound P n (G.obj a).as.as ∧
      (G.obj a).as.as ∈ InfinityCat.leftOrthogonal _ {M | HasChartBound P n M} := by
  have h := V.isCrystalWindow (hE V.scheme) hβ
  obtain ⟨i⟩ := hpull p
  obtain ⟨j⟩ := nonempty_singleCrystal_pullback_iso p (hloc _) i d
  have h' : withCohomology (dModulesOff V.scheme V.compl)
      ((DerivedCategory.singleFunctor _ d).obj ((transferDModule p.hom).obj (I.obj a))) :=
    (withCohomology_singleFunctor_iff (fun i _ => dModulesOff_of_mono i) d).2 ha'
  rw [crystalPullback_schemeMapPoints] at e
  obtain ⟨e'⟩ := nonempty_obj_iso_of_comp
    (S := DerivedCategory.singleFunctor (DModule V.scheme.obj) d) e j a
  subst hn
  exact ⟨h.hasChartBound ha h' e' inferInstance,
    h.mem_leftOrthogonal_hasChartBound ((map_mul P.hoCentre β β).symm.trans
      ((congrArg P.hoCentre hβ).trans (map_one _))) ha h' e'⟩

end SatakeTheory

end
