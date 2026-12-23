import Canon.Lemmas.InfinityCat.Monadicity.ComparisonCriterion
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.Proofs.CrystalPullback
import Canon.Lemmas.SatakeTheory.Existence.Proofs.DiscreteFunctors
import Canon.Lemmas.SatakeTheory.Existence.SquareMaps
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.CrystalMapSpaces

/-!
# Crystals of D-modules in one degree

The pullback of the crystal of a D-module in one degree along a smooth map is the crystal of its
inverse image.  On the mapping spaces between the crystals of two modules it is a homotopy
equivalence as soon as the inverse image is bijective on the maps between the modules.

## Main results

* `SatakeTheory.nonempty_singleCrystal_pullback_iso`: the pullbacks.
* `SatakeTheory.isHomotopyEquivalence_mapSpaceMap_singleCrystal`: the mapping spaces.
* `SatakeTheory.exists_isInvertibleEdge_pullback_single`: two pullbacks of one crystal.
-/

universe w u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsTheory LanglandsTheory.CrystalPoint
open DerivedGeometry.SmoothCrystals (qcQuasiIso fromKFlat)

noncomputable section

namespace SatakeTheory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k : Type u} [Field k] [CharZero k] {X Y : (smoothSeparatedFiniteType k).FullSubcategory}
  [HasDerivedCategory.{w} (DModule X.obj)] [HasDerivedCategory.{w} (DModule Y.obj)]
  {E : DerivedCategory (DModule X.obj) ⥤
    hoFunctor.obj (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1})}
  {E' : DerivedCategory (DModule Y.obj) ⥤
    hoFunctor.obj (QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}

/-- The crystal of a D-module in one degree has homology in one degree. -/
theorem IsCrystalComparison.chartsVanish_single (hE : IsCrystalComparison X E) {M : DModule X.obj}
    {d : ℤ} {F : (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1}) _⦋0⦌}
    (e : hoObj F ≅ E.obj ((DerivedCategory.singleFunctor (DModule X.obj) d).obj M)) {n : ℤ}
    (hn : n ≠ -d) : ChartsVanish F n := by
  refine (hE.chartsVanish_iff e.symm n).2 ?_
  have : ((DerivedCategory.singleFunctor (DModule X.obj) d).obj M).IsGE d := inferInstance
  have : ((DerivedCategory.singleFunctor (DModule X.obj) d).obj M).IsLE d := inferInstance
  rcases lt_or_gt_of_ne (show -n ≠ d by omega) with h | h
  · exact DerivedCategory.isZero_of_isGE _ d _ h
  · exact DerivedCategory.isZero_of_isLE _ d _ h

variable (f : Y ⟶ X) [Smooth f.hom.left]
  (hloc : (fromKFlat X.obj ⋙ DerivedCategory.Q).IsLocalization
    ((qcQuasiIso X.obj).inverseImage (fromKFlat X.obj)))
  (i : transferKFlat f.hom ⋙ (fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E' ≅
    ((fromKFlat X.obj ⋙ DerivedCategory.Q) ⋙ E) ⋙
      (hoFunctor.map (underlyingPullback ((schemeDeRham k).map f.hom))).toFunctor)

include hloc i

/-- **Pullbacks of crystals of D-modules in one degree** along smooth maps. -/
theorem nonempty_singleCrystal_pullback_iso (d : ℤ) :
    Nonempty ((DerivedCategory.singleFunctor (DModule X.obj) d ⋙ E) ⋙
        (hoFunctor.map (underlyingPullback ((schemeDeRham k).map f.hom))).toFunctor ≅
      transferDModule f.hom ⋙ DerivedCategory.singleFunctor (DModule Y.obj) d ⋙ E') := by
  have := preservesFiniteLimits_transferDModule f.hom
  have := preservesFiniteColimits_transferDModule f.hom
  obtain ⟨j⟩ := nonempty_mapDerivedCategory_transferDModule_iso f.hom i
  exact ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ j.symm ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
      ((transferDModule f.hom).mapDerivedCategorySingleFunctor d) E' ≪≫ Functor.associator _ _ _⟩

theorem nonempty_hoObj_pullback_iso {d : ℤ} {M : DModule X.obj}
    {F : (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1}) _⦋0⦌}
    (e : hoObj F ≅ E.obj ((DerivedCategory.singleFunctor (DModule X.obj) d).obj M)) :
    Nonempty (hoObj ((underlyingPullback ((schemeDeRham k).map f.hom)).app _ F) ≅
      E'.obj ((DerivedCategory.singleFunctor (DModule Y.obj) d).obj
        ((transferDModule f.hom).obj M))) := by
  obtain ⟨α⟩ := nonempty_singleCrystal_pullback_iso f hloc i d
  exact ⟨((hoFunctor.map (underlyingPullback
    ((schemeDeRham k).map f.hom))).toFunctor.mapIso e).trans (α.app M)⟩

/-- **Pullback is fully faithful on crystals of D-modules in one degree** where the inverse image of
D-modules is. -/
theorem isHomotopyEquivalence_mapSpaceMap_singleCrystal (hE : IsCrystalComparison X E)
    (hE' : IsCrystalComparison Y E') {d : ℤ} {M M' : DModule X.obj}
    (hM : Function.Bijective ((transferDModule f.hom).map : (M ⟶ M') → _))
    {F F' : (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1}) _⦋0⦌}
    (e : hoObj F ≅ E.obj ((DerivedCategory.singleFunctor (DModule X.obj) d).obj M))
    (e' : hoObj F' ≅ E.obj ((DerivedCategory.singleFunctor (DModule X.obj) d).obj M')) :
    InfinityFoundations.IsHomotopyEquivalence
      (mapSpaceMap (underlyingPullback ((schemeDeRham k).map f.hom)) F F') := by
  obtain ⟨α⟩ := nonempty_singleCrystal_pullback_iso f hloc i d
  obtain ⟨j⟩ := nonempty_hoObj_pullback_iso f hloc i e
  obtain ⟨j'⟩ := nonempty_hoObj_pullback_iso f hloc i e'
  have := hE.isEquivalence
  have := hE'.isEquivalence
  have := quasicategory_qcoh ((schemeDeRham k).obj X.obj)
  have := quasicategory_qcoh ((schemeDeRham k).obj Y.obj)
  exact isHomotopyEquivalence_mapSpaceMap_of_discrete _
    (exists_filler_mapSpace_of_chartsVanish X (d := -d)
      (fun n hn => hE.chartsVanish_single e (by omega))
      fun n hn => hE.chartsVanish_single e' (by omega))
    (exists_filler_mapSpace_of_chartsVanish Y (d := -d)
      (fun n hn => hE'.chartsVanish_single j (by omega))
      fun n hn => hE'.chartsVanish_single j' (by omega))
    (bijective_map_of_square α hM e e')

/-- Two pullbacks of the crystal of a D-module in one degree are equivalent if the inverse images of
the module are isomorphic. -/
theorem exists_isInvertibleEdge_pullback_single (f' : Y ⟶ X) [Smooth f'.hom.left]
    (i' : transferKFlat f'.hom ⋙ (fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E' ≅
      ((fromKFlat X.obj ⋙ DerivedCategory.Q) ⋙ E) ⋙
        (hoFunctor.map (underlyingPullback ((schemeDeRham k).map f'.hom))).toFunctor)
    {d : ℤ} {M : DModule X.obj}
    (hM : Nonempty ((transferDModule f.hom).obj M ≅ (transferDModule f'.hom).obj M))
    {F : (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1}) _⦋0⦌}
    (e : hoObj F ≅ E.obj ((DerivedCategory.singleFunctor (DModule X.obj) d).obj M)) :
    ∃ a : Edge ((underlyingPullback ((schemeDeRham k).map f.hom)).app _ F)
      ((underlyingPullback ((schemeDeRham k).map f'.hom)).app _ F), IsInvertibleEdge a := by
  obtain ⟨j⟩ := nonempty_hoObj_pullback_iso f hloc i e
  obtain ⟨j'⟩ := nonempty_hoObj_pullback_iso f' hloc i' e
  obtain ⟨ι⟩ := hM
  have := quasicategory_qcoh ((schemeDeRham k).obj Y.obj)
  exact exists_isInvertibleEdge_of_iso (j ≪≫
    E'.mapIso ((DerivedCategory.singleFunctor (DModule Y.obj) d).mapIso ι) ≪≫ j'.symm)

end SatakeTheory

end
