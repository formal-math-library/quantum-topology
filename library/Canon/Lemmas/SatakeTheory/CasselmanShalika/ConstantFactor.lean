import Canon.Lemmas.LanglandsSatake.Convolution.LocalHomology
import Canon.Lemmas.LanglandsSatake.ExteriorProduct.ShriekPullbackProduct
import Canon.Lemmas.LanglandsSatake.ExternalProduct.AsTensor
import Canon.Lemmas.LanglandsSatake.ExternalProduct.ClosedPush
import Canon.Lemmas.LanglandsSatake.Fibre.TensorLeftUnit
import Canon.Lemmas.LanglandsSatake.SmoothProduct

/-!
# Inverse images of external products with one constant factor

Let `f : T ⟶ X` and `b : T ⟶ Y` be maps of smooth varieties and let `f^! M` be the functions on `T`
in one degree.  Then `(f, b)^! (M ⊠ B)` is a shift of `b^! B`.

## Main results

* `SatakeTheory.nonempty_holPull_externalProduct_iso`
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison DerivedCategory LanglandsSatake

namespace SatakeTheory

attribute [local instance] smooth_prod smooth_prodVariety quasiCompact_prodVariety
  smoothOfRelativeDimension_isStableUnderBaseChange

variable {k : Type u} [Field k] [CharZero k]

/-- `O ⊠ B` is the inverse image of `B`. -/
def structureExternalIso (X Y : Over (Spec (CommRingCat.of k))) [Smooth X.hom] [Smooth Y.hom]
    (B : SheafOfModules.{u} (differentialOperatorSheaf Y)) :
    ((externalProduct X Y).obj (structureModule X)).obj B ≅
      (transferBimodule (prod.snd : X ⨯ Y ⟶ Y)).sheafTensorOnSheaves.obj B :=
  eqToIso (externalProduct_obj_obj_eq (structureModule X) B) ≪≫
    (tensorModules (X ⨯ Y)).mapIso
      (Iso.prod (transferPullbackEvalIso (prod.fst : X ⨯ Y ⟶ X)) (Iso.refl _)) ≪≫
    (tensorFunctorLeftUnit.app _).symm

variable [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k)

/-- A holonomic module as a complex. -/
abbrev moduleComplex (X : SmoothVariety k)
    {M : SheafOfModules.{u} (differentialOperatorSheaf X.obj)}
    (hM : IsHolonomicDModule M) : Hol.{w} X :=
  ⟨(singleFunctor _ 0).obj M, haveI := X.property.1; holonomicComplexes_single X.obj hM⟩

/-- **One constant factor.** If `f^! M` is the functions in degree `r`, then `(f, b)^! (M ⊠ B)` is
`b^! B [-r - d]`. -/
theorem nonempty_holPull_externalProduct_iso {T X Y : SmoothVariety k} (x : T ⟶ prodVariety X Y)
    {M : SheafOfModules.{u} (differentialOperatorSheaf X.obj)}
    {B : SheafOfModules.{u} (differentialOperatorSheaf Y.obj)} (hB : IsHolonomicDModule B)
    (hMB : IsHolonomicDModule (((externalProduct X.obj Y.obj).obj M).obj B)) {r : ℤ} {d : ℕ}
    [SmoothOfRelativeDimension d (toSchemeHom (toPoint T))]
    (e : (shriekPullback (x ≫ prodVarietyFst X Y).hom).obj ((singleFunctor _ 0).obj M) ≅
      (singleFunctor _ r).obj (structureModule T.obj)) :
    Nonempty ((P.holPull x).obj (moduleComplex (prodVariety X Y) hMB) ≅
      ((P.holPull (x ≫ prodVarietySnd X Y)).obj (moduleComplex Y hB))⟦-(r + d)⟧) := by
  have := X.property.1
  have := Y.property.1
  have := T.property.1
  have := T.property.2.2
  let f := x ≫ prodVarietyFst X Y
  let s : T ⟶ prodVariety T Y :=
    ObjectProperty.homMk (prod.lift (𝟙 T.obj) (x ≫ prodVarietySnd X Y).hom)
  have hs₁ : s ≫ prodVarietyMap f Y = x := ObjectProperty.hom_ext _ (by
    change prod.lift (𝟙 T.obj) (x ≫ prodVarietySnd X Y).hom ≫ prod.map f.hom (𝟙 Y.obj) = x.hom
    rw [prod.lift_map, Category.id_comp, Category.comp_id]
    exact (prod.comp_lift x.hom prod.fst prod.snd).symm.trans
      ((congrArg (x.hom ≫ ·) prod.lift_fst_snd).trans (Category.comp_id _)))
  have hs₂ : s ≫ prodVarietySnd T Y = x ≫ prodVarietySnd X Y :=
    ObjectProperty.hom_ext _ (prod.lift_snd _ _)
  have : SmoothOfRelativeDimension d (toSchemeHom (prodVarietySnd T Y)) :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension d)
      (isPullback_prodVariety T Y) ‹_›
  obtain ⟨a⟩ := nonempty_shriekPullback_prod_map_externalProduct_iso_of_degree f.hom r B e
  obtain ⟨b⟩ := nonempty_shriekPullback_single_shift_iso (prodVarietySnd T Y) d B
  let i : (P.holPull (prodVarietyMap f Y)).obj (moduleComplex (prodVariety X Y) hMB) ≅
      ((P.holPull (prodVarietySnd T Y)).obj (moduleComplex Y hB))⟦-(r + d)⟧ :=
    (holonomicComplexes _).ι.preimageIso (a ≪≫
      (singleFunctor _ r).mapIso (structureExternalIso T.obj Y.obj B) ≪≫
      (((singleFunctors _).shiftIso (-r) r 0 (by omega)).app _).symm ≪≫
      (shiftFunctor _ (-r)).mapIso ((shiftFunctorCompIsoId _ (d : ℤ) (-d) (by omega)).app _).symm ≪≫
      ((shiftFunctorAdd' _ (-(d : ℤ)) (-r) (-(r + d)) (by omega)).app _).symm ≪≫
      (shiftFunctor _ (-(r + d))).mapIso b.symm ≪≫
      ((((holonomicComplexes _).ι.commShiftIso (-(r + d))).app
        ((P.holPull (prodVarietySnd T Y)).obj (moduleComplex Y hB))).symm))
  obtain ⟨c₁⟩ := P.nonempty_holPullComp s (prodVarietyMap f Y)
  obtain ⟨c₂⟩ := P.nonempty_holPullComp s (prodVarietySnd T Y)
  rw [hs₁] at c₁
  rw [hs₂] at c₂
  exact ⟨(c₁.app _).symm ≪≫ (P.holPull s).mapIso i ≪≫ ((P.holPull s).commShiftIso _).app _ ≪≫
    (shiftFunctor _ _).mapIso (c₂.app _)⟩

end SatakeTheory

end
