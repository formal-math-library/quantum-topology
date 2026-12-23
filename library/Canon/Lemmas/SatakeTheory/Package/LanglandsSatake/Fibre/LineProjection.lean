import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilyChartProduct
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.ProjectionClasses

/-!
# Projections from products with a line

A map `p : Z ⟶ X` cartesian over the projection of the line to the point is the projection from the
product with the line, so inverse image along it is bijective on classes of holonomic modules. With
a further factor it stays such a map.

## Main results

* `LanglandsSatake.isPullback_lineProjection_prodVarietyMap`
* `LanglandsSatake.bijective_comp_mapExactFunctor_of_isPullback_line`
-/

universe w w₁ w₂ u

open CategoryTheory Limits Abelian AlgebraicGeometry DerivedCategory DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison

noncomputable section

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

variable {k : Type u} [Field k] {Z X : SmoothVariety k} {p : Z ⟶ X} {q : Z ⟶ affineLineVariety}
  (H : IsPullback (toSchemeHom q) (toSchemeHom p) (toSchemeHom (toPoint affineLineVariety))
    (toSchemeHom (toPoint X)))

include H in
/-- A further factor keeps a projection from a product with the line. -/
theorem isPullback_lineProjection_prodVarietyMap (Y : SmoothVariety k) :
    IsPullback (toSchemeHom (prodVarietyFst Z Y ≫ q)) (toSchemeHom (prodVarietyMap p Y))
      (toSchemeHom (toPoint affineLineVariety)) (toSchemeHom (toPoint (prodVariety X Y))) := by
  rw [hom_ext_point (toPoint (prodVariety X Y)) (prodVarietyFst X Y ≫ toPoint X)]
  exact (isPullback_prodVarietyFst Z X Y p).paste_horiz H

include H in
/-- A map cartesian over the line is the projection from the product with it. -/
theorem exists_iso_pullbackVariety_line :
    ∃ f : Z ≅ pullbackVariety (toPoint affineLineVariety) (toPoint X),
      f.hom ≫ pullbackSnd (toPoint affineLineVariety) (toPoint X) = p := by
  have h := isPullback_pullbackVariety (toPoint (affineLineVariety (k := k))) (toPoint X)
  let e := H.isoIsPullback _ _ h
  have he : e.hom ≫ toSchemeHom (pullbackSnd (toPoint affineLineVariety) (toPoint X)) =
      toSchemeHom p := H.isoIsPullback_hom_snd _ _ h
  refine ⟨(smoothSeparated k).isoMk (Over.isoMk e ?_),
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext he)⟩
  rw [← Over.w p.hom, ← Over.w (pullbackSnd (toPoint affineLineVariety) (toPoint X)).hom]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ X.obj.hom) he)

variable [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k)
  [HasExt.{w₁} (SheafOfModules.{u} (differentialOperatorSheaf X.obj))]
  [HasExt.{w₂} (SheafOfModules.{u} (differentialOperatorSheaf Z.obj))]
  [PreservesFiniteLimits (modulePullback p.hom)]
  [PreservesFiniteColimits (modulePullback p.hom)]
  {O₀ N : SheafOfModules.{u} (differentialOperatorSheaf X.obj)}
  {O : SheafOfModules.{u} (differentialOperatorSheaf Z.obj)}
  (hO : haveI := X.property.1; IsHolonomicDModule O₀)
  (hN : haveI := X.property.1; IsHolonomicDModule N)
  (u : O ⟶ (modulePullback p.hom).obj O₀) [IsIso u] (m : ℕ)

include H P hO hN in
/-- **Inverse image along a map cartesian over the line is bijective on classes of holonomic
modules.** -/
theorem bijective_comp_mapExactFunctor_of_isPullback_line :
    Function.Bijective fun y : Ext.{w₁} O₀ N m =>
      (Ext.mk₀ u).comp (y.mapExactFunctor (modulePullback p.hom)) (zero_add m) := by
  obtain ⟨f, hf⟩ := exists_iso_pullbackVariety_line H
  exact bijective_comp_mapExactFunctor_lineProjection P p hO hN u m f hf

end SatakePackage.LanglandsSatake

end
