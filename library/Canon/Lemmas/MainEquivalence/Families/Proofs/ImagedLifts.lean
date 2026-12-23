import Canon.Lemmas.MainEquivalence.Families.ImagedFibres
import Canon.Lemmas.MainEquivalence.Families.ImagedMaps
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.ComparedLifts
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.FibrewiseEquivalences
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.EquivalentParts

/-!
# Objects with chosen images and lifts of an image

A functor between categories cofibred in groupoids over operations and algebras commutes on the nose
with images of objects with chosen images.  Up to equivalence, the strict square of prestacks in
groupoids that it gives along a map of operations is the map to the objects of the second category
with a lift of their image to the first.

## Main definitions

* `MainEquivalence.imagedArrows`: the maps to the chosen images.
* `MainEquivalence.imagedLiftsSquare`: the comparison of the square.

## Main results

* `MainEquivalence.isEmbeddedPart_imagedMap`: the square is an embedded part of the fibre product.
-/

universe u

open CategoryTheory DerivedGeometry LanglandsSpectral LanglandsTheory.Hecke SatakeTheory
  SatakeTheory.HeckeKernel SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence

noncomputable section

namespace MainEquivalence

open PointArrows

section Square

variable {k : Type u} [CommRing k] {B : Type (u + 1)} [Category.{0} B] {C C' : Type (u + 1)}
  [Category.{u} C] [Category.{u} C'] {p : C ⥤ B × CommAlgCat.{u} k}
  {p' : C' ⥤ B × CommAlgCat.{u} k} {F : C ⥤ C'} (hF : F ⋙ p' = p)
  {hlift : ∀ (a : C) {d : B × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ}
  {hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g}
  {hlift' : ∀ (a : C') {d : B × CommAlgCat.{u} k} (f : p'.obj a ⟶ d),
    ∃ (b : C') (φ : a ⟶ b), p'.IsHomLift f φ}
  {hfac' : ∀ {a b c : C'} (φ : a ⟶ b) (g : a ⟶ c) (w : p'.obj b ⟶ p'.obj c),
    p'.map φ ≫ w = p'.map g → ∃! χ : b ⟶ c, p'.map χ = w ∧ φ ≫ χ = g} {ρ σ : B} (o : ρ ⟶ σ)

/-- **The maps to the chosen images** over the target of a map. -/
def imagedArrows : ImageArrows o (forgetImages p hlift hfac ρ)
    ((imagedAlong o).comp (forgetImages p hlift hfac σ)) where
  hom E := E.toImage (Under.mk o)
  naturality {E E'} f := ((ImagedObject.images p ρ).hom_functor_map
    (isStronglyCocartesian_of_factors p hfac) (ImagedObject.forget_comp p)
    ((𝟙 _, f) : (Under.mk o, E) ⟶ (Under.mk o, E'))).symm
  isHomLift E := E.isHomLift (Under.mk o)

variable (ρ) in
/-- The objects without their images go to the objects without their images. -/
def imagedMapForget : (imagedMap (hlift := hlift) (hfac := hfac) hF ρ).comp
      (forgetImages p' hlift' hfac' ρ) ⟶
    (forgetImages p hlift hfac ρ).comp (fibreFunctor F (𝟭 _) hF hlift hfac hlift' hfac' ρ) :=
  𝟙 ((imagedMap (hlift := hlift) (hfac := hfac) hF ρ).comp (forgetImages p' hlift' hfac' ρ))

/-- The objects with a lift of their image, without the chosen images. -/
@[reducible] def forgetLiftImages :=
  mapFiberProduct (invTransformation (imagedArrows (hlift := hlift') (hfac := hfac') o).toTransport)
    (imagedMapForget (hlift := hlift) (hfac := hfac) (hlift' := hlift') (hfac' := hfac') hF σ)

/-- Equal objects with images are equal without them. -/
theorem forgetImages_eqToHom_app {Z : ClassicalPrestack k}
    {G G' : Z.toBasedCategory ⥤ᵇ (imagedPrestack p hlift hfac ρ).toBasedCategory} (w : G = G')
    (z : Z.obj) : ((forgetImages p hlift hfac ρ).map ((eqToHom w).toNatTrans.app z)).1 =
      eqToHom (congrArg (fun T => (T.obj z).source.1) w) := by
  subst w
  rfl

/-- **The strict square of objects with chosen images** is compared with the objects with a lift of
their image. -/
def imagedLiftsSquare :
    (pairLift (imagedMap hF ρ) (imagedAlong o)
        (eqToHom (imagedAlong_imagedMap hF ρ o).symm)).comp (forgetLiftImages hF o) ⟶
      (forgetImages p hlift hfac ρ).comp (toImageLifts hlift hfac hlift' hfac' F hF o) :=
  toImageLiftsSquare (imagedArrows o) (imagedArrows o) (imagedMapForget hF ρ) _ fun E =>
    (Category.id_comp _).trans ((congrArg (_ ≫ ·) ((Category.comp_id _).trans
      (forgetImages_eqToHom_app (imagedAlong_imagedMap hF ρ o).symm E))).trans
        (Category.comp_id _)).symm

variable (p hlift hfac ρ) in
/-- Images can be chosen for all objects, and maps do not see them. -/
theorem isPointEquivalence_forgetImages : IsPointEquivalence (forgetImages p hlift hfac ρ) :=
  .of_isEquivalence_fibre (isEquivalence_forgetImages p hlift hfac ρ)

/-- The same for the objects with a lift of their image. -/
theorem isPointEquivalence_forgetLiftImages : IsPointEquivalence (forgetLiftImages
    (hlift := hlift) (hfac := hfac) (hlift' := hlift') (hfac' := hfac') hF o) :=
  isPointEquivalence_mapFiberProduct (isPointEquivalence_forgetImages p' hlift' hfac' ρ)
    (isPointEquivalence_forgetImages p hlift hfac σ)
    (isPointEquivalence_forgetImages p' hlift' hfac' σ)

end Square

variable {k : Type u} [Field k] [CharZero k] {B : Type (u + 1)} [Category.{0} B]
  {C C' : Type (u + 1)} [Category.{u} C] [Category.{u} C'] {p : C ⥤ B × CommAlgCat.{u} k}
  {p' : C' ⥤ B × CommAlgCat.{u} k} {F : C ⥤ C'} {hF : F ⋙ p' = p}
  {hlift : ∀ (a : C) {d : B × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ}
  {hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g}
  {hlift' : ∀ (a : C') {d : B × CommAlgCat.{u} k} (f : p'.obj a ⟶ d),
    ∃ (b : C') (φ : a ⟶ b), p'.IsHomLift f φ}
  {hfac' : ∀ {a b c : C'} (φ : a ⟶ b) (g : a ⟶ c) (w : p'.obj b ⟶ p'.obj c),
    p'.map φ ≫ w = p'.map g → ∃! χ : b ⟶ c, p'.map χ = w ∧ φ ≫ χ = g} {ρ σ : B} {o : ρ ⟶ σ}

/-- **Objects with chosen images are an embedded part** of those of a second category with a lift of
an image, if this holds without the choices. -/
theorem isEmbeddedPart_imagedMap
    (h : IsEmbeddedPart (toImageLifts hlift hfac hlift' hfac' F hF o)) :
    IsEmbeddedPart (pairLift (imagedMap (hlift := hlift) (hfac := hfac) (hlift' := hlift')
      (hfac' := hfac') hF ρ) (imagedAlong o) (eqToHom (imagedAlong_imagedMap hF ρ o).symm)) :=
  h.of_equivalence (isPointEquivalence_forgetLiftImages hF o)
    (isPointEquivalence_forgetImages p hlift hfac ρ) (imagedLiftsSquare hF o)

end MainEquivalence

end
