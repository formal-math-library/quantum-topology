import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.BraidingUnitOver
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Braiding.Inverses
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Braiding.NaturalityClosure
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Braiding.Paths
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.UnitCubes

/-!
# The squares of braidings at the unit

The comparison of a braiding with the unit is built from the square of that braiding at the left
unitor of the unit and cells matched at all words, the syllepsis entering it through a cancellation
only. So the two are matched together, and by naturality the square of the braiding at any
sentence and the unit is matched where the comparisons at its ends are.

## Main results

* `isMatchedClass_braidingNat_unit_leftUnitor`, `isMatchedClass_braidingUnitIso_of_nat`: the square
  and the comparison determine each other.
* `isMatchedClass_braidingUnitIso_of_braidingUnitSplit`, `isMatchedClass_braidingNat_unit`.
* `isMatchedClass_braidingNat_tensor_leftUnitor`: the square at a product.
-/

namespace Canon.SymmetricMonoidalComputad.LayerReading

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData
open SymmetricMonoidalPresentation

universe w v u t

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
  {Q : SymmetricMonoidalPresentation.{t}} {I : Q.Model B} {G : List Q.Obj → List Q.Obj → Type t}
  {layerHom : ∀ {L L' : List Q.Obj}, G L L' → (nest I.obj L ⟶ nest I.obj L')}
  {P : ∀ {L L' : List Q.Obj} {p q : Layers G L L'},
    (p.eval I.obj layerHom ≅ q.eval I.obj layerHom) → Prop}
  {gen : ∀ {a b : Word Q.Obj}, Q.Hom a b → ∀ l : List Q.Obj, Layers G (a.flatten l) (b.flatten l)}
  {genSquare : ∀ {a b : Word Q.Obj} (h : Q.Hom a b) (l : List Q.Obj),
      BicatSquare (a.reading I.obj l) (b.reading I.obj l) (tensorHom (I.hom h) (𝟙 (nest I.obj l)))
        ((gen h l).eval I.obj layerHom)}
  [hR : (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsSlidingReading P]

include hR

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxHeartbeats 2000000 in
-- The comparison unfolds to a long pasting.
/-- The square of a braiding at the left unitor of the unit is matched when the comparison of that
braiding with the unit is. -/
theorem isMatchedClass_braidingNat_unit_leftUnitor (a : ModelWords I)
    (h : (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
      (braidingUnitIso a).hom) :
    (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
      (braidingNat (𝟙 a) (SymmetricMonoidalBicategoryData.leftUnitor (unit : ModelWords I)).hom).hom
    := by
  have hc : ∀ {x y z : ModelWords I} (f : x ⟶ y) (g : y ⟶ z),
      (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
        (compTensorRight f g unit).hom := fun f g => by
    simp only [Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
    infer_instance
  have := fun {x y z : ModelWords I} (f : x ⟶ y) (g : y ⟶ z) =>
    isMatchedClass_inv (compTensorRight f g unit) (hη := hc f g)
  simp only [braidingUnitIso, untensorUnit, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc, Bicategory.whiskerLeft_comp, comp_whiskerRight] at h
  repeat first
    | replace h := IsMatchedClass.of_comp_left (by infer_instance) h
    | replace h := IsMatchedClass.of_comp_right (by infer_instance) h
  replace h := IsMatchedClass.of_whiskerRight (hasMatchedInverse_rightUnitorInv a) h
  replace h := IsMatchedClass.of_whiskerLeft (hasMatchedInverse_rightUnitor a) h
  replace h := IsMatchedClass.of_whiskerLeft
    ((hasMatchedInverse_rightUnitor a).tensor (hasMatchedInverse_id unit)) h
  replace h := h.inverse (Iso.inv_hom_id _)
  have k :=
    isMatchedClass_whiskerRight (hη := h) _ (SymmetricMonoidalBicategoryData.braiding a unit)
  rw [cancelEquivalence_whiskerRight] at k
  simp only [bicategoricalIsoComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.symm_hom,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Category.assoc] at k
  repeat first
    | replace k := IsMatchedClass.of_comp_left (by infer_instance) k
    | replace k := IsMatchedClass.of_comp_right (by infer_instance) k
  exact IsMatchedClass.of_whiskerLeft (hasMatchedInverse_associator a unit unit) k

/-- A cancelled cell is matched when the cell is and the equivalence has a matched inverse. -/
theorem IsMatchedClass.cancelEquivalence_hom {a b c : ModelWords I} {f g : a ⟶ b} (e : b ≌ c)
    (he : (LayerReading.ofGenerators (obj := I.obj) gen genSquare).HasMatchedInverse P e.hom)
    {p : f ≫ e.hom ≅ g ≫ e.hom}
    (hp : (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P p.hom) :
    (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
      (cancelEquivalence e p).hom := by
  refine IsMatchedClass.of_whiskerRight he ?_
  rw [cancelEquivalence_whiskerRight]
  exact hp

set_option maxHeartbeats 1000000 in
-- The outer cancellation unfolds to a pasting.
/-- An untensored cell through a matched cell is matched. -/
theorem isMatchedClass_untensorUnit_middleUnit (a : ModelWords I)
    (q : (SymmetricMonoidalBicategoryData.associator a (unit : ModelWords I) unit).hom ≫
        tensorHom (𝟙 a) (SymmetricMonoidalBicategoryData.leftUnitor (unit : ModelWords I)).hom ≅
      tensorHom (SymmetricMonoidalBicategoryData.braiding a unit ≫
        (SymmetricMonoidalBicategoryData.leftUnitor a).hom) (𝟙 unit))
    [hq : (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P q.hom] :
    (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
      (untensorUnit ((compTensorRight (SymmetricMonoidalBicategoryData.rightUnitor a).hom _ _).symm
        ≪≫ whiskerLeftIso _ q.symm ≪≫ middleUnit a unit ≪≫ (tensorId a unit).symm)).hom := by
  simp only [untensorUnit, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv, Iso.symm_inv,
    Category.assoc, Bicategory.whiskerLeft_comp, comp_whiskerRight]
  infer_instance

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxHeartbeats 2000000 in
-- The comparison unfolds to a long pasting.
/-- The comparison of a braiding with the unit is matched when the square of that braiding at the
left unitor of the unit is. -/
theorem isMatchedClass_braidingUnitIso_of_nat (a : ModelWords I)
    (hb : (LayerReading.ofGenerators (obj := I.obj) gen genSquare).HasMatchedInverse P
      (SymmetricMonoidalBicategoryData.braiding a unit))
    [(LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
      (braidingNat (𝟙 a)
        (SymmetricMonoidalBicategoryData.leftUnitor (unit : ModelWords I)).hom).hom] :
    (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
      (braidingUnitIso a).hom := by
  refine isMatchedClass_untensorUnit_middleUnit a _
    (hq := IsMatchedClass.cancelEquivalence_hom _ hb ?_)
  simp only [bicategoricalIsoComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.symm_hom,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom,
    Iso.prod_hom, Category.assoc]
  infer_instance

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxHeartbeats 2000000 in
-- The naturality of the hexagonator unfolds to long pastings.
/-- The square of the braiding of a product at the left unitor of the unit is matched when those of
the factors are. -/
theorem isMatchedClass_braidingNat_tensor_leftUnitor (a b : ModelWords I)
    [(LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
      (braidingNat (𝟙 a)
        (SymmetricMonoidalBicategoryData.leftUnitor (unit : ModelWords I)).hom).hom]
    [(LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
      (braidingNat (𝟙 b)
        (SymmetricMonoidalBicategoryData.leftUnitor (unit : ModelWords I)).hom).hom] :
    (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
      (braidingNat (𝟙 (tensorObj a b))
        (SymmetricMonoidalBicategoryData.leftUnitor (unit : ModelWords I)).hom).hom := by
  let l := (SymmetricMonoidalBicategoryData.leftUnitor (unit : ModelWords I)).hom
  have e := SymmetricMonoidalBicategory.isTransformation.braidingNat_natural
    (tensorId a b).hom (𝟙 l)
  have h := SymmetricMonoidalBicategory.isModification.hexagonatorReverse_natural (𝟙 a) (𝟙 b) l
  simp only [BicatSquare.IsCompatible, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Category.assoc, Bicategory.whiskerLeft_comp, comp_whiskerRight] at h
  replace h := (congrArg (fun η => (LayerReading.ofGenerators (obj := I.obj) gen
      genSquare).IsMatchedClass P η) h).mp inferInstance
  repeat first
    | replace h := IsMatchedClass.of_comp_left (by infer_instance) h
    | replace h := IsMatchedClass.of_comp_right (by infer_instance) h
  replace h := IsMatchedClass.of_whiskerRight
    (hasMatchedInverse_associatorInv (unit : ModelWords I) a b)
    (IsMatchedClass.of_whiskerLeft (hasMatchedInverse_associatorInv a b _) h)
  exact IsMatchedClass.of_comp_left (by infer_instance)
    ((congrArg (fun η => (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
      η) e).mpr inferInstance)

set_option synthInstance.maxSize 1024 in
/-- The comparison of the braiding with the unit is matched when the splitting it defines is. -/
theorem isMatchedClass_braidingUnitIso_of_braidingUnitSplit (a : ModelWords I)
    [hs : (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
      (braidingUnitSplit a).hom] :
    (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
      (braidingUnitIso a).hom := by
  have k := hs
  dsimp [braidingUnitSplit, bicategoricalIsoComp, BicategoricalCoherence.iso] at k
  have k₁ := IsMatchedClass.of_comp_left inferInstance k
  have k₂ := IsMatchedClass.of_comp_left inferInstance k₁
  have k₃ := IsMatchedClass.of_comp_left inferInstance k₂
  have k₄ := IsMatchedClass.of_comp_left inferInstance k₃
  exact IsMatchedClass.of_whiskerRight (hasMatchedInverse_leftUnitorInv a)
    (IsMatchedClass.of_whiskerLeft (hasMatchedInverse_rightUnitorInv a)
      (IsMatchedClass.of_comp_right inferInstance k₄))

/-- The squares at the unit are matched where the braiding with the unit is. -/
theorem isMatchedClass_braidingNat_unit {a a' : ModelWords I} (f : a ⟶ a')
    [(LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
      (braidingUnitIso a).hom]
    [(LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
      (braidingUnitIso a').hom] :
    (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
      (braidingNat f (𝟙 (unit : ModelWords I))).hom := by
  have e := braidingUnitIso_natural (f := f)
  simp only [BicatSquare.IsCompatible] at e
  have k : (LayerReading.ofGenerators (obj := I.obj) gen genSquare).IsMatchedClass P
      ((BicatSquare.paste (rightUnitorNat f)
      (BicatSquare.paste (braidingNat f (𝟙 (unit : ModelWords I))) (leftUnitorNat f))).hom ≫
      (braidingUnitIso a).hom ▷ f) := e ▸ inferInstance
  have k₁ := IsMatchedClass.of_comp_right inferInstance k
  have k₂ := IsMatchedClass.of_comp_left inferInstance k₁
  have k₃ := IsMatchedClass.of_comp_left inferInstance k₂
  have k₄ := IsMatchedClass.of_comp_left inferInstance k₃
  have k₅ := IsMatchedClass.of_whiskerLeft (hasMatchedInverse_rightUnitor a)
    (IsMatchedClass.of_comp_right inferInstance k₄)
  have k₆ := IsMatchedClass.of_comp_left inferInstance k₅
  exact IsMatchedClass.of_whiskerRight (hasMatchedInverse_leftUnitor a')
    (IsMatchedClass.of_comp_right inferInstance k₆)

end Canon.SymmetricMonoidalComputad.LayerReading
