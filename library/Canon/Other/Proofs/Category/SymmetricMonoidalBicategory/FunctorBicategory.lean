import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.TransformationComposition

/-!
# The bicategory of symmetric monoidal homomorphisms

With the composition of symmetric monoidal transformations and the symmetric monoidal
modifications, the symmetric monoidal homomorphisms between two symmetric monoidal bicategories
form a bicategory, `SymBicat(B, C)` in the notation of Schommer-Pries.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData
open scoped Pseudofunctor.StrongTrans

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] [SymmetricMonoidalBicategoryData B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]

section

variable [SymmetricMonoidalBicategory C]

namespace SymmetricMonoidalTransformation

variable {H K L N : SymmetricMonoidalHomomorphism B C}

/-- The identity symmetric monoidal transformation. -/
def id (H : SymmetricMonoidalHomomorphism B C) : SymmetricMonoidalTransformation H H where
  toSymmetricMonoidalTransformationData :=
    SymmetricMonoidalTransformationData.id H.toSymmetricMonoidalHomomorphismData
  mbta1 := SymmetricMonoidalTransformationData.id_mbta1 _
    SymmetricMonoidalBicategory.isTransformation
  mbta2 := SymmetricMonoidalTransformationData.id_mbta2 _
    SymmetricMonoidalBicategory.isTransformation
  mbta3 := SymmetricMonoidalTransformationData.id_mbta3 _
    SymmetricMonoidalBicategory.isTransformation
  bta1 := SymmetricMonoidalTransformationData.id_bta1 _
    SymmetricMonoidalBicategory.isTransformation

/-- The composite of symmetric monoidal transformations, the composition of 1-morphisms in the
bicategory of symmetric monoidal homomorphisms. -/
def comp (θ : SymmetricMonoidalTransformation H K) (θ' : SymmetricMonoidalTransformation K L) :
    SymmetricMonoidalTransformation H L where
  toSymmetricMonoidalTransformationData :=
    θ.toSymmetricMonoidalTransformationData.comp θ'.toSymmetricMonoidalTransformationData
  mbta1 a b c := SymmetricMonoidalTransformationData.comp_mbta1
    SymmetricMonoidalBicategory.isTransformation (θ.mbta1 a b c) (θ'.mbta1 a b c)
  mbta2 a := SymmetricMonoidalTransformationData.comp_mbta2
    SymmetricMonoidalBicategory.isTransformation (θ.mbta2 a) (θ'.mbta2 a)
  mbta3 a := SymmetricMonoidalTransformationData.comp_mbta3
    SymmetricMonoidalBicategory.isTransformation (θ.mbta3 a) (θ'.mbta3 a)
  bta1 a b := SymmetricMonoidalTransformationData.comp_bta1
    SymmetricMonoidalBicategory.isTransformation (θ.bta1 a b) (θ'.bta1 a b)

end SymmetricMonoidalTransformation

namespace SymmetricMonoidalModification

variable {H K L : SymmetricMonoidalHomomorphism B C}

/-- The identity symmetric monoidal modification. -/
def id (θ : SymmetricMonoidalTransformation H K) : SymmetricMonoidalModification θ θ where
  app a := 𝟙 (θ.app a)
  tensorCell_compatible a b := by
    rw [show tensorHom₂ (𝟙 (θ.app a)) (𝟙 (θ.app b)) = 𝟙 _ from tensor.map₂_id _]
    simp
  unitCell_compatible := by simp

/-- The vertical composite of symmetric monoidal modifications. -/
def vcomp {θ θ' θ'' : SymmetricMonoidalTransformation H K}
    (m : SymmetricMonoidalModification θ θ') (n : SymmetricMonoidalModification θ' θ'') :
    SymmetricMonoidalModification θ θ'' where
  app a := m.app a ≫ n.app a
  naturality f := by
    rw [whiskerLeft_comp, Category.assoc, n.naturality, ← Category.assoc, m.naturality,
      Category.assoc, ← comp_whiskerRight]
  tensorCell_compatible a b := by
    rw [whiskerLeft_comp, ← Category.assoc, m.tensorCell_compatible, Category.assoc,
      n.tensorCell_compatible, ← comp_whiskerRight_assoc]
    exact congrArg (fun x => x ▷ _ ≫ _) (tensor.map₂_comp _ _).symm
  unitCell_compatible := by
    rw [m.unitCell_compatible, n.unitCell_compatible, whiskerLeft_comp, Category.assoc]

end SymmetricMonoidalModification

/-- Symmetric monoidal transformations between two homomorphisms form a category, with the
symmetric monoidal modifications as morphisms. -/
instance SymmetricMonoidalTransformation.category (H K : SymmetricMonoidalHomomorphism B C) :
    Category (SymmetricMonoidalTransformation H K) where
  Hom := SymmetricMonoidalModification
  id := SymmetricMonoidalModification.id
  comp := SymmetricMonoidalModification.vcomp
  id_comp m := SymmetricMonoidalModification.ext (funext fun a => Category.id_comp (m.app a))
  comp_id m := SymmetricMonoidalModification.ext (funext fun a => Category.comp_id (m.app a))
  assoc l m n := SymmetricMonoidalModification.ext
    (funext fun a => Category.assoc (l.app a) (m.app a) (n.app a))

/-- An invertible symmetric monoidal modification from invertible components compatible in the
forward direction. -/
def SymmetricMonoidalModification.isoMk {H K : SymmetricMonoidalHomomorphism B C}
    {θ θ' : SymmetricMonoidalTransformation H K} (app : ∀ a, θ.app a ≅ θ'.app a)
    (naturality : ∀ {a b : B} (f : a ⟶ b),
      H.map f ◁ (app b).hom ≫ (θ'.naturality f).hom =
        (θ.naturality f).hom ≫ (app a).hom ▷ K.map f)
    (tensorCell : ∀ a b : B,
      (θ.tensorCell a b).hom ≫ (H.tensorComparison a b).hom ◁ (app (tensorObj a b)).hom =
        (tensorHom₂ (app a).hom (app b).hom) ▷ (K.tensorComparison a b).hom ≫
          (θ'.tensorCell a b).hom)
    (unitCell : θ.unitCell.hom = H.unitComparison.hom ◁ (app unit).hom ≫ θ'.unitCell.hom) :
    θ ≅ θ' where
  hom :=
    { app := fun a => (app a).hom
      naturality := naturality
      tensorCell_compatible := tensorCell
      unitCell_compatible := unitCell }
  inv :=
    { app := fun a => (app a).inv
      naturality := fun {a b} f => by
        rw [← cancel_epi (H.map f ◁ (app b).hom), whiskerLeft_hom_inv_assoc,
          reassoc_of% (naturality f)]
        simp
      tensorCell_compatible := fun a b => by
        refine (Iso.eq_inv_comp (whiskerRightIso (tensorIso (app a) (app b))
          (K.tensorComparison a b).hom)).2 ?_
        change tensorHom₂ (app a).hom (app b).hom ▷ _ ≫ _ = _
        rw [← reassoc_of% (tensorCell a b)]
        simp
      unitCell_compatible := by
        rw [unitCell, whiskerLeft_inv_hom_assoc] }
  hom_inv_id := SymmetricMonoidalModification.ext (funext fun a => (app a).hom_inv_id)
  inv_hom_id := SymmetricMonoidalModification.ext (funext fun a => (app a).inv_hom_id)

/-- The 1-morphisms between symmetric monoidal homomorphisms are the symmetric monoidal
transformations. -/
instance SymmetricMonoidalHomomorphism.categoryStruct :
    CategoryStruct (SymmetricMonoidalHomomorphism B C) where
  Hom := SymmetricMonoidalTransformation
  id := SymmetricMonoidalTransformation.id
  comp := SymmetricMonoidalTransformation.comp

namespace SymmetricMonoidalModification

variable {H K L N : SymmetricMonoidalHomomorphism B C}

/-- A modification composed on the left with a transformation. -/
def whiskerLeft (θ : SymmetricMonoidalTransformation H K)
    {η η' : SymmetricMonoidalTransformation K L} (m : SymmetricMonoidalModification η η') :
    SymmetricMonoidalModification (θ.comp η) (θ.comp η') where
  app a := θ.app a ◁ m.app a
  naturality {a b} f := by
    dsimp [SymmetricMonoidalTransformation.comp, SymmetricMonoidalTransformationData.comp,
      whiskerLeftIso, whiskerRightIso]
    calc
      _ = 𝟙 _ ⊗≫ ((H.map f ≫ θ.app b) ◁ m.app b ≫ (θ.naturality f).hom ▷ η'.app b) ⊗≫
            θ.app a ◁ (η'.naturality f).hom ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ (θ.naturality f).hom ▷ η.app b ⊗≫
            θ.app a ◁ (K.map f ◁ m.app b ≫ (η'.naturality f).hom) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
      _ = _ := by rw [m.naturality]; bicategory
  tensorCell_compatible a b := by
    dsimp [SymmetricMonoidalTransformation.comp, SymmetricMonoidalTransformationData.comp,
      whiskerLeftIso, whiskerRightIso]
    rw [show tensorHom₂ (θ.app a ◁ m.app a) (θ.app b ◁ m.app b) =
      (tensor.mapComp ((θ.app a) ×ₘ (θ.app b)) ((η.app a) ×ₘ (η.app b))).hom ≫
        tensorHom (θ.app a) (θ.app b) ◁ tensorHom₂ (m.app a) (m.app b) ≫
          (tensor.mapComp ((θ.app a) ×ₘ (θ.app b)) ((η'.app a) ×ₘ (η'.app b))).inv from
      tensor.map₂_whisker_left (θ.app a ×ₘ θ.app b) (g := η.app a ×ₘ η.app b)
        (h := η'.app a ×ₘ η'.app b) (m.app a, m.app b)]
    calc
      _ = 𝟙 _ ⊗≫ (tensor.mapComp ((θ.app a) ×ₘ (θ.app b)) ((η.app a) ×ₘ (η.app b))).hom ▷
              (L.tensorComparison a b).hom ⊗≫
            tensorHom (θ.app a) (θ.app b) ◁ (η.tensorCell a b).hom ⊗≫
            ((θ.tensorCell a b).hom ▷ η.app (tensorObj a b) ≫
              ((H.tensorComparison a b).hom ≫ θ.app (tensorObj a b)) ◁ m.app (tensorObj a b)) ⊗≫
            𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ (tensor.mapComp ((θ.app a) ×ₘ (θ.app b)) ((η.app a) ×ₘ (η.app b))).hom ▷
              (L.tensorComparison a b).hom ⊗≫
            tensorHom (θ.app a) (θ.app b) ◁ ((η.tensorCell a b).hom ≫
              (K.tensorComparison a b).hom ◁ m.app (tensorObj a b)) ⊗≫
            (θ.tensorCell a b).hom ▷ η'.app (tensorObj a b) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ (tensor.mapComp ((θ.app a) ×ₘ (θ.app b)) ((η.app a) ×ₘ (η.app b))).hom ▷
              (L.tensorComparison a b).hom ⊗≫
            (tensorHom (θ.app a) (θ.app b) ◁ tensorHom₂ (m.app a) (m.app b) ≫
              ((tensor.mapComp ((θ.app a) ×ₘ (θ.app b)) ((η'.app a) ×ₘ (η'.app b))).inv ≫
              (tensor.mapComp ((θ.app a) ×ₘ (θ.app b)) ((η'.app a) ×ₘ (η'.app b))).hom)) ▷
              (L.tensorComparison a b).hom ⊗≫
            tensorHom (θ.app a) (θ.app b) ◁ (η'.tensorCell a b).hom ⊗≫
            (θ.tensorCell a b).hom ▷ η'.app (tensorObj a b) ⊗≫ 𝟙 _ := by
        rw [m.tensorCell_compatible, Iso.inv_hom_id]; bicategory
      _ = _ := by bicategory
  unitCell_compatible := by
    dsimp [SymmetricMonoidalTransformation.comp, SymmetricMonoidalTransformationData.comp,
      whiskerLeftIso, whiskerRightIso]
    rw [m.unitCell_compatible]
    calc
      _ = 𝟙 _ ⊗≫ (θ.unitCell.hom ▷ η.app unit ≫ K.unitComparison.hom ◁ m.app unit) ⊗≫
            η'.unitCell.hom := by bicategory
      _ = _ := by rw [← whisker_exchange]; bicategory

/-- A modification composed on the right with a transformation. -/
def whiskerRight {θ θ' : SymmetricMonoidalTransformation H K}
    (m : SymmetricMonoidalModification θ θ') (η : SymmetricMonoidalTransformation K L) :
    SymmetricMonoidalModification (θ.comp η) (θ'.comp η) where
  app a := m.app a ▷ η.app a
  naturality {a b} f := by
    dsimp [SymmetricMonoidalTransformation.comp, SymmetricMonoidalTransformationData.comp,
      whiskerLeftIso, whiskerRightIso]
    calc
      _ = 𝟙 _ ⊗≫ (H.map f ◁ m.app b ≫ (θ'.naturality f).hom) ▷ η.app b ⊗≫
            θ'.app a ◁ (η.naturality f).hom ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ (θ.naturality f).hom ▷ η.app b ⊗≫
            (m.app a ▷ (K.map f ≫ η.app b) ≫ θ'.app a ◁ (η.naturality f).hom) ⊗≫ 𝟙 _ := by
        rw [m.naturality]; bicategory
      _ = _ := by rw [← whisker_exchange]; bicategory
  tensorCell_compatible a b := by
    dsimp [SymmetricMonoidalTransformation.comp, SymmetricMonoidalTransformationData.comp,
      whiskerLeftIso, whiskerRightIso]
    rw [show tensorHom₂ (m.app a ▷ η.app a) (m.app b ▷ η.app b) =
      (tensor.mapComp ((θ.app a) ×ₘ (θ.app b)) ((η.app a) ×ₘ (η.app b))).hom ≫
        tensorHom₂ (m.app a) (m.app b) ▷ tensorHom (η.app a) (η.app b) ≫
          (tensor.mapComp ((θ'.app a) ×ₘ (θ'.app b)) ((η.app a) ×ₘ (η.app b))).inv from
      tensor.map₂_whisker_right (f := θ.app a ×ₘ θ.app b) (g := θ'.app a ×ₘ θ'.app b)
        (m.app a, m.app b) (η.app a ×ₘ η.app b)]
    calc
      _ = 𝟙 _ ⊗≫ (tensor.mapComp ((θ.app a) ×ₘ (θ.app b)) ((η.app a) ×ₘ (η.app b))).hom ▷
              (L.tensorComparison a b).hom ⊗≫
            tensorHom (θ.app a) (θ.app b) ◁ (η.tensorCell a b).hom ⊗≫
            ((θ.tensorCell a b).hom ≫ (H.tensorComparison a b).hom ◁ m.app (tensorObj a b)) ▷
              η.app (tensorObj a b) ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ (tensor.mapComp ((θ.app a) ×ₘ (θ.app b)) ((η.app a) ×ₘ (η.app b))).hom ▷
              (L.tensorComparison a b).hom ⊗≫
            (tensorHom (θ.app a) (θ.app b) ◁ (η.tensorCell a b).hom ≫
              tensorHom₂ (m.app a) (m.app b) ▷
                ((K.tensorComparison a b).hom ≫ η.app (tensorObj a b))) ⊗≫
            (θ'.tensorCell a b).hom ▷ η.app (tensorObj a b) ⊗≫ 𝟙 _ := by
        rw [m.tensorCell_compatible]; bicategory
      _ = 𝟙 _ ⊗≫ (tensor.mapComp ((θ.app a) ×ₘ (θ.app b)) ((η.app a) ×ₘ (η.app b))).hom ▷
              (L.tensorComparison a b).hom ⊗≫
            (tensorHom₂ (m.app a) (m.app b) ▷ tensorHom (η.app a) (η.app b) ≫
              ((tensor.mapComp ((θ'.app a) ×ₘ (θ'.app b)) ((η.app a) ×ₘ (η.app b))).inv ≫
              (tensor.mapComp ((θ'.app a) ×ₘ (θ'.app b)) ((η.app a) ×ₘ (η.app b))).hom)) ▷
              (L.tensorComparison a b).hom ⊗≫
            tensorHom (θ'.app a) (θ'.app b) ◁ (η.tensorCell a b).hom ⊗≫
            (θ'.tensorCell a b).hom ▷ η.app (tensorObj a b) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange, Iso.inv_hom_id]; bicategory
      _ = _ := by bicategory
  unitCell_compatible := by
    dsimp [SymmetricMonoidalTransformation.comp, SymmetricMonoidalTransformationData.comp,
      whiskerLeftIso, whiskerRightIso]
    rw [m.unitCell_compatible]
    bicategory

/-- The associator of transformations. -/
def associator (θ : SymmetricMonoidalTransformation H K)
    (η : SymmetricMonoidalTransformation K L) (ι : SymmetricMonoidalTransformation L N) :
    (θ.comp η).comp ι ≅ θ.comp (η.comp ι) :=
  isoMk (fun a => α_ (θ.app a) (η.app a) (ι.app a))
    (fun f => by
      dsimp [SymmetricMonoidalTransformation.comp, SymmetricMonoidalTransformationData.comp,
        whiskerLeftIso, whiskerRightIso]
      bicategory)
    (fun a b => by
      dsimp [SymmetricMonoidalTransformation.comp, SymmetricMonoidalTransformationData.comp,
        whiskerLeftIso, whiskerRightIso]
      rw [show tensorHom₂ (α_ (θ.app a) (η.app a) (ι.app a)).hom
          (α_ (θ.app b) (η.app b) (ι.app b)).hom =
        (tensor.mapComp ((θ.app a ≫ η.app a) ×ₘ (θ.app b ≫ η.app b)) ((ι.app a) ×ₘ (ι.app b))).hom ≫
          (tensor.mapComp ((θ.app a) ×ₘ (θ.app b)) ((η.app a) ×ₘ (η.app b))).hom ▷
            tensorHom (ι.app a) (ι.app b) ≫
          (α_ _ _ _).hom ≫
          tensorHom (θ.app a) (θ.app b) ◁
            (tensor.mapComp ((η.app a) ×ₘ (η.app b)) ((ι.app a) ×ₘ (ι.app b))).inv ≫
          (tensor.mapComp ((θ.app a) ×ₘ (θ.app b)) ((η.app a ≫ ι.app a) ×ₘ (η.app b ≫ ι.app
              b))).inv from
        tensor.map₂_associator (θ.app a ×ₘ θ.app b) (η.app a ×ₘ η.app b) (ι.app a ×ₘ ι.app b)]
      calc
        _ = 𝟙 _ ⊗≫ (tensor.mapComp ((θ.app a ≫ η.app a) ×ₘ (θ.app b ≫ η.app b)) ((ι.app a) ×ₘ
            (ι.app b))).hom ▷ (N.tensorComparison a b).hom ⊗≫
              (tensorHom (θ.app a ≫ η.app a) (θ.app b ≫ η.app b) ◁ (ι.tensorCell a b).hom ≫
                (tensor.mapComp ((θ.app a) ×ₘ (θ.app b)) ((η.app a) ×ₘ (η.app b))).hom ▷
                  ((L.tensorComparison a b).hom ≫ ι.app (tensorObj a b))) ⊗≫
              tensorHom (θ.app a) (θ.app b) ◁ (η.tensorCell a b).hom ▷ ι.app (tensorObj a b) ⊗≫
              (θ.tensorCell a b).hom ▷ (η.app (tensorObj a b) ≫ ι.app (tensorObj a b)) ⊗≫
              𝟙 _ := by bicategory
        _ = 𝟙 _ ⊗≫ (tensor.mapComp ((θ.app a ≫ η.app a) ×ₘ (θ.app b ≫ η.app b)) ((ι.app a) ×ₘ
            (ι.app b))).hom ▷ (N.tensorComparison a b).hom ⊗≫
              ((tensor.mapComp ((θ.app a) ×ₘ (θ.app b)) ((η.app a) ×ₘ (η.app b))).hom ▷
                tensorHom (ι.app a) (ι.app b) ≫ (α_ _ _ _).hom ≫
                tensorHom (θ.app a) (θ.app b) ◁
                  ((tensor.mapComp ((η.app a) ×ₘ (η.app b)) ((ι.app a) ×ₘ (ι.app b))).inv ≫
                  (tensor.mapComp ((η.app a) ×ₘ (η.app b)) ((ι.app a) ×ₘ (ι.app b))).hom)) ▷
                (N.tensorComparison a b).hom ⊗≫
              tensorHom (θ.app a) (θ.app b) ◁ tensorHom (η.app a) (η.app b) ◁
                (ι.tensorCell a b).hom ⊗≫
              tensorHom (θ.app a) (θ.app b) ◁ (η.tensorCell a b).hom ▷ ι.app (tensorObj a b) ⊗≫
              (θ.tensorCell a b).hom ▷ (η.app (tensorObj a b) ≫ ι.app (tensorObj a b)) ⊗≫
              𝟙 _ := by
          rw [whisker_exchange, Iso.inv_hom_id]; bicategory
        _ = 𝟙 _ ⊗≫ (tensor.mapComp ((θ.app a ≫ η.app a) ×ₘ (θ.app b ≫ η.app b)) ((ι.app a) ×ₘ
            (ι.app b))).hom ▷ (N.tensorComparison a b).hom ⊗≫
              ((tensor.mapComp ((θ.app a) ×ₘ (θ.app b)) ((η.app a) ×ₘ (η.app b))).hom ▷
                tensorHom (ι.app a) (ι.app b) ≫ (α_ _ _ _).hom ≫
                tensorHom (θ.app a) (θ.app b) ◁
                  (tensor.mapComp ((η.app a) ×ₘ (η.app b)) ((ι.app a) ×ₘ (ι.app b))).inv ≫
                ((tensor.mapComp ((θ.app a) ×ₘ (θ.app b)) ((η.app a ≫ ι.app a) ×ₘ (η.app b ≫ ι.app
                    b))).inv ≫
                (tensor.mapComp ((θ.app a) ×ₘ (θ.app b)) ((η.app a ≫ ι.app a) ×ₘ (η.app b ≫ ι.app
                    b))).hom)) ▷ (N.tensorComparison a b).hom ⊗≫
              tensorHom (θ.app a) (θ.app b) ◁
                (tensor.mapComp ((η.app a) ×ₘ (η.app b)) ((ι.app a) ×ₘ (ι.app b))).hom ▷
                  (N.tensorComparison a b).hom ⊗≫
              tensorHom (θ.app a) (θ.app b) ◁ tensorHom (η.app a) (η.app b) ◁
                (ι.tensorCell a b).hom ⊗≫
              tensorHom (θ.app a) (θ.app b) ◁ (η.tensorCell a b).hom ▷ ι.app (tensorObj a b) ⊗≫
              (θ.tensorCell a b).hom ▷ (η.app (tensorObj a b) ≫ ι.app (tensorObj a b)) ⊗≫
              𝟙 _ := by
          rw [(tensor.mapComp (θ.app a ×ₘ θ.app b)
            ((η.app a ≫ ι.app a) ×ₘ (η.app b ≫ ι.app b))).inv_hom_id]
          bicategory
        _ = _ := by bicategory)
    (by
      dsimp [SymmetricMonoidalTransformation.comp, SymmetricMonoidalTransformationData.comp,
        whiskerLeftIso, whiskerRightIso]
      bicategory)

/-- The left unitor of transformations. -/
def leftUnitor (θ : SymmetricMonoidalTransformation H K) :
    (SymmetricMonoidalTransformation.id H).comp θ ≅ θ :=
  isoMk (fun a => λ_ (θ.app a))
    (fun f => by
      dsimp [SymmetricMonoidalTransformation.comp, SymmetricMonoidalTransformationData.comp,
        SymmetricMonoidalTransformation.id, SymmetricMonoidalTransformationData.id,
        whiskerLeftIso, whiskerRightIso]
      bicategory)
    (fun a b => by
      dsimp [SymmetricMonoidalTransformation.comp, SymmetricMonoidalTransformationData.comp,
        SymmetricMonoidalTransformation.id, SymmetricMonoidalTransformationData.id,
        whiskerLeftIso, whiskerRightIso]
      rw [show tensorHom₂ (λ_ (θ.app a)).hom (λ_ (θ.app b)).hom =
        (tensor.mapComp ((𝟙 (H.obj a)) ×ₘ (𝟙 (H.obj b))) ((θ.app a) ×ₘ (θ.app b))).hom ≫
          (tensorId (H.obj a) (H.obj b)).hom ▷ tensorHom (θ.app a) (θ.app b) ≫ (λ_ _).hom from
        tensor.map₂_left_unitor (θ.app a ×ₘ θ.app b)]
      calc
        _ = 𝟙 _ ⊗≫ (tensor.mapComp ((𝟙 (H.obj a)) ×ₘ (𝟙 (H.obj b))) ((θ.app a) ×ₘ (θ.app b))).hom ▷
                (K.tensorComparison a b).hom ⊗≫
              (tensorHom (𝟙 (H.obj a)) (𝟙 (H.obj b)) ◁ (θ.tensorCell a b).hom ≫
                (tensorId (H.obj a) (H.obj b)).hom ▷
                  ((H.tensorComparison a b).hom ≫ θ.app (tensorObj a b))) ⊗≫ 𝟙 _ := by
          bicategory
        _ = _ := by rw [whisker_exchange]; bicategory)
    (by
      dsimp [SymmetricMonoidalTransformation.comp, SymmetricMonoidalTransformationData.comp,
        SymmetricMonoidalTransformation.id, SymmetricMonoidalTransformationData.id,
        whiskerLeftIso, whiskerRightIso]
      bicategory)

/-- The right unitor of transformations. -/
def rightUnitor (θ : SymmetricMonoidalTransformation H K) :
    θ.comp (SymmetricMonoidalTransformation.id K) ≅ θ :=
  isoMk (fun a => ρ_ (θ.app a))
    (fun f => by
      dsimp [SymmetricMonoidalTransformation.comp, SymmetricMonoidalTransformationData.comp,
        SymmetricMonoidalTransformation.id, SymmetricMonoidalTransformationData.id,
        whiskerLeftIso, whiskerRightIso]
      bicategory)
    (fun a b => by
      dsimp [SymmetricMonoidalTransformation.comp, SymmetricMonoidalTransformationData.comp,
        SymmetricMonoidalTransformation.id, SymmetricMonoidalTransformationData.id,
        whiskerLeftIso, whiskerRightIso]
      rw [show tensorHom₂ (ρ_ (θ.app a)).hom (ρ_ (θ.app b)).hom =
        (tensor.mapComp ((θ.app a) ×ₘ (θ.app b)) ((𝟙 (K.obj a)) ×ₘ (𝟙 (K.obj b)))).hom ≫
          tensorHom (θ.app a) (θ.app b) ◁ (tensorId (K.obj a) (K.obj b)).hom ≫ (ρ_ _).hom from
        tensor.map₂_right_unitor (θ.app a ×ₘ θ.app b)]
      bicategory)
    (by
      dsimp [SymmetricMonoidalTransformation.comp, SymmetricMonoidalTransformationData.comp,
        SymmetricMonoidalTransformation.id, SymmetricMonoidalTransformationData.id,
        whiskerLeftIso, whiskerRightIso]
      bicategory)

end SymmetricMonoidalModification

/-- The bicategory of symmetric monoidal homomorphisms from `B` to `C`: the 1-morphisms are the
symmetric monoidal transformations and the 2-morphisms the symmetric monoidal modifications.

-/
instance SymmetricMonoidalHomomorphism.bicategory :
    Bicategory (SymmetricMonoidalHomomorphism B C) where
  homCategory := SymmetricMonoidalTransformation.category
  whiskerLeft θ _ _ m := SymmetricMonoidalModification.whiskerLeft θ m
  whiskerRight m θ := SymmetricMonoidalModification.whiskerRight m θ
  associator := SymmetricMonoidalModification.associator
  leftUnitor := SymmetricMonoidalModification.leftUnitor
  rightUnitor := SymmetricMonoidalModification.rightUnitor
  whiskerLeft_id _ _ := SymmetricMonoidalModification.ext (funext fun _ => whiskerLeft_id _ _)
  whiskerLeft_comp _ _ _ _ _ _ :=
    SymmetricMonoidalModification.ext (funext fun _ => whiskerLeft_comp _ _ _)
  id_whiskerLeft _ := SymmetricMonoidalModification.ext (funext fun _ => id_whiskerLeft _)
  comp_whiskerLeft _ _ _ _ _ :=
    SymmetricMonoidalModification.ext (funext fun _ => comp_whiskerLeft _ _ _)
  id_whiskerRight _ _ := SymmetricMonoidalModification.ext (funext fun _ => id_whiskerRight _ _)
  comp_whiskerRight _ _ _ :=
    SymmetricMonoidalModification.ext (funext fun _ => comp_whiskerRight _ _ _)
  whiskerRight_id _ := SymmetricMonoidalModification.ext (funext fun _ => whiskerRight_id _)
  whiskerRight_comp _ _ _ :=
    SymmetricMonoidalModification.ext (funext fun _ => whiskerRight_comp _ _ _)
  whisker_assoc _ _ _ _ _ :=
    SymmetricMonoidalModification.ext (funext fun _ => whisker_assoc _ _ _)
  whisker_exchange _ _ := SymmetricMonoidalModification.ext (funext fun _ => whisker_exchange _ _)
  pentagon _ _ _ _ := SymmetricMonoidalModification.ext (funext fun _ => pentagon _ _ _ _)
  triangle _ _ := SymmetricMonoidalModification.ext (funext fun _ => triangle _ _)

end

end Canon
