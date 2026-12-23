import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.FurtherFactor.Inverse
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.PullPasting
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ShiftSquare
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.TensorLeftThree

/-!
# The hexagonator `S` behind a factor

The square of the hexagonator `S`, tensored with an object on the left, read as the hexagonator on
the factors of its sides.

## Main results

* `tensorLeft_shiftSquare_inv`: the reading.
-/

namespace Canon

open CategoryTheory Bicategory

universe w v u

/-- The image of a cell onto a composite, regrouped on the images of the parts. -/
theorem BicatSquare.map₂_split_regroup {B C : Type u} [Bicategory.{w, v} B]
    [Bicategory.{w, v} C] (F : B ⥤ᵖ C) {o p q r s t : B} {x : o ⟶ t} (e : o ⟶ p) (f : p ⟶ q)
    (g : q ⟶ r) (h : r ⟶ s) (k : s ⟶ t) (σ : x ⟶ e ≫ (f ≫ g ≫ h) ≫ k) :
    F.map₂ σ ≫ (F.mapComp e _).hom ≫
        F.map e ◁ ((F.mapComp (f ≫ g ≫ h) k).hom ≫
          ((F.mapComp f (g ≫ h)).hom ≫ F.map f ◁ (F.mapComp g h).hom) ▷ F.map k) ⊗≫
        F.map e ◁ (F.map f ◁ (F.map g ◁ (F.mapComp h k).inv ≫ (F.mapComp g (h ≫ k)).inv) ≫
          (F.mapComp f (g ≫ h ≫ k)).inv) =
      F.map₂ (σ ≫ e ◁ ((α_ f (g ≫ h) k).hom ≫ f ◁ (α_ g h k).hom)) ≫
        (F.mapComp e _).hom := by
  rw [F.map₂_comp, F.map₂_whisker_left]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  congr 2
  have e₄ := BicatSquare.map₂_regroup F f g h k
  rw [← cancel_mono (F.map e ◁ ((F.mapComp f (g ≫ h ≫ k)).hom ≫
    F.map f ◁ ((F.mapComp g (h ≫ k)).hom ≫ F.map g ◁ (F.mapComp h k).hom))), ← whiskerLeft_comp,
    e₄]
  simp [bicategoricalComp]
  simp only [← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, Category.comp_id]

end Canon

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- The hexagonator `S` behind a factor, on the factors of its sides, is the tensored square. -/
theorem tensorLeft_shiftSquare_inv (c a b d : M) :
    tensorHom₂ (𝟙 (𝟙 c)) (hexagonatorSplit a b d).hom ≫
        (compTensorLeft c (associator a b d).hom _).inv ≫
        tensorHom (𝟙 c) (associator a b d).hom ◁
          ((compTensorLeft c (tensorHom (𝟙 a) (braiding b d) ≫ (associator a d b).inv ≫
              tensorHom (braiding a d) (𝟙 b)) (associator d a b).hom).inv ≫
            (comp₃TensorLeft c (tensorHom (𝟙 a) (braiding b d)) (associator a d b).inv
              (tensorHom (braiding a d) (𝟙 b))).inv ▷
              tensorHom (𝟙 c) (associator d a b).hom) ⊗≫
        tensorHom (𝟙 c) (associator a b d).hom ◁
          (tensorHom (𝟙 c) (tensorHom (𝟙 a) (braiding b d)) ◁
              (comp₃TensorLeft c (associator a d b).inv (tensorHom (braiding a d) (𝟙 b))
                (associator d a b).hom).hom ≫
            (compTensorLeft c (tensorHom (𝟙 a) (braiding b d)) (swapHead a d b)).hom) =
      (ρ_ _).inv ≫ tensorHom (𝟙 c) (braiding (tensorObj a b) d) ◁ (tensorId c _).inv ≫
        (BicatSquare.tensor (BicatSquare.id (𝟙 c)) (shiftSquare a b d)).inv := by
  let F := SymmetricMonoidalHomomorphism.leftTensoring (M := M) c
  have k : (shiftSquare a b d).inv = (ρ_ _).hom ≫ (hexagonatorSplit a b d).hom ≫
      _ ◁ ((α_ _ _ _).hom ≫ _ ◁ (α_ _ _ _).hom) := by
    simp [swapHeadShift]
  rw [tensor_id_eq_mapBicatSquare]
  simp only [comp₃TensorLeft, mapBicatSquare, SymmetricMonoidalHomomorphism.compTensorLeft_eq,
    Iso.symm_inv]
  change F.map₂ (hexagonatorSplit a b d).hom ≫ _ =
    _ ≫ _ ≫ (((F.mapComp _ _).inv ≫ F.map₂ (shiftSquare a b d).inv) ≫ (F.mapComp _ _).hom)
  refine (BicatSquare.map₂_split_regroup F _ _ _ _ _ _).trans ?_
  rw [k, ← leftTensoring_mapId, F.map₂_comp (ρ_ _).hom]
  generalize (hexagonatorSplit a b d).hom ≫ (associator a b d).hom ◁
    ((α_ _ _ _).hom ≫ _ ◁ (α_ _ _ _).hom) = σ
  have key : ∀ {x y : M} (f : x ⟶ y),
      (ρ_ (F.map f)).inv ≫ F.map f ◁ (F.mapId y).inv ≫ (F.mapComp f (𝟙 y)).inv ≫
        F.map₂ (ρ_ f).hom = 𝟙 _ := fun f => by simp [F.map₂_right_unitor]
  simp only [Category.assoc]
  exact ((reassoc_of% key (braiding (tensorObj a b) d)) _).symm

/-- The square of an exchange at identities of the exchanged factors, as three structure cells. -/
theorem swapHeadNat_third (a b : M) {c c' : M} (h : c ⟶ c') :
    swapHeadNat (𝟙 a) (𝟙 b) h =
      BicatSquare.paste (associatorInvNatThird a b h)
        (BicatSquare.paste (u := tensorHom (braiding a b) (𝟙 c))
          (v := tensorHom (braiding a b) (𝟙 c')) (interchange (braiding a b) h).symm
          (associatorNatThird b a h)) := by
  let T := tensorIso (tensorId a b) (Iso.refl h)
  let T' := tensorIso (tensorId b a) (Iso.refl h)
  have hm : BicatSquare.changeSides T T'
      (BicatSquare.tensor (braidingNat (𝟙 a) (𝟙 b)) (BicatSquare.id h)) =
      (interchange (braiding a b) h).symm := by
    rw [← BicatSquare.tensor_changeSides, isTransformation.braidingNat_id',
      BicatSquare.changeSides_changeSides, Iso.symm_self_id, Iso.symm_self_id,
      BicatSquare.changeSides_refl, BicatSquare.changeSides_refl]
    ext
    simp
  have e₁ : (associatorInvNatThird a b h : BicatSquare (associator a b c).inv
      (associator a b c').inv _ _) =
      BicatSquare.changeSides (Iso.refl _) T (associatorInvNat (𝟙 a) (𝟙 b) h) := by
    ext; simp [T]
  have e₂ : (associatorNatThird b a h : BicatSquare (associator b a c).hom
      (associator b a c').hom _ _) =
      BicatSquare.changeSides T' (Iso.refl _) (associatorNat (𝟙 b) (𝟙 a) h) := by
    ext; simp [T']
  rw [e₁, e₂, ← hm, BicatSquare.paste_changeSides, BicatSquare.paste_changeSides,
    BicatSquare.changeSides_refl]
  rfl

end Canon.SymmetricMonoidalBicategoryData
