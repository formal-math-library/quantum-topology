/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Product.Embed
import Canon.Lemmas.TensorCat.GCentre.Structure
import Canon.Lemmas.TensorCat.GCrossed.Nondegenerate.UnitBraiding

/-!
# Crossings of the products in the `G`-centre

The crossed braidings are crossings of an object with the inverse half-braiding, and the inverse
braidings are crossings of an object of degree `1`, which they leave where it is.  So a product
`U ⊗ Y` crosses to `T_g U ⊗ Y`, compatibly with tensor products and composition.

## Main definitions

* `ShortProofs.SurgeryHQFT.crossedCrossing`, `ShortProofs.SurgeryHQFT.neutralCrossing`,
  `ShortProofs.SurgeryHQFT.prodCrossing`: the crossings.
* `ShortProofs.SurgeryHQFT.prodMerge`: a product of two products is the product of the products.
-/

open CategoryTheory MonoidalCategory TensorCat
open TensorCat.Grading (Crossing Anchor)
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (S : BraidedGCrossed k G C)

/-- The crossed braiding at a product with an object of degree `1` on the right. -/
theorem braiding_tensor_right (g : G) (W Y : C) (hW : S.grading.component g W)
    (hY : S.grading.component 1 Y) (h : S.grading.component g (W ⊗ Y)) (U : C) :
    (S.braiding g (W ⊗ Y) h U).hom = (α_ W Y U).hom ≫ W ◁ (S.trivialBraiding Y hY U).hom ≫
      (α_ W U Y).inv ≫ (S.braiding g W hW U).hom ▷ Y ≫
        (α_ ((S.action.F g).obj U) W Y).hom := by
  have hr := S.hexagon_reverse g 1 W Y hW hY U
  have hc := S.braiding_comp_eqToHom (mul_one g) (W ⊗ Y) (S.grading.tensor_mem hW hY) h U
  have hn := S.braiding_naturality_right g W hW (S.action.unitIso.hom.app U)
  have key : eqToHom (congrArg (fun m => (S.action.F m).obj U) (mul_one g)) =
      (S.action.γ g 1).inv.app U ≫ (S.action.F g).map (S.action.unitIso.hom.app U) := by
    rw [← cancel_epi ((S.action.γ g 1).hom.app U), Iso.hom_inv_id_app_assoc,
      S.action.γ_app_one g U]
    simp
  dsimp only [Functor.id_obj, Functor.comp_obj] at hn hr key ⊢
  rw [← hc, key, BraidedGCrossed.trivialBraiding_hom]
  calc
    _ = (α_ W Y U).hom ≫ ((α_ W Y U).inv ≫
          (S.braiding (g * 1) (W ⊗ Y) (S.grading.tensor_mem hW hY) U).hom ≫
            (S.action.γ g 1).inv.app U ▷ (W ⊗ Y) ≫
              (α_ ((S.action.F g).obj ((S.action.F 1).obj U)) W Y).inv) ≫
        (S.action.F g).map (S.action.unitIso.hom.app U) ▷ W ▷ Y ≫ (α_ _ W Y).hom := by monoidal
    _ = 𝟙 _ ⊗≫ W ◁ (S.braiding 1 Y hY U).hom ⊗≫
        ((S.braiding g W hW ((S.action.F 1).obj U)).hom ≫
          (S.action.F g).map (S.action.unitIso.hom.app U) ▷ W) ▷ Y ⊗≫ 𝟙 _ := by
      rw [hr]; monoidal
    _ = _ := by
      rw [← hn]; monoidal

/-- The crossed braiding at a product with an object of degree `1` on the left. -/
theorem braiding_tensor_left (g : G) (X W : C) (hX : S.grading.component 1 X)
    (hW : S.grading.component g W) (h : S.grading.component g (X ⊗ W)) (U : C) :
    (S.braiding g (X ⊗ W) h U).hom = (α_ X W U).hom ≫ X ◁ (S.braiding g W hW U).hom ≫
      (α_ X ((S.action.F g).obj U) W).inv ≫
        (S.trivialBraiding X hX ((S.action.F g).obj U)).hom ▷ W ≫
          (α_ ((S.action.F g).obj U) X W).hom := by
  have hr := S.hexagon_reverse 1 g X W hX hW U
  have hc := S.braiding_comp_eqToHom (one_mul g) (X ⊗ W) (S.grading.tensor_mem hX hW) h U
  have key : eqToHom (congrArg (fun m => (S.action.F m).obj U) (one_mul g)) =
      (S.action.γ 1 g).inv.app U ≫ S.action.unitIso.hom.app ((S.action.F g).obj U) := by
    rw [S.action.unitIso_hom_app_F g U, Iso.inv_hom_id_app_assoc]
  dsimp only [Functor.id_obj, Functor.comp_obj] at hr key ⊢
  rw [← hc, key, BraidedGCrossed.trivialBraiding_hom]
  calc
    _ = (α_ X W U).hom ≫ ((α_ X W U).inv ≫
          (S.braiding (1 * g) (X ⊗ W) (S.grading.tensor_mem hX hW) U).hom ≫
            (S.action.γ 1 g).inv.app U ▷ (X ⊗ W) ≫
              (α_ ((S.action.F 1).obj ((S.action.F g).obj U)) X W).inv) ≫
        S.action.unitIso.hom.app ((S.action.F g).obj U) ▷ X ▷ W ≫ (α_ _ X W).hom := by monoidal
    _ = _ := by
      rw [hr]; monoidal

/-- An object of the first kind crosses by the crossed braidings. -/
def crossedCrossing (g : G) (U : C) : Crossing S.grading g (ofCrossed S U) where
  pt := ofCrossed S ((S.action.F g).obj U)
  e W hW := S.braiding g W hW U
  natural hW hW' f := S.braiding_naturality_left g hW hW' f U
  tensor_right W Y hW hY h := braiding_tensor_right S g W Y hW hY h U
  tensor_left X W hX hW h := braiding_tensor_left S g X W hX hW h U

/-- An object of the second kind is its own crossing in every degree, by the inverse braidings. -/
def neutralCrossing (g : G) (Y : C) (hY : S.grading.component 1 Y) :
    Crossing S.grading g (ofNeutral S Y hY) where
  pt := ofNeutral S Y hY
  e W _ := (S.trivialBraiding Y hY W).symm
  natural _ _ f := by
    simp only [Iso.symm_hom, ofNeutral_fst]
    rw [Iso.comp_inv_eq, Category.assoc, S.trivialBraiding_naturality_right Y hY f,
      Iso.inv_hom_id_assoc]
  tensor_right W Y' hW hY' h := by
    simp only [Iso.symm_hom, ofNeutral_fst]
    apply Iso.inv_ext
    rw [← cancel_epi (α_ Y W Y').hom,
      reassoc_of% S.trivialBraiding_hexagon_forward Y hY W Y', ofNeutral_β_inv S Y Y' hY hY']
    simp
  tensor_left X W hX hW h := by
    simp only [Iso.symm_hom, ofNeutral_fst]
    apply Iso.inv_ext
    rw [← cancel_epi (α_ Y X W).hom,
      reassoc_of% S.trivialBraiding_hexagon_forward Y hY X W, ofNeutral_β_inv S Y X hY hX]
    simp

/-- The crossing of a product by the crossings of its factors. -/
def prodCrossing (g : G) (U Y : C) (hY : S.grading.component 1 Y) :
    Crossing S.grading g (prodObj S U Y hY) :=
  (crossedCrossing S g U).tensor (neutralCrossing S g Y hY)

@[simp]
theorem prodCrossing_pt (g : G) (U Y : C) (hY : S.grading.component 1 Y) :
    (prodCrossing S g U Y hY).pt = prodObj S ((S.action.F g).obj U) Y hY :=
  rfl

/-- A morphism of products crosses to the product of the moved and the unmoved morphism. -/
theorem isOver_prodMap (g : G) {U U' Y Y' : C} (hY : S.grading.component 1 Y)
    (hY' : S.grading.component 1 Y') (f : U ⟶ U') (f' : Y ⟶ Y') :
    (prodCrossing S g U Y hY).IsOver (prodCrossing S g U' Y' hY') (prodMap S hY hY' f f')
      (prodMap S hY hY' ((S.action.F g).map f) f') :=
  Crossing.IsOver.tensor (c := crossedCrossing S g U) (d := crossedCrossing S g U')
    (f := ofCrossedMap S f) (h := ofCrossedMap S ((S.action.F g).map f))
    (fun W hW => (S.braiding_naturality_right g W hW f).symm)
    (c' := neutralCrossing S g Y hY) (d' := neutralCrossing S g Y' hY')
    (f' := ofNeutralMap S hY hY' f') (h' := ofNeutralMap S hY hY' f') fun W _ => by
    change (S.trivialBraiding Y hY W).inv ≫ f' ▷ W = W ◁ f' ≫ (S.trivialBraiding Y' hY' W).inv
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv,
      S.trivialBraiding_naturality_left hY hY' f' W]

section Merge

variable (U U' : C) {Y Y' : C} (hY : S.grading.component 1 Y) (hY' : S.grading.component 1 Y')

/-- The tensor product of two objects of the first kind. -/
def crossedTensor : ofCrossed S U ⊗ ofCrossed S U' ≅ ofCrossed S (U ⊗ U') :=
  RelativeCenter.isoMk (Iso.refl (U ⊗ U')) fun V hV => by
    have h1 : (α_ V U U').inv ≫ (S.trivialBraiding V hV U).hom ▷ U' ≫ (α_ U V U').hom ≫
        U ◁ (S.trivialBraiding V hV U').hom ≫ (α_ U U' V).inv =
          (S.trivialBraiding V hV (U ⊗ U')).hom := by
      rw [← cancel_epi (α_ V U U').hom, ← cancel_mono (α_ U U' V).hom]
      simpa using (S.trivialBraiding_hexagon_forward V hV U U').symm
    have e : (ofCrossed S U ⊗ ofCrossed S U').2.β V hV =
        (S.trivialBraiding V hV (U ⊗ U')).symm :=
      Iso.ext_inv ((Grading.GCentre.tensor_inv _ _ V hV).trans h1)
    change 𝟙 (U ⊗ U') ▷ V ≫ (S.trivialBraiding V hV (U ⊗ U')).inv =
      ((ofCrossed S U ⊗ ofCrossed S U').2.β V hV).hom ≫ V ◁ 𝟙 (U ⊗ U')
    rw [e, id_whiskerRight, Category.id_comp]
    exact ((congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_id _ _)).trans (Category.comp_id _)).symm

/-- The tensor product of two objects of the second kind. -/
def neutralTensor (h : S.grading.component 1 (Y ⊗ Y')) :
    ofNeutral S Y hY ⊗ ofNeutral S Y' hY' ≅ ofNeutral S (Y ⊗ Y') h :=
  RelativeCenter.isoMk (Iso.refl (Y ⊗ Y')) fun V hV => by
    have h1 : (α_ V Y Y').inv ≫ (S.trivialBraiding Y hY V).inv ▷ Y' ≫ (α_ Y V Y').hom ≫
        Y ◁ (S.trivialBraiding Y' hY' V).inv ≫ (α_ Y Y' V).inv =
          (S.trivialBraiding (Y ⊗ Y') h V).inv := by
      symm
      apply Iso.inv_ext
      rw [← cancel_epi (α_ Y Y' V).inv]
      have e' := S.trivialBraiding_hexagon_reverse Y Y' hY hY' h V
      rw [reassoc_of% e']
      simp
    have e : (ofNeutral S Y hY ⊗ ofNeutral S Y' hY').2.β V hV =
        S.trivialBraiding (Y ⊗ Y') h V :=
      Iso.ext_inv ((Grading.GCentre.tensor_inv _ _ V hV).trans h1)
    change 𝟙 (Y ⊗ Y') ▷ V ≫ (S.trivialBraiding (Y ⊗ Y') h V).hom =
      ((ofNeutral S Y hY ⊗ ofNeutral S Y' hY').2.β V hV).hom ≫ V ◁ 𝟙 (Y ⊗ Y')
    rw [e, id_whiskerRight, Category.id_comp]
    exact ((congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_id _ _)).trans (Category.comp_id _)).symm

/-- An object of the second kind moves past one of the first. -/
def neutralSwap : ofNeutral S Y hY ⊗ ofCrossed S U' ≅ ofCrossed S U' ⊗ ofNeutral S Y hY :=
  Crossing.braiding (Crossing.one (ofCrossed S U')) (ofNeutral S Y hY) hY

/-- The product of two products is the product of their factors. -/
def prodMerge (h : S.grading.component 1 (Y ⊗ Y')) :
    prodObj S U Y hY ⊗ prodObj S U' Y' hY' ≅ prodObj S (U ⊗ U') (Y ⊗ Y') h :=
  α_ (ofCrossed S U) (ofNeutral S Y hY) (ofCrossed S U' ⊗ ofNeutral S Y' hY') ≪≫
    whiskerLeftIso (ofCrossed S U)
      ((α_ (ofNeutral S Y hY) (ofCrossed S U') (ofNeutral S Y' hY')).symm ≪≫
        whiskerRightIso (neutralSwap S U' hY) (ofNeutral S Y' hY') ≪≫
          α_ (ofCrossed S U') (ofNeutral S Y hY) (ofNeutral S Y' hY')) ≪≫
      (α_ (ofCrossed S U) (ofCrossed S U') (ofNeutral S Y hY ⊗ ofNeutral S Y' hY')).symm ≪≫
        tensorIso (crossedTensor S U U') (neutralTensor S hY hY' h)

theorem prodMerge_hom_f (h : S.grading.component 1 (Y ⊗ Y')) :
    (prodMerge S U U' hY hY' h).hom.f = (α_ U Y (U' ⊗ Y')).hom ≫
      U ◁ ((α_ Y U' Y').inv ≫ (S.trivialBraiding Y hY U').hom ▷ Y' ≫ (α_ U' Y Y').hom) ≫
        (α_ U U' (Y ⊗ Y')).inv := by
  change (α_ U Y (U' ⊗ Y')).hom ≫ U ◁ ((α_ Y U' Y').inv ≫
      (S.trivialBraiding Y hY U').hom ▷ Y' ≫ (α_ U' Y Y').hom) ≫ (α_ U U' (Y ⊗ Y')).inv ≫
        (𝟙 (U ⊗ U') ⊗ₘ 𝟙 (Y ⊗ Y')) = _
  simp

/-- The middle swap crosses to the middle swap. -/
theorem isOver_neutralSwap (g : G) :
    ((neutralCrossing S g Y hY).tensor (crossedCrossing S g U')).IsOver
      ((crossedCrossing S g U').tensor (neutralCrossing S g Y hY)) (neutralSwap S U' hY).hom
      (neutralSwap S ((S.action.F g).obj U') hY).hom := fun W hW => by
  have e1 := S.trivialBraiding_naturality_right Y hY (S.braiding g W hW U').hom
  have e2 := S.trivialBraiding_hexagon_forward Y hY W U'
  have e3 := S.trivialBraiding_hexagon_forward Y hY ((S.action.F g).obj U') W
  change (Crossing.tensorE (S.trivialBraiding Y hY W).symm (S.braiding g W hW U')).hom ≫
      (S.trivialBraiding Y hY ((S.action.F g).obj U')).hom ▷ W =
    W ◁ (S.trivialBraiding Y hY U').hom ≫
      (Crossing.tensorE (S.braiding g W hW U') (S.trivialBraiding Y hY W).symm).hom
  simp only [Crossing.tensorE_hom, Iso.symm_hom]
  rw [← cancel_epi (α_ W Y U').hom, ← cancel_epi ((S.trivialBraiding Y hY W).hom ▷ U'),
    ← cancel_mono (α_ ((S.action.F g).obj U') Y W).hom,
    ← cancel_mono (((S.action.F g).obj U') ◁ (S.trivialBraiding Y hY W).hom)]
  calc
    _ = (α_ Y W U').hom ≫ Y ◁ (S.braiding g W hW U').hom ≫ (α_ Y _ W).inv ≫
        ((S.trivialBraiding Y hY ((S.action.F g).obj U')).hom ▷ W ≫
          (α_ _ Y W).hom ≫ (S.action.F g).obj U' ◁ (S.trivialBraiding Y hY W).hom) := by
      simp
    _ = (α_ Y W U').hom ≫ (Y ◁ (S.braiding g W hW U').hom ≫
        (S.trivialBraiding Y hY ((S.action.F g).obj U' ⊗ W)).hom) ≫
          (α_ ((S.action.F g).obj U') W Y).hom := by
      rw [← e3]; simp
    _ = ((α_ Y W U').hom ≫ (S.trivialBraiding Y hY (W ⊗ U')).hom ≫ (α_ W U' Y).hom) ≫
        (α_ W U' Y).inv ≫
        (S.braiding g W hW U').hom ▷ Y ≫ (α_ ((S.action.F g).obj U') W Y).hom := by
      rw [e1]; simp
    _ = _ := by
      rw [e2]; simp

/-- The product of two products crosses to the product of the products. -/
theorem isOver_prodMerge (g : G) (h : S.grading.component 1 (Y ⊗ Y')) :
    ((prodCrossing S g U Y hY).tensor (prodCrossing S g U' Y' hY')).IsOver
      (prodCrossing S g (U ⊗ U') (Y ⊗ Y') h) (prodMerge S U U' hY hY' h).hom
      ((prodMerge S ((S.action.F g).obj U) ((S.action.F g).obj U') hY hY' h).hom ≫
        prodMap S h h (μ (S.action.F g) U U') (𝟙 (Y ⊗ Y'))) := by
  have hc : ((crossedCrossing S g U).tensor (crossedCrossing S g U')).IsOver
      (crossedCrossing S g (U ⊗ U')) (crossedTensor S U U').hom
      ((crossedTensor S _ _).hom ≫ ofCrossedMap S (μ (S.action.F g) U U')) := fun W hW => by
    have e := S.hexagon_forward g W hW U U'
    change (Crossing.tensorE (S.braiding g W hW U) (S.braiding g W hW U')).hom ≫
      (𝟙 _ ≫ μ (S.action.F g) U U') ▷ W =
        W ◁ 𝟙 (U ⊗ U') ≫ (S.braiding g W hW (U ⊗ U')).hom
    rw [Category.id_comp, Crossing.tensorE_hom, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    rw [← cancel_epi (α_ W U U').hom]
    simp only [Iso.hom_inv_id_assoc, Category.assoc]
    rw [← reassoc_of% e]
    simp [← comp_whiskerRight]
  have hn : ((neutralCrossing S g Y hY).tensor (neutralCrossing S g Y' hY')).IsOver
      (neutralCrossing S g (Y ⊗ Y') h) (neutralTensor S hY hY' h).hom
      (neutralTensor S hY hY' h).hom := fun W hW => by
    change (Crossing.tensorE (S.trivialBraiding Y hY W).symm
        (S.trivialBraiding Y' hY' W).symm).hom ≫ 𝟙 (Y ⊗ Y') ▷ W =
      W ◁ 𝟙 (Y ⊗ Y') ≫ (S.trivialBraiding (Y ⊗ Y') h W).inv
    rw [MonoidalCategory.whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id,
      Crossing.tensorE_hom]
    simp only [Iso.symm_hom]
    symm
    apply Iso.inv_ext
    rw [← cancel_epi (α_ Y Y' W).inv,
      reassoc_of% S.trivialBraiding_hexagon_reverse Y Y' hY hY' h W]
    simp
  have hi : ∀ (A : S.grading.GCentre) (c : Crossing S.grading g A),
      c.IsOver c (𝟙 A) (𝟙 c.pt) := fun _ c => Crossing.isOver_id c
  have h1 := Crossing.isOver_associator (crossedCrossing S g U) (neutralCrossing S g Y hY)
    (prodCrossing S g U' Y' hY')
  have h2' : ((neutralCrossing S g Y hY).tensor ((crossedCrossing S g U').tensor
      (neutralCrossing S g Y' hY'))).IsOver (((neutralCrossing S g Y hY).tensor
        (crossedCrossing S g U')).tensor (neutralCrossing S g Y' hY'))
      (α_ _ _ _).inv (α_ _ _ _).inv :=
    Crossing.IsOver.inv (Crossing.isOver_associator _ _ _)
  have h2 := h2'.comp
      (((isOver_neutralSwap S U' hY g).tensor (hi _ (neutralCrossing S g Y' hY'))).comp
        (Crossing.isOver_associator (crossedCrossing S g U') (neutralCrossing S g Y hY)
          (neutralCrossing S g Y' hY')))
  have h3 := (hi _ (crossedCrossing S g U)).tensor h2
  have h4 : ((crossedCrossing S g U).tensor ((crossedCrossing S g U').tensor
      ((neutralCrossing S g Y hY).tensor (neutralCrossing S g Y' hY')))).IsOver
      (((crossedCrossing S g U).tensor (crossedCrossing S g U')).tensor
        ((neutralCrossing S g Y hY).tensor (neutralCrossing S g Y' hY')))
      (α_ _ _ _).inv (α_ _ _ _).inv :=
    Crossing.IsOver.inv (Crossing.isOver_associator _ _ _)
  have key := h1.comp (h3.comp (h4.comp (hc.tensor hn)))
  intro W hW
  refine Eq.trans ?_ ((key W hW).trans ?_)
  · refine congrArg (fun m => _ ≫ m ▷ W) ?_
    erw [Grading.GCentre.comp_f, prodMerge_hom_f, prodMap_f]
    change _ = (α_ _ Y (_ ⊗ Y')).hom ≫ (𝟙 ((S.action.F g).obj U) ⊗ₘ ((α_ Y _ Y').inv ≫
      ((S.trivialBraiding Y hY ((S.action.F g).obj U')).hom ⊗ₘ 𝟙 Y') ≫ (α_ _ Y Y').hom)) ≫
        (α_ ((S.action.F g).obj U) ((S.action.F g).obj U') (Y ⊗ Y')).inv ≫
          ((𝟙 _ ≫ μ (S.action.F g) U U') ⊗ₘ 𝟙 (Y ⊗ Y'))
    dsimp only [prodObj_fst]
    monoidal
  · refine congrArg (fun m => W ◁ m ≫ _) ?_
    rw [prodMerge_hom_f]
    change (α_ U Y (U' ⊗ Y')).hom ≫ (𝟙 U ⊗ₘ ((α_ Y U' Y').inv ≫
      ((S.trivialBraiding Y hY U').hom ⊗ₘ 𝟙 Y') ≫ (α_ U' Y Y').hom)) ≫
        (α_ U U' (Y ⊗ Y')).inv ≫ (𝟙 (U ⊗ U') ⊗ₘ 𝟙 (Y ⊗ Y')) = _
    simp

end Merge

/-- The unit of the `G`-centre is the product of two units. -/
def prodUnit (h : S.grading.component 1 (𝟙_ C)) : 𝟙_ S.grading.GCentre ≅ prodObj S (𝟙_ C) (𝟙_ C) h :=
  (λ_ (𝟙_ S.grading.GCentre)).symm ≪≫ tensorIso
    (RelativeCenter.isoMk (A := 𝟙_ S.grading.GCentre) (B := ofCrossed S (𝟙_ C)) (Iso.refl (𝟙_ C))
      fun V hV => by
        change 𝟙 (𝟙_ C) ▷ V ≫ (S.trivialBraiding V hV (𝟙_ C)).inv =
          ((λ_ V).hom ≫ (ρ_ V).inv) ≫ V ◁ 𝟙 (𝟙_ C)
        rw [id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]
        apply Iso.inv_ext
        have hu : S.action.unitIso.hom.app (𝟙_ C) = η (S.action.F 1) := by
          have hm := NatTrans.IsMonoidal.unit (τ := S.action.unitIso.hom)
          rw [← cancel_epi (ε (S.action.F 1)), hm, Functor.Monoidal.ε_η]
          rfl
        rw [BraidedGCrossed.trivialBraiding_hom, hu, S.braiding_unit_right 1 V hV]
        simp)
    (RelativeCenter.isoMk (A := 𝟙_ S.grading.GCentre) (B := ofNeutral S (𝟙_ C) h) (Iso.refl (𝟙_ C))
      fun V hV => by
        change 𝟙 (𝟙_ C) ▷ V ≫ (S.trivialBraiding (𝟙_ C) h V).hom =
          ((λ_ V).hom ≫ (ρ_ V).inv) ≫ V ◁ 𝟙 (𝟙_ C)
        rw [id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]
        exact S.trivialBraiding_unit_left V)

theorem prodUnit_hom_f (h : S.grading.component 1 (𝟙_ C)) :
    (prodUnit S h).hom.f = (λ_ (𝟙_ C)).inv := by
  change (λ_ (𝟙_ C)).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ 𝟙 (𝟙_ C)) = _
  simp

/-- The unit crosses to the unit of the products. -/
theorem isOver_prodUnit (g : G) (h : S.grading.component 1 (𝟙_ C)) :
    (Crossing.unit S.grading g).IsOver (prodCrossing S g (𝟙_ C) (𝟙_ C) h) (prodUnit S h).hom
      ((prodUnit S h).hom ≫ prodMap S h h (ε (S.action.F g)) (𝟙 (𝟙_ C))) := fun W hW => by
  have e : (S.braiding g W hW (𝟙_ C)).hom =
      (ρ_ W).hom ≫ (λ_ W).inv ≫ ε (S.action.F g) ▷ W := by
    rw [← reassoc_of% S.braiding_unit_right g W hW, ← comp_whiskerRight,
      Functor.Monoidal.η_ε, id_whiskerRight, Category.comp_id]
  have e' : (S.trivialBraiding (𝟙_ C) h W).inv = (ρ_ W).hom ≫ (λ_ W).inv := by
    apply Iso.inv_ext
    rw [S.trivialBraiding_unit_left W]
    simp
  change (Crossing.unitE W).hom ≫
      ((prodUnit S h).hom.f ≫ (prodMap S h h (ε (S.action.F g)) (𝟙 (𝟙_ C))).f) ▷ W =
    W ◁ (prodUnit S h).hom.f ≫ (Crossing.tensorE (S.braiding g W hW (𝟙_ C))
      (S.trivialBraiding (𝟙_ C) h W).symm).hom
  rw [prodMap_f, prodUnit_hom_f, Crossing.tensorE_hom]
  simp only [Iso.symm_hom, e, e', Crossing.unitE, Iso.trans_hom, comp_whiskerRight]
  monoidal

/-- A composite of the crossings of a product is the crossing of the product. -/
theorem isOver_prodComp [MonoidalPreadditive C] [MonoidalLinear k C] {g h : G}
    (a : Anchor k S.grading g) (U Y : C) (hY : S.grading.component 1 Y) :
    (Crossing.comp (prodCrossing S h U Y hY)
      (prodCrossing S g ((S.action.F h).obj U) Y hY) a).IsOver
      (prodCrossing S (g * h) U Y hY) (𝟙 _)
      (prodMap S hY hY ((S.action.γ g h).hom.app U) (𝟙 Y)) := by
  have hc : (Crossing.comp (crossedCrossing S h U)
      (crossedCrossing S g ((S.action.F h).obj U)) a).IsOver (crossedCrossing S (g * h) U) (𝟙 _)
      (ofCrossedMap S ((S.action.γ g h).hom.app U)) :=
    Crossing.isOver_of_tensor a fun W₁ W₂ h₁ h₂ h12 => by
      refine (congrArg (· ≫ _) (Crossing.comp_e_tensor _ _ a W₁ W₂ h₁ h₂ h12)).trans ?_
      change ((α_ W₁ W₂ U).hom ≫ W₁ ◁ (S.braiding h W₂ h₂ U).hom ≫
        (α_ W₁ ((S.action.F h).obj U) W₂).inv ≫
          (S.braiding g W₁ h₁ ((S.action.F h).obj U)).hom ▷ W₂ ≫
            (α_ ((S.action.F g).obj ((S.action.F h).obj U)) W₁ W₂).hom) ≫
              (S.action.γ g h).hom.app U ▷ (W₁ ⊗ W₂) =
        (W₁ ⊗ W₂) ◁ 𝟙 U ≫ (S.braiding (g * h) (W₁ ⊗ W₂) h12 U).hom
      simp only [Category.assoc]
      rw [← reassoc_of% S.hexagon_reverse g h W₁ W₂ h₁ h₂ U]
      simp
  have hn : (Crossing.comp (neutralCrossing S h Y hY) (neutralCrossing S g Y hY) a).IsOver
      (neutralCrossing S (g * h) Y hY) (𝟙 _) (𝟙 _) :=
    Crossing.isOver_of_tensor a fun W₁ W₂ h₁ h₂ h12 => by
      refine (congrArg (· ≫ _) (Crossing.comp_e_tensor _ _ a W₁ W₂ h₁ h₂ h12)).trans ?_
      change ((α_ W₁ W₂ Y).hom ≫ W₁ ◁ (S.trivialBraiding Y hY W₂).inv ≫ (α_ W₁ Y W₂).inv ≫
          (S.trivialBraiding Y hY W₁).inv ▷ W₂ ≫ (α_ Y W₁ W₂).hom) ≫ 𝟙 Y ▷ (W₁ ⊗ W₂) =
        (W₁ ⊗ W₂) ◁ 𝟙 Y ≫ (S.trivialBraiding Y hY (W₁ ⊗ W₂)).inv
      rw [id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.comp_id, Category.id_comp]
      symm
      apply Iso.inv_ext
      rw [← cancel_epi (α_ Y W₁ W₂).hom,
        reassoc_of% S.trivialBraiding_hexagon_forward Y hY W₁ W₂]
      simp
  have h0 : (Crossing.comp (prodCrossing S h U Y hY)
      (prodCrossing S g ((S.action.F h).obj U) Y hY) a).IsOver
        ((Crossing.comp (crossedCrossing S h U) (crossedCrossing S g _) a).tensor
          (Crossing.comp (neutralCrossing S h Y hY) (neutralCrossing S g Y hY) a))
      (Iso.refl _).inv (Iso.refl _).inv :=
    Crossing.IsOver.inv (Crossing.isOver_tensor_comp a _ _ _ _)
  have key := h0.comp (hc.tensor hn)
  intro W hW
  refine Eq.trans ?_ ((key W hW).trans ?_)
  · refine congrArg (fun m => _ ≫ m ▷ W) ?_
    change (S.action.γ g h).hom.app U ⊗ₘ 𝟙 Y = 𝟙 _ ≫ ((S.action.γ g h).hom.app U ⊗ₘ 𝟙 Y)
    exact (Category.id_comp _).symm
  · refine congrArg (fun m => W ◁ m ≫ _) ?_
    change 𝟙 _ ≫ (𝟙 U ⊗ₘ 𝟙 Y) = 𝟙 (U ⊗ Y)
    simp

/-- The crossing of a product at a product of degree `g`. -/
theorem prodCrossing_e_hom (g : G) {U U' Y Y' : C} (hU : S.grading.component g U)
    (hY : S.grading.component 1 Y) (hY' : S.grading.component 1 Y')
    (h : S.grading.component g (U ⊗ Y)) :
    (Crossing.tensorE (S.braiding g (U ⊗ Y) h U')
        (S.trivialBraiding Y' hY' (U ⊗ Y)).symm).hom =
      𝟙 _ ⊗≫ U ◁ (S.trivialBraiding Y hY U').hom ▷ Y' ⊗≫
        ((S.braiding g U hU U').hom ⊗ₘ (S.trivialBraiding Y' hY' Y).inv) ⊗≫
          (S.action.F g).obj U' ◁ (S.trivialBraiding Y' hY' U).inv ▷ Y ⊗≫ 𝟙 _ := by
  have e : (S.trivialBraiding Y' hY' (U ⊗ Y)).inv =
      (α_ U Y Y').hom ≫ U ◁ (S.trivialBraiding Y' hY' Y).inv ≫ (α_ U Y' Y).inv ≫
        (S.trivialBraiding Y' hY' U).inv ▷ Y ≫ (α_ Y' U Y).hom := by
    apply Iso.inv_ext
    rw [← cancel_epi (α_ Y' U Y).hom, reassoc_of% S.trivialBraiding_hexagon_forward Y' hY' U Y]
    simp
  rw [Crossing.tensorE_hom, Iso.symm_hom, braiding_tensor_right S g U Y hU hY h U', e,
    MonoidalCategory.tensorHom_def]
  monoidal

end ShortProofs.SurgeryHQFT

end
