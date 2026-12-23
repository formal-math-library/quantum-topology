import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.ProductCoherence
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.TupleConstraint

/-!
# Coherence of the constraints of a tupling

The pentagon, the hexagon, the involutivity of symmetry and the triangle of a tupling hold on pure
cells, hence everywhere.

Original citation: Segal, Categories and cohomology theories.
See more: Malkiewich, Spectra and stable homotopy theory (draft, 8 Aug 2023), Definition 4.1.1
(after Segal, 1974).
-/

noncomputable section

open CategoryTheory
open scoped CategoryTheory.Prod

namespace Canon

universe w

variable {k : Type w} [Field k] {m : ℕ} {P : Type} [Preorder P] {B : Fin m → Collage k P}

namespace Tupling

variable (M : Tupling B) {E T U V R TU UV TV VR TUV UVR W : Fin m → Bool} {i j : P}

theorem α_pentagon (a : IsColourSum T U TU) (b : IsColourSum TU V TUV) (c : IsColourSum TUV R W)
    (d : IsColourSum U V UV) (e : IsColourSum T UV TUV) (f : IsColourSum UV R UVR)
    (g : IsColourSum T UVR W) (p : IsColourSum V R VR) (q : IsColourSum U VR UVR)
    (r : IsColourSum TU VR W) (h : i ≤ j) (X : (M.span T).collage.Cell i j h)
    (Y : (M.span U).collage.Cell i j h) (Z : (M.span V).collage.Cell i j h)
    (O : (M.span R).collage.Cell i j h) :
    (M.product c).map h (M.α a b d e h X Y Z).hom (𝟙 O) ≫ (M.α e c f g h X _ O).hom ≫
        (M.product g).map h (𝟙 X) (M.α d f p q h Y Z O).hom =
      (M.α b c p r h _ Z O).hom ≫ (M.α a r q g h X Y _).hom := by
  refine M.hom_ext₄ a b c (G := 𝟭 _) ⟨inferInstance, inferInstance, inferInstance⟩
    fun x u v w o ↦ ?_
  let xT := (TupleCell.left a i j h).obj ((TupleCell.left b i j h).obj
    ((TupleCell.left c i j h).obj x))
  let xU := (TupleCell.right a i j h).obj ((TupleCell.left b i j h).obj
    ((TupleCell.left c i j h).obj x))
  let xV := (TupleCell.right b i j h).obj ((TupleCell.left c i j h).obj x)
  let xR := (TupleCell.right c i j h).obj x
  have key : (M.product c).map h (M.α a b d e h (M.cell T h xT) (M.cell U h xU)
          (M.cell V h xV)).hom (𝟙 (M.cell R h xR)) ≫
        (M.α e c f g h _ _ _).hom ≫
        (M.product g).map h (𝟙 _) (M.α d f p q h _ _ _).hom =
      (M.α b c p r h _ _ _).hom ≫ (M.α a r q g h _ _ _).hom :=
    (cancel_mono ((M.product g).mapIso h (Iso.refl (M.cell T h xT))
        ((M.product q).mapIso h (Iso.refl (M.cell U h xU))
          ((M.pairing p).ν h ((TupleCell.right r i j h).obj x)) ≪≫
            (M.pairing q).ν h ((TupleCell.right g i j h).obj x)) ≪≫
      (M.pairing g).ν h x).hom).1
      (CollageProduct.pentagon _ _ _ _ _ _ _ _ _ _
        (M.α_naturality e c f g h (𝟙 _)
          ((M.pairing d).ν h ((TupleCell.left f i j h).obj ((TupleCell.right g i j h).obj x))).hom
          (𝟙 _))
        (M.α_naturality b c p r h
          ((M.pairing a).ν h ((TupleCell.left b i j h).obj ((TupleCell.left c i j h).obj x))).hom
          (𝟙 _) (𝟙 _))
        (M.α_naturality a r q g h (𝟙 _) (𝟙 _)
          ((M.pairing p).ν h ((TupleCell.right r i j h).obj x)).hom)
        (M.α_pure a b d e h ((TupleCell.left c i j h).obj x)) (M.α_pure e c f g h x)
        (M.α_pure d f p q h ((TupleCell.right g i j h).obj x)) (M.α_pure b c p r h x)
        (M.α_pure a r q g h x))
  simp only [Functor.id_map]
  rw [CollageProduct.map_comp_assoc, M.α_naturality, Category.comp_id, ← Category.id_comp o,
    ← CollageProduct.map_comp_assoc, M.α_naturality_assoc, CollageProduct.map_comp,
    Category.comp_id, M.α_naturality, ← Category.id_comp u, ← CollageProduct.map_comp]
  simp only [Category.id_comp]
  rw [reassoc_of% key, M.α_naturality_assoc, M.α_naturality]

theorem σ_hexagon (a : IsColourSum T U TU) (b : IsColourSum TU V W) (c : IsColourSum U V UV)
    (d : IsColourSum T UV W) (e : IsColourSum UV T W) (f : IsColourSum U T TU)
    (g : IsColourSum T V TV) (p : IsColourSum U TV W) (q : IsColourSum V T TV) (h : i ≤ j)
    (X : (M.span T).collage.Cell i j h) (Y : (M.span U).collage.Cell i j h)
    (Z : (M.span V).collage.Cell i j h) :
    (M.α a b c d h X Y Z).hom ≫ (M.σ d e h X _).hom ≫ (M.α c e q p h Y Z X).hom =
      (M.product b).map h (M.σ a f h X Y).hom (𝟙 Z) ≫ (M.α f b g p h Y X Z).hom ≫
        (M.product p).map h (𝟙 Y) (M.σ g q h X Z).hom := by
  refine M.hom_ext₃ a b (G := 𝟭 _) ⟨inferInstance, inferInstance, inferInstance⟩
    fun x u v w ↦ ?_
  let xT := (TupleCell.left a i j h).obj ((TupleCell.left b i j h).obj x)
  let xU := (TupleCell.right a i j h).obj ((TupleCell.left b i j h).obj x)
  let xV := (TupleCell.right b i j h).obj x
  have key : (M.α a b c d h (M.cell T h xT) (M.cell U h xU) (M.cell V h xV)).hom ≫
        (M.σ d e h _ _).hom ≫ (M.α c e q p h _ _ _).hom =
      (M.product b).map h (M.σ a f h _ _).hom (𝟙 _) ≫ (M.α f b g p h _ _ _).hom ≫
        (M.product p).map h (𝟙 _) (M.σ g q h _ _).hom :=
    (cancel_mono ((M.product p).mapIso h (Iso.refl (M.cell U h xU))
        ((M.pairing q).ν h ((TupleCell.right p i j h).obj x)) ≪≫
      (M.pairing p).ν h x).hom).1
      (CollageProduct.hexagon _ _ _ _ _ _ _ _ _
        (M.σ_naturality d e h (𝟙 _)
          ((M.pairing c).ν h ((TupleCell.right d i j h).obj x)).hom)
        (M.α_pure a b c d h x) (M.α_pure c e q p h x) (M.α_pure f b g p h x)
        (M.σ_pure d e h x) (M.σ_pure a f h ((TupleCell.left b i j h).obj x))
        (M.σ_pure g q h ((TupleCell.right p i j h).obj x)))
  simp only [Functor.id_map]
  rw [M.α_naturality_assoc, M.σ_naturality_assoc, M.α_naturality,
    CollageProduct.map_comp_assoc, M.σ_naturality, Category.comp_id, ← Category.id_comp w,
    ← CollageProduct.map_comp_assoc, M.α_naturality_assoc, CollageProduct.map_comp,
    Category.comp_id, M.σ_naturality, ← Category.id_comp v, ← CollageProduct.map_comp]
  simp only [Category.id_comp]
  rw [reassoc_of% key]

theorem σ_σ (d₁ : IsColourSum T U W) (d₂ : IsColourSum U T W) (h : i ≤ j)
    (X : (M.span T).collage.Cell i j h) (Y : (M.span U).collage.Cell i j h) :
    (M.σ d₁ d₂ h X Y).hom ≫ (M.σ d₂ d₁ h Y X).hom = 𝟙 _ := by
  refine M.hom_ext₂ d₁ (G := 𝟭 _) ⟨inferInstance, inferInstance, inferInstance⟩
    fun x u v ↦ ?_
  have key : (M.σ d₁ d₂ h (M.cell T h ((TupleCell.left d₁ i j h).obj x))
        (M.cell U h ((TupleCell.right d₁ i j h).obj x))).hom ≫ (M.σ d₂ d₁ h _ _).hom = 𝟙 _ := by
    refine (cancel_mono ((M.pairing d₁).ν h x).hom).1 ?_
    exact (Category.assoc _ _ _).trans (((congrArg (_ ≫ ·) (M.σ_pure d₂ d₁ h x)).trans
      (M.σ_pure d₁ d₂ h x)).trans (Category.id_comp _).symm)
  simp only [Functor.id_map]
  rw [M.σ_naturality_assoc, M.σ_naturality, reassoc_of% key]
  exact (Category.comp_id _).symm

theorem α_υ (hE : IsColourEmpty E) (a : IsColourSum E T T) (b : IsColourSum T U W)
    (c : IsColourSum E W W) (h : i ≤ j) (X : (M.span T).collage.Cell i j h)
    (Y : (M.span U).collage.Cell i j h) :
    (M.α a b b c h (M.cell E h (TupleCell.nil B hE i j h)) X Y).hom ≫ (M.υ hE c h _).hom =
      (M.product b).map h (M.υ hE a h X).hom (𝟙 Y) := by
  have hG : IsRightExactLinear k (((M.product a).functor i j h).obj
      (M.cell E h (TupleCell.nil B hE i j h))) := (M.product a).rightExactLinear_left i j h _
  refine ((M.span T).isSpanningBase i j h).hom_ext
    (hG.comp ((M.product b).rightExactLinear_right i j h Y)) fun t u ↦ ?_
  refine ((M.span U).isSpanningBase i j h).hom_ext
    ((M.product b).rightExactLinear_left i j h _) fun s v ↦ ?_
  let x := (TupleCell.split B b i j h).objPreimage (t, s)
  let r := (TupleCell.split B b i j h).objObjPreimageIso (t, s)
  let u' : M.cell T h ((TupleCell.left b i j h).obj x) ⟶ X :=
    ((M.span T).pure i j h).map r.hom.1 ≫ u
  let v' : M.cell U h ((TupleCell.right b i j h).obj x) ⟶ Y :=
    ((M.span U).pure i j h).map r.hom.2 ≫ v
  have key : (M.α a b b c h (M.cell E h (TupleCell.nil B hE i j h))
        (M.cell T h ((TupleCell.left b i j h).obj x))
        (M.cell U h ((TupleCell.right b i j h).obj x))).hom ≫ (M.υ hE c h _).hom =
      (M.product b).map h (M.υ hE a h _).hom (𝟙 _) :=
    (cancel_mono ((M.pairing b).ν h x).hom).1
      (CollageProduct.triangle _ _ _
        (M.α_naturality a b b c h (M.cellMap E h (TupleCell.emptyIso hE _
          ((TupleCell.left c i j h).obj x)).hom) (𝟙 _) (𝟙 _))
        (M.υ_naturality hE c h ((M.pairing b).ν h x).hom) (M.α_pure a b b c h x)
        (M.υ_pure hE c h x) (M.υ_pure hE a h ((TupleCell.left b i j h).obj x)))
  change (((M.product b).functor i j h).obj _).map v ≫
      (((M.product b).functor i j h).map ((((M.product a).functor i j h).obj _).map u)).app Y ≫
        _ = (((M.product b).functor i j h).obj _).map v ≫
      (((M.product b).functor i j h).map ((((M.product a).functor i j h).obj _).map u)).app Y ≫ _
  simp only [CollageProduct.obj_map, CollageProduct.map_app, CollageProduct.map_comp_assoc,
    Category.id_comp, Category.comp_id]
  refine (cancel_epi ((M.product b).mapIso h ((M.product a).mapIso h (Iso.refl _)
    (((M.span T).pure i j h).mapIso ((CategoryTheory.Prod.fst _ _).mapIso r)))
    (((M.span U).pure i j h).mapIso ((CategoryTheory.Prod.snd _ _).mapIso r))).hom).1 ?_
  change (M.product b).map h ((M.product a).map h (𝟙 _) _) _ ≫ _ =
    (M.product b).map h ((M.product a).map h (𝟙 _) _) _ ≫ _
  rw [CollageProduct.map_comp_assoc, CollageProduct.map_comp_assoc, CollageProduct.map_comp,
    Category.id_comp]
  change (M.product b).map h ((M.product a).map h (𝟙 _) u') v' ≫ _ =
    (M.product b).map h ((M.product a).map h (𝟙 _) u') v' ≫ _
  rw [M.α_naturality_assoc, M.υ_naturality, CollageProduct.map_comp,
    Category.comp_id, M.υ_naturality, ← Category.id_comp v', ← CollageProduct.map_comp]
  simp only [Category.id_comp]
  rw [reassoc_of% key]
  erw [CollageProduct.map_comp, CollageProduct.map_comp, Category.id_comp, Category.id_comp]

end Tupling

end Canon

end
