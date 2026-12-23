import Mathlib.Tactic.CategoryTheory.BicategoricalComp
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Cancel

/-!
# Pseudofunctors and mates between composites of three

Suppose two invertible 2-cells between composites of three 1-morphisms are mates along
cancellations of the outer factors. Then so are their images under a pseudofunctor, read on the
composites of the images. Likewise cancellations, alone or followed by a slide, are preserved,
and so are composites of whiskered 2-cells between composites of three.
-/

namespace Canon

open CategoryTheory Bicategory

universe w v u w' v' u'

variable {B : Type u} [Bicategory.{w, v} B] {C : Type u'} [Bicategory.{w', v'} C]
  (F : Pseudofunctor B C)

/-- The comparison of the composite of three images with the image of the composite. -/
abbrev map₃Iso {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    F.map f ≫ F.map g ≫ F.map h ≅ F.map (f ≫ g ≫ h) :=
  whiskerLeftIso _ (F.mapComp g h).symm ≪≫ (F.mapComp f (g ≫ h)).symm

/-- A pseudofunctor preserves mates along a cancellation of the first factor. -/
theorem map₂_mate_first {a b c c' d e : B} {f' : a ⟶ b} {f : b ⟶ a} {w₁ : a ⟶ c} {w₂ : c ⟶ d}
    {q₁ : b ⟶ c'} {q₂ : c' ⟶ e} {k : e ⟶ d} {k' : d ⟶ e}
    (η : f ≫ w₁ ≫ w₂ ≅ q₁ ≫ q₂ ≫ k) (η' : f' ≫ q₁ ≫ q₂ ≅ w₁ ≫ w₂ ≫ k')
    (p : f' ≫ f ≅ 𝟙 a) (r : k' ≫ k ≅ 𝟙 d)
    (h : f' ◁ η.hom ⊗≫ η'.hom ▷ k ⊗≫ (w₁ ≫ w₂) ◁ r.hom ⊗≫ 𝟙 (w₁ ≫ w₂) =
      𝟙 _ ⊗≫ p.hom ▷ (w₁ ≫ w₂) ⊗≫ 𝟙 (w₁ ≫ w₂)) :
    F.map f' ◁ (map₃Iso F f w₁ w₂ ≪≫ F.map₂Iso η ≪≫ (map₃Iso F q₁ q₂ k).symm).hom ⊗≫
      (map₃Iso F f' q₁ q₂ ≪≫ F.map₂Iso η' ≪≫ (map₃Iso F w₁ w₂ k').symm).hom ▷ F.map k ⊗≫
      (F.map w₁ ≫ F.map w₂) ◁ ((F.mapComp k' k).symm ≪≫ F.map₂Iso r ≪≫ F.mapId d).hom ⊗≫
        𝟙 (F.map w₁ ≫ F.map w₂) =
    𝟙 _ ⊗≫ ((F.mapComp f' f).symm ≪≫ F.map₂Iso p ≪≫ F.mapId a).hom ▷
      (F.map w₁ ≫ F.map w₂) ⊗≫ 𝟙 (F.map w₁ ≫ F.map w₂) := by
  have h' := congrArg F.map₂ h
  simp [bicategoricalComp, F.map₂_whisker_left, F.map₂_whisker_right, F.map₂_associator,
    F.map₂_left_unitor, F.map₂_right_unitor, BicatSquare.map₂_associator_inv] at h' ⊢
  have k₁ : (F.mapComp w₁ w₂).inv ▷ F.map (𝟙 d) ≫ F.map (w₁ ≫ w₂) ◁ (F.mapId d).hom ≫
      (ρ_ (F.map (w₁ ≫ w₂))).hom =
      (F.map w₁ ≫ F.map w₂) ◁ (F.mapId d).hom ≫ (ρ_ _).hom ≫ (F.mapComp w₁ w₂).inv := by
    rw [← whisker_exchange_assoc]
    simp
  rw [k₁] at h'
  have h'' := (F.map f' ◁ F.map f ◁ (F.mapComp w₁ w₂).inv ≫
    F.map f' ◁ (F.mapComp f (w₁ ≫ w₂)).inv) ≫= (h' =≫ (F.mapComp w₁ w₂).hom)
  simp at h''
  refine h''.trans ?_
  rw [← whisker_exchange_assoc (η := (F.mapComp f' f).inv),
    whisker_exchange_assoc (η := (F.mapId a).hom)]
  simp

/-- A pseudofunctor preserves mates along a cancellation of the last factor. -/
theorem map₂_mate_last {a b c c' d e : B} {w₁ : a ⟶ c} {w₂ : c ⟶ d} {f : d ⟶ e} {f' : e ⟶ d}
    {k : a ⟶ b} {k' : b ⟶ a} {q₁ : b ⟶ c'} {q₂ : c' ⟶ e}
    (η : w₁ ≫ w₂ ≫ f ≅ k ≫ q₁ ≫ q₂) (η' : q₁ ≫ q₂ ≫ f' ≅ k' ≫ w₁ ≫ w₂)
    (r : k ≫ k' ≅ 𝟙 a) (p : f ≫ f' ≅ 𝟙 d)
    (h : η.hom ▷ f' ⊗≫ k ◁ η'.hom ⊗≫ r.hom ▷ (w₁ ≫ w₂) ⊗≫ 𝟙 (w₁ ≫ w₂) =
      𝟙 _ ⊗≫ (w₁ ≫ w₂) ◁ p.hom ⊗≫ 𝟙 (w₁ ≫ w₂)) :
    (map₃Iso F w₁ w₂ f ≪≫ F.map₂Iso η ≪≫ (map₃Iso F k q₁ q₂).symm).hom ▷ F.map f' ⊗≫
      F.map k ◁ (map₃Iso F q₁ q₂ f' ≪≫ F.map₂Iso η' ≪≫ (map₃Iso F k' w₁ w₂).symm).hom ⊗≫
      ((F.mapComp k k').symm ≪≫ F.map₂Iso r ≪≫ F.mapId a).hom ▷ (F.map w₁ ≫ F.map w₂) ⊗≫
        𝟙 (F.map w₁ ≫ F.map w₂) =
    𝟙 _ ⊗≫ (F.map w₁ ≫ F.map w₂) ◁ ((F.mapComp f f').symm ≪≫ F.map₂Iso p ≪≫ F.mapId d).hom ⊗≫
      𝟙 (F.map w₁ ≫ F.map w₂) := by
  have h' := congrArg F.map₂ h
  simp [bicategoricalComp, F.map₂_whisker_left, F.map₂_whisker_right, F.map₂_associator,
    F.map₂_left_unitor, F.map₂_right_unitor, BicatSquare.map₂_associator_inv] at h' ⊢
  have k₁ : (F.mapComp w₁ w₂).inv ▷ F.map (𝟙 d) ≫ F.map (w₁ ≫ w₂) ◁ (F.mapId d).hom ≫
      (ρ_ (F.map (w₁ ≫ w₂))).hom =
      (F.map w₁ ≫ F.map w₂) ◁ (F.mapId d).hom ≫ (ρ_ _).hom ≫ (F.mapComp w₁ w₂).inv := by
    rw [← whisker_exchange_assoc]
    simp
  rw [k₁, ← whisker_exchange_assoc (η := (F.mapComp k k').inv),
    whisker_exchange_assoc (η := (F.mapId a).hom)] at h'
  have h'' := (F.map w₁ ◁ (F.mapComp w₂ f).inv ▷ F.map f' ≫
    (α_ (F.map w₁) (F.map (w₂ ≫ f)) (F.map f')).inv ≫
      (F.mapComp w₁ (w₂ ≫ f)).inv ▷ F.map f') ≫= (h' =≫ (F.mapComp w₁ w₂).hom)
  simp at h''
  exact h''

/-- A pseudofunctor preserves a cancellation in front of a composite. -/
theorem map₂_cancel {y z y' z' : B} {r : y ⟶ z} {r' : z ⟶ y} {w : y ⟶ y'} {s : y' ⟶ z'}
    (u : r ≫ r' ≅ 𝟙 y) :
    (α_ _ _ _).symm ≪≫
        whiskerRightIso ((F.mapComp r r').symm ≪≫ F.map₂Iso u ≪≫ F.mapId y)
          (F.map w ≫ F.map s) ≪≫ λ_ _ =
      whiskerLeftIso _ (map₃Iso F r' w s) ≪≫ (F.mapComp r (r' ≫ w ≫ s)).symm ≪≫
        F.map₂Iso ((α_ _ _ _).symm ≪≫ whiskerRightIso u (w ≫ s) ≪≫ λ_ _) ≪≫ F.mapComp w s := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    PrelaxFunctor.map₂Iso_hom]
  simp [F.map₂_whisker_right, F.map₂_associator, F.map₂_left_unitor,
    BicatSquare.map₂_associator_inv]
  rw [whisker_exchange_assoc (η := (F.mapId y).hom),
    ← whisker_exchange_assoc (η := (F.mapComp r r').inv)]
  simp

/-- A pseudofunctor preserves a cancellation followed by a slide. -/
theorem map₂_cancel_slide {x y z x' y' z' : B} {e : x ⟶ y} {r : y ⟶ z} {r' : z ⟶ y} {w : y ⟶ y'}
    {s : y' ⟶ z'} {m : x ⟶ x'} {e' : x' ⟶ y'} (u : r ≫ r' ≅ 𝟙 y) (n : e ≫ w ≅ m ≫ e') :
    (α_ (F.map e) (F.map r) _ ≪≫
        whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
          whiskerRightIso ((F.mapComp r r').symm ≪≫ F.map₂Iso u ≪≫ F.mapId y)
            (F.map w ≫ F.map s) ≪≫ λ_ _) ≪≫
        (α_ _ _ _).symm ≪≫
        whiskerRightIso ((F.mapComp e w).symm ≪≫ F.map₂Iso n ≪≫ F.mapComp m e') (F.map s) ≪≫
        α_ _ _ _) ≪≫ whiskerLeftIso _ (F.mapComp e' s).symm =
      whiskerLeftIso _ (map₃Iso F r' w s) ≪≫ whiskerRightIso (F.mapComp e r).symm _ ≪≫
        (F.mapComp (e ≫ r) (r' ≫ w ≫ s)).symm ≪≫
        F.map₂Iso (α_ e r _ ≪≫
          whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso u (w ≫ s) ≪≫ λ_ _) ≪≫
          (α_ _ _ _).symm ≪≫ whiskerRightIso n s ≪≫ α_ _ _ _) ≪≫ F.mapComp m (e' ≫ s) := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    PrelaxFunctor.map₂Iso_hom]
  simp [F.map₂_whisker_left, F.map₂_whisker_right, F.map₂_associator, F.map₂_left_unitor,
    BicatSquare.map₂_associator_inv]
  rw [← Bicategory.whiskerLeft_comp_assoc (F.map e) (F.map (𝟙 y) ◁ (F.mapComp w s).inv),
    whisker_exchange,
    ← Bicategory.whiskerLeft_comp_assoc (F.map e) ((F.mapComp r r').inv ▷ F.map (w ≫ s)),
    ← whisker_exchange]
  simp
  rw [← Bicategory.whiskerLeft_comp_assoc (F.map e) (F.map r ◁ F.map r' ◁ (F.mapComp w s).inv),
    ← Bicategory.whiskerLeft_comp, ← Bicategory.whiskerLeft_comp, Iso.inv_hom_id]
  simp

/-- A pseudofunctor preserves a composite of whiskered 2-cells between composites of three. -/
theorem map₂_whisker₃ {a b c d b' c' : B} {f₁ : a ⟶ b} {f₂ : b ⟶ c} {f₃ : c ⟶ d} {e : a ⟶ c}
    {m : a ⟶ b'} {e' : b' ⟶ d} {g₁ : b' ⟶ c'} {g₂ : c' ⟶ d} (η : f₁ ≫ f₂ ≅ e)
    (μ : e ≫ f₃ ≅ m ≫ e') (η' : e' ≅ g₁ ≫ g₂) :
    (α_ _ _ _).symm ≪≫
        whiskerRightIso ((F.mapComp f₁ f₂).symm ≪≫ F.map₂Iso η) (F.map f₃) ≪≫
        ((F.mapComp e f₃).symm ≪≫ F.map₂Iso μ ≪≫ F.mapComp m e') ≪≫
        whiskerLeftIso (F.map m) (F.map₂Iso η' ≪≫ F.mapComp g₁ g₂) =
      map₃Iso F f₁ f₂ f₃ ≪≫
        F.map₂Iso ((α_ _ _ _).symm ≪≫ whiskerRightIso η f₃ ≪≫ μ ≪≫ whiskerLeftIso m η') ≪≫
        (map₃Iso F m g₁ g₂).symm := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    PrelaxFunctor.map₂Iso_hom]
  simp [F.map₂_whisker_left, F.map₂_whisker_right, BicatSquare.map₂_associator_inv]

/-- A pseudofunctor preserves a whiskered 2-cell followed by a cancellation at the end. -/
theorem map₂_whisker_cancel_last {a b b' d : B} {f : a ⟶ b} {g : b ⟶ d} {k : a ⟶ b'}
    {l : b' ⟶ d} {l₀ : d ⟶ b'} (t : f ≫ g ≅ k ≫ l)
    (u : l ≫ l₀ ≅ 𝟙 b') :
    (F.mapComp f (g ≫ l₀)).symm ≪≫
        F.map₂Iso ((α_ _ _ _).symm ≪≫ whiskerRightIso t l₀ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso k u ≪≫
          ρ_ k) =
      whiskerLeftIso _ (F.mapComp g l₀) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso ((F.mapComp f g).symm ≪≫ F.map₂Iso t ≪≫ F.mapComp k l) (F.map l₀) ≪≫
        α_ _ _ _ ≪≫
        whiskerLeftIso _ ((F.mapComp l l₀).symm ≪≫ F.map₂Iso u ≪≫ F.mapId b') ≪≫ ρ_ _ := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    PrelaxFunctor.map₂Iso_hom]
  simp [F.map₂_whisker_left, F.map₂_whisker_right, F.map₂_associator, F.map₂_right_unitor,
    BicatSquare.map₂_associator_inv]

/-- A pseudofunctor carries the removal of empty 1-morphisms around a 1-morphism to that around
its image. -/
theorem map₂_units {p q : B} (r : p ⟶ q) {j : p ⟶ p} {j' : q ⟶ q} (i : j ≅ 𝟙 p) (i' : j' ≅ 𝟙 q) :
    ((whiskerLeftIso _ (whiskerRightIso ((F.mapId p).symm ≪≫ F.map₂Iso i.symm) _ ≪≫
          (F.mapComp j r).symm) ≪≫
        whiskerRightIso (F.mapId p).symm _) ≪≫ (F.mapComp (𝟙 p) (j ≫ r)).symm).hom ≫
      F.map₂ ((((λ_ _).hom ≫ i.hom ▷ r ≫ (λ_ r).hom) ≫
        (ρ_ r).inv ≫ r ◁ (i'.inv ≫ (λ_ j').inv))) =
    ((λ_ _).hom ≫ (λ_ _).hom ≫ (ρ_ _).inv ≫ F.map r ◁ (λ_ _).inv) ≫
      (whiskerLeftIso _ ((whiskerLeftIso _ ((F.mapId q).symm ≪≫ F.map₂Iso i'.symm) ≪≫
            whiskerRightIso (F.mapId q).symm _) ≪≫ (F.mapComp (𝟙 q) j').symm) ≪≫
        (F.mapComp r (𝟙 q ≫ j')).symm).hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    PrelaxFunctor.map₂Iso_hom]
  simp [F.map₂_whisker_left, F.map₂_whisker_right, F.map₂_left_unitor]
  rw [← comp_whiskerRight_assoc (F.map₂ i.inv), ← F.map₂_comp, Iso.inv_hom_id, F.map₂_id,
    id_whiskerRight, Category.id_comp, inv_hom_whiskerRight_assoc,
    Pseudofunctor.mapComp_id_right_hom, Pseudofunctor.mapComp_id_left_inv]
  simp only [Category.assoc]
  rw [← F.map₂_comp_assoc (ρ_ r).inv, Iso.inv_hom_id, F.map₂_id, Category.id_comp]
  simp

end Canon
