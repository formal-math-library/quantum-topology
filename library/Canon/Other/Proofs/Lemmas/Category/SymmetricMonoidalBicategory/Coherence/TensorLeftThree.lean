import Canon.Other.Proofs.Lemmas.Category.Bicategory.Pseudofunctor.Three
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.EvSlideNatural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Shifted
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.IdentityHomomorphism

/-!
# Composites of three tensored on the left

Tensoring a composite of three 1-morphisms on the left is natural, absorbs further factors and
carries squares past the middle factor. When the middle factor is replaced along a 2-cell, so are
these compatibilities.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory SymmetricMonoidalHomomorphism
  BicatSquare BicategoricalCoherence

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- Tensoring a composite of three on the left is the comparison of a pseudofunctor. -/
theorem comp₃TensorLeft_eq_map₃Iso (x : M) {p q r t : M} (f : p ⟶ q) (g : q ⟶ r) (h : r ⟶ t) :
    comp₃TensorLeft x f g h = map₃Iso (leftTensoring x) f g h := by
  simp only [comp₃TensorLeft, SymmetricMonoidalHomomorphism.compTensorLeft_eq]
  rfl

/-- Tensoring a composite of three on the left is natural in the outer factors. -/
theorem comp₃TensorLeft_natural (x : M) {p q r t : M} {f f' : p ⟶ q} (g : q ⟶ r) {h h' : r ⟶ t}
    (η : f ≅ f') (θ : h ≅ h') :
    whiskerRightIso (tensorIso (Iso.refl (𝟙 x)) η) _ ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (tensorIso (Iso.refl _) θ)) ≪≫
        comp₃TensorLeft x f' g h' =
      comp₃TensorLeft x f g h ≪≫
        tensorIso (Iso.refl _) (whiskerRightIso η _ ≪≫ whiskerLeftIso _ (whiskerLeftIso _ θ)) := by
  rw [comp₃TensorLeft_eq_map₃Iso, comp₃TensorLeft_eq_map₃Iso]
  exact map₃Iso_natural (leftTensoring x) g η θ

/-- Tensoring a square on the left is the image of the square under a pseudofunctor. -/
theorem tensor_id_eq_mapBicatSquare (x : M) {p p' q q' : M} {u : p ⟶ q} {v : p' ⟶ q'} {f : p ⟶ p'}
    {g : q ⟶ q'} (s : BicatSquare u v f g) :
    BicatSquare.tensor (BicatSquare.id (𝟙 x)) s = mapBicatSquare (leftTensoring x) s := by
  have key : BicatSquare.tensor (BicatSquare.id (𝟙 x)) s =
      compTensorLeft x f v ≪≫ tensorIso (Iso.refl _) s ≪≫ (compTensorLeft x u g).symm := by
    ext
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Category.assoc,
      PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
      Iso.refl_hom, Iso.refl_inv, Iso.symm_inv]
    erw [← reassoc_of% (HomFunctor.tensorHom₂_comp _ _ _ _),
      ← reassoc_of% (HomFunctor.tensorHom₂_comp _ _ _ _)]
    simp [unitors_equal]
  rw [key, SymmetricMonoidalHomomorphism.compTensorLeft_eq,
    SymmetricMonoidalHomomorphism.compTensorLeft_eq]
  rfl

/-- Tensoring a composite of three on the left carries a square from behind the middle factor to
its front. -/
theorem comp₃TensorLeft_transfer (x : M) {p q q' r r' t : M} {f : p ⟶ q} {g : q ⟶ r}
    {g' : q' ⟶ r'} {w : q ⟶ q'} {v : r ⟶ r'} {h : r' ⟶ t} (s : BicatSquare g g' w v) :
    whiskerLeftIso _ (whiskerLeftIso _ (compTensorLeft x v h).symm) ≪≫
        whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
          whiskerRightIso (BicatSquare.tensor (BicatSquare.id (𝟙 x)) s).symm _ ≪≫ α_ _ _ _) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (compTensorLeft x f w) _ ≪≫
        comp₃TensorLeft x (f ≫ w) g' h =
      comp₃TensorLeft x f g (v ≫ h) ≪≫
        tensorIso (Iso.refl _)
          (whiskerLeftIso f ((α_ _ _ _).symm ≪≫ whiskerRightIso s.symm _ ≪≫ α_ _ _ _) ≪≫
            (α_ _ _ _).symm) := by
  rw [comp₃TensorLeft_eq_map₃Iso, comp₃TensorLeft_eq_map₃Iso, tensor_id_eq_mapBicatSquare,
    SymmetricMonoidalHomomorphism.compTensorLeft_eq,
    SymmetricMonoidalHomomorphism.compTensorLeft_eq]
  exact map₃Iso_transfer (leftTensoring x) s

/-- The shift of a factor to the front of an inserted pair is natural. -/
theorem coevHeadShift_natural {a b x x' z z' : M} (c : unit ⟶ tensorObj a b) (f : x ⟶ x')
    (k : z ⟶ z') :
    IsCompatible (BicatSquare.tensor (BicatSquare.id f) (coevHeadNat c k))
      (BicatSquare.paste (coevHeadNat c (tensorHom f k))
        (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (swapHeadNat (𝟙 b) f k))
          (swapHeadNat (𝟙 a) f (tensorHom (𝟙 b) k))))
      (coevHeadShift c x z) (coevHeadShift c x' z') := by
  dsimp only [coevHeadShift, swapHeadNat, bicategoricalIsoComp, bicategoricalIso]
  simp only [assoc_iso, assoc'_iso, refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.left_iso]
  refine IsCompatible.symm ?_
  repeat' first
    | with_reducible first
      | apply IsCompatible.pasteLeft
      | apply IsCompatible.pasteRight
      | exact isCompatible_compTensorLeft _ _ _
      | exact (coevHeadSlide_natural _ _ _).symm
      | apply IsCompatible.trans
      | exact isCompatible_refl _
      | exact isCompatible_id_paste _
      | exact isCompatible_paste_id _
      | exact isCompatible_tensor_id _ _
      | apply IsCompatible.tensor
    | exact isCompatible_paste_assoc _ _ _
    | exact (isCompatible_paste_assoc _ _ _).symm
    | exact swapHeadInvolution_natural _ _ _

/-- Tensoring a composite of three on the left absorbs a factor in front. -/
theorem comp₃TensorLeft_prepend (x : M) {p q r t z : M} (v : p ⟶ q) (f : q ⟶ r) (g : r ⟶ t)
    (h : t ⟶ z) :
    whiskerLeftIso _ (comp₃TensorLeft x f g h) ≪≫ compTensorLeft x v (f ≫ g ≫ h) ≪≫
        tensorIso (Iso.refl _) (α_ v f (g ≫ h)).symm =
      (α_ _ _ _).symm ≪≫ whiskerRightIso (compTensorLeft x v f) _ ≪≫
        comp₃TensorLeft x (v ≫ f) g h := by
  rw [comp₃TensorLeft_eq_map₃Iso, comp₃TensorLeft_eq_map₃Iso,
    SymmetricMonoidalHomomorphism.compTensorLeft_eq,
    SymmetricMonoidalHomomorphism.compTensorLeft_eq]
  exact map₃Iso_prepend (leftTensoring x) v f g h

/-- Tensoring a composite of three on the left absorbs a factor behind. -/
theorem comp₃TensorLeft_append (x : M) {p q r t z : M} (f : p ⟶ q) (g : q ⟶ r) (h : r ⟶ t)
    (u : t ⟶ z) :
    whiskerRightIso (comp₃TensorLeft x f g h) _ ≪≫ compTensorLeft x (f ≫ g ≫ h) u ≪≫
        tensorIso (Iso.refl _) (α_ f (g ≫ h) u ≪≫ whiskerLeftIso f (α_ g h u)) =
      α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _) ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (compTensorLeft x h u)) ≪≫
        comp₃TensorLeft x f g (h ≫ u) := by
  rw [comp₃TensorLeft_eq_map₃Iso, comp₃TensorLeft_eq_map₃Iso,
    SymmetricMonoidalHomomorphism.compTensorLeft_eq,
    SymmetricMonoidalHomomorphism.compTensorLeft_eq]
  exact map₃Iso_append (leftTensoring x) f g h u

/-- A slide of the middle factor commutes with 2-cells on the outer ones. -/
theorem conj_middle {B : Type u} [Bicategory.{w, v} B] {p q r t : B} {A A' : p ⟶ q}
    {X Y : q ⟶ r} {D D' : r ⟶ t} {K K' : p ⟶ t} (T : X ≅ Y)
    (j : A ≫ X ≫ D ≅ K) (j' : A' ≫ X ≫ D' ≅ K') (κ : K ≅ K') (η : A ≅ A') (θ : D ≅ D')
    (h : whiskerRightIso η _ ≪≫ whiskerLeftIso _ (whiskerLeftIso _ θ) ≪≫ j' = j ≪≫ κ) :
    (j.symm ≪≫ whiskerLeftIso A (whiskerRightIso T D)).symm ≪≫ κ ≪≫
        (j'.symm ≪≫ whiskerLeftIso A' (whiskerRightIso T D')) =
      whiskerRightIso η (Y ≫ D) ≪≫ whiskerLeftIso A' (whiskerLeftIso Y θ) := by
  have h' := congrArg Iso.hom h
  ext
  dsimp [whiskerLeftIso, whiskerRightIso] at h' ⊢
  have e : κ.hom ≫ j'.inv = j.inv ≫ η.hom ▷ (X ≫ D) ≫ A' ◁ X ◁ θ.hom := by
    rw [← cancel_epi j.hom, Iso.hom_inv_id_assoc, ← reassoc_of% h', Iso.hom_inv_id,
      Category.comp_id]
  calc
    _ = (A ◁ T.inv ▷ D ≫ j.hom) ≫ (κ.hom ≫ j'.inv) ≫ A' ◁ T.hom ▷ D' := by simp
    _ = A ◁ T.inv ▷ D ≫ η.hom ▷ (X ≫ D) ≫ A' ◁ (X ◁ θ.hom ≫ T.hom ▷ D') := by simp [e]
    _ = (A ◁ T.inv ▷ D ≫ η.hom ▷ (X ≫ D)) ≫ A' ◁ T.hom ▷ D ≫ A' ◁ Y ◁ θ.hom := by
      rw [whisker_exchange]; simp
    _ = η.hom ▷ (Y ≫ D) ≫ A' ◁ (T.inv ≫ T.hom) ▷ D ≫ A' ◁ Y ◁ θ.hom := by
      rw [whisker_exchange]; simp
    _ = _ := by simp

/-- A square carried past a slide of the middle factor is the square carried past both parts. -/
theorem transfer_middle {B : Type u} [Bicategory.{w, v} B] {p q q' q₂ q₂' r r' t : B} {A : p ⟶ q}
    {A' : p ⟶ q'} {W : q ⟶ q'} {G : q ⟶ r} {G' : q' ⟶ r'} {V : r ⟶ r'} {D : r' ⟶ t}
    {D₀ : r ⟶ t} {S : q ⟶ q₂} {E : q₂ ⟶ r} {S' : q' ⟶ q₂'} {E' : q₂' ⟶ r'} {Z : q₂ ⟶ q₂'}
    {K K' : p ⟶ t} (s : BicatSquare G G' W V) (k : BicatSquare S S' W Z)
    (n : BicatSquare E E' Z V) (T : G ≅ S ≫ E) (T' : G' ≅ S' ≫ E') (α : A ≫ W ≅ A')
    (β : V ≫ D ≅ D₀) (j : A ≫ G ≫ D₀ ≅ K) (j' : A' ≫ G' ≫ D ≅ K') (κ : K ≅ K')
    (h : whiskerLeftIso _ (whiskerLeftIso _ β.symm) ≪≫
        whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso s.symm _ ≪≫ α_ _ _ _) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso α _ ≪≫ j' = j ≪≫ κ)
    (hT : W ◁ T'.hom ≫ (BicatSquare.paste k n).hom = s.hom ≫ T.hom ▷ V) :
    (j.symm ≪≫ whiskerLeftIso A (whiskerRightIso T D₀)).symm ≪≫ κ ≪≫
        (j'.symm ≪≫ whiskerLeftIso A' (whiskerRightIso T' D)) =
      (Iso.refl (A ≫ (S ≫ E) ≫ D₀) ≪⊗≫ whiskerLeftIso (A ≫ S) (whiskerLeftIso E β.symm) ≪⊗≫
        whiskerLeftIso (A ≫ S) (whiskerRightIso n.symm D) ≪⊗≫
        whiskerLeftIso A (whiskerRightIso k.symm (E' ≫ D)) ≪⊗≫
        whiskerRightIso α (S' ≫ E' ≫ D) ≪⊗≫ Iso.refl (A' ≫ (S' ≫ E') ≫ D)) := by
  have h' := congrArg Iso.hom h
  ext
  dsimp [whiskerLeftIso, whiskerRightIso, bicategoricalIsoComp, bicategoricalIso,
    BicatSquare.paste] at h' hT ⊢
  have e : κ.hom ≫ j'.inv = j.inv ≫ A ◁ G ◁ β.inv ≫ A ◁ ((α_ G V D).inv ≫ s.inv ▷ D ≫
      (α_ W G' D).hom) ≫ (α_ A W (G' ≫ D)).inv ≫ α.hom ▷ (G' ≫ D) := by
    rw [← cancel_epi j.hom, Iso.hom_inv_id_assoc, ← reassoc_of% h', Iso.hom_inv_id,
      Category.comp_id]
  have e' : s.inv ≫ W ◁ T'.hom =
      T.hom ▷ V ⊗≫ S ◁ n.inv ⊗≫ k.inv ▷ E' ⊗≫ 𝟙 (W ≫ S' ≫ E') := by
    calc _ = s.inv ≫ (W ◁ T'.hom ≫ (BicatSquare.paste k n).hom) ≫
          (BicatSquare.paste k n).inv := by simp
      _ = _ := by
        dsimp [BicatSquare.paste, whiskerLeftIso, whiskerRightIso]
        rw [hT, Category.assoc, Iso.inv_hom_id_assoc]
        bicategory
  calc
    _ = (A ◁ T.inv ▷ D₀ ≫ j.hom) ≫ (κ.hom ≫ j'.inv) ≫ A' ◁ T'.hom ▷ D := by simp
    _ = 𝟙 _ ⊗≫ A ◁ (T.inv ▷ D₀ ≫ G ◁ β.inv) ⊗≫ A ◁ s.inv ▷ D ⊗≫
          (α.hom ▷ (G' ≫ D) ≫ A' ◁ T'.hom ▷ D) ⊗≫ 𝟙 _ := by
      rw [e]; simp only [Category.assoc, Iso.hom_inv_id_assoc]; bicategory
    _ = 𝟙 _ ⊗≫ A ◁ (S ≫ E) ◁ β.inv ⊗≫ A ◁ T.inv ▷ (V ≫ D) ⊗≫
          A ◁ (s.inv ≫ W ◁ T'.hom) ▷ D ⊗≫ α.hom ▷ ((S' ≫ E') ≫ D) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, ← whisker_exchange α.hom]; bicategory
    _ = 𝟙 _ ⊗≫ A ◁ (S ≫ E) ◁ β.inv ⊗≫ A ◁ (T.inv ≫ T.hom) ▷ (V ≫ D) ⊗≫
          A ◁ S ◁ n.inv ▷ D ⊗≫ A ◁ k.inv ▷ (E' ≫ D) ⊗≫ α.hom ▷ ((S' ≫ E') ≫ D) ⊗≫ 𝟙 _ := by
      rw [e']; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- A factor in front is absorbed past a slide of the middle factor. -/
theorem prepend_middle {B : Type u} [Bicategory.{w, v} B] {p₀ p q r t : B} {V : p₀ ⟶ p}
    {A : p ⟶ q} {A' : p₀ ⟶ q} {X Y : q ⟶ r} {D : r ⟶ t} {K : p ⟶ t} {K₁ K' : p₀ ⟶ t}
    (T : X ≅ Y) (j : A ≫ X ≫ D ≅ K) (j' : A' ≫ X ≫ D ≅ K') (β : V ≫ K ≅ K₁) (κ : K₁ ≅ K')
    (γ : V ≫ A ≅ A')
    (h : whiskerLeftIso _ j ≪≫ β ≪≫ κ =
      (α_ _ _ _).symm ≪≫ whiskerRightIso γ _ ≪≫ j') :
    whiskerLeftIso V (j.symm ≪≫ whiskerLeftIso A (whiskerRightIso T D)).symm ≪≫ β ≪≫ κ ≪≫
        (j'.symm ≪≫ whiskerLeftIso A' (whiskerRightIso T D)) =
      (α_ _ _ _).symm ≪≫ whiskerRightIso γ _ := by
  have h' := congrArg Iso.hom h
  ext
  dsimp [whiskerLeftIso, whiskerRightIso] at h' ⊢
  simp only [Bicategory.whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% h', Iso.hom_inv_id_assoc, associator_inv_naturality_right_assoc,
    whisker_exchange_assoc, ← Bicategory.whiskerLeft_comp]
  simp

/-- A factor behind is absorbed past a slide of the middle factor. -/
theorem append_middle {B : Type u} [Bicategory.{w, v} B] {p q r t t' : B} {U : t ⟶ t'}
    {A : p ⟶ q} {X Y : q ⟶ r} {D : r ⟶ t} {D' : r ⟶ t'} {K : p ⟶ t} {K₁ K' : p ⟶ t'}
    (T : X ≅ Y) (j : A ≫ X ≫ D ≅ K) (j' : A ≫ X ≫ D' ≅ K') (β : K ≫ U ≅ K₁) (κ : K₁ ≅ K')
    (γ : D ≫ U ≅ D')
    (h : whiskerRightIso j U ≪≫ β ≪≫ κ =
      α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _) ≪≫ whiskerLeftIso _ (whiskerLeftIso _ γ) ≪≫ j') :
    whiskerRightIso (j.symm ≪≫ whiskerLeftIso A (whiskerRightIso T D)).symm U ≪≫ β ≪≫ κ ≪≫
        (j'.symm ≪≫ whiskerLeftIso A (whiskerRightIso T D')) =
      α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _) ≪≫ whiskerLeftIso _ (whiskerLeftIso _ γ) := by
  have h' := congrArg Iso.hom h
  ext
  dsimp [whiskerLeftIso, whiskerRightIso] at h' ⊢
  simp only [comp_whiskerRight, Category.assoc]
  rw [reassoc_of% h', Iso.hom_inv_id_assoc]
  calc
    _ = 𝟙 _ ⊗≫ A ◁ T.inv ▷ (D ≫ U) ⊗≫ A ◁ (X ◁ γ.hom ≫ T.hom ▷ D') ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ A ◁ (T.inv ≫ T.hom) ▷ (D ≫ U) ⊗≫ A ◁ Y ◁ γ.hom ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

end Canon.SymmetricMonoidalBicategoryData
