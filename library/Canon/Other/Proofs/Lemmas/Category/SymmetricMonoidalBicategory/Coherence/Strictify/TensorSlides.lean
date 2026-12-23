import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.StructureSlides
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.TensorComposites

/-!
# Tensor products slide

The square of a tensor product is pasted from an associator square and the squares of its factors,
and each layer commutes with the slides of a path: so a tensor product of sliding sentences slides.
-/

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData

universe w v u t g

/-- The interchange of a tensor product of 1-morphisms is, through the tensorators, the tensor
product of the comparisons of unitors. -/
theorem SymmetricMonoidalBicategoryData.interchange_tensorHom {B : Type u} [Bicategory.{w, v} B]
    [SymmetricMonoidalBicategoryData B] {a a' b b' c c' : B} (f : a ⟶ a') (g : b ⟶ b')
    (Q : c ⟶ c') :
    tensorHom (tensorHom f g) (𝟙 c) ◁ tensorHom₂ (tensorId a' b').hom (𝟙 Q) ≫
        (interchange (tensorHom f g) Q).hom =
      (((tensorComp (tensorHom f g) (𝟙 c) (tensorHom (𝟙 a') (𝟙 b')) Q ≪≫
            tensorIso (tensorComp f g (𝟙 a') (𝟙 b')) (Iso.refl _)).hom ≫
          tensorHom₂ (tensorHom₂ ((ρ_ f).hom ≫ (λ_ f).inv) ((ρ_ g).hom ≫ (λ_ g).inv))
            ((λ_ Q).hom ≫ (ρ_ Q).inv)) ≫
        (tensorComp (tensorHom (𝟙 a) (𝟙 b)) Q (tensorHom f g) (𝟙 c') ≪≫
          tensorIso (tensorComp (𝟙 a) (𝟙 b) f g) (Iso.refl _)).inv) ≫
      tensorHom₂ (tensorId a b).hom (𝟙 Q) ▷ tensorHom (tensorHom f g) (𝟙 c') := by
  have hr : tensorHom₂ (ρ_ f).hom (ρ_ g).hom = (tensorComp f g (𝟙 a') (𝟙 b')).inv ≫
      tensorHom f g ◁ (tensorId a' b').hom ≫ (ρ_ (tensorHom f g)).hom := by
    rw [show tensorHom₂ (ρ_ f).hom (ρ_ g).hom =
      tensor.map₂ (ρ_ (f ×ₘ g : (a, b) ⟶ (a', b'))).hom from rfl, tensor.map₂_right_unitor]
    rfl
  have hl : (tensorComp (𝟙 a) (𝟙 b) f g).hom ≫ tensorHom₂ (λ_ f).hom (λ_ g).hom =
      (tensorId a b).hom ▷ tensorHom f g ≫ (λ_ (tensorHom f g)).hom := by
    rw [show tensorHom₂ (λ_ f).hom (λ_ g).hom =
      tensor.map₂ (λ_ (f ×ₘ g : (a, b) ⟶ (a', b'))).hom from rfl, tensor.map₂_left_unitor]
    simp
  have hl' : tensorHom₂ (λ_ f).inv (λ_ g).inv ≫ (tensorComp (𝟙 a) (𝟙 b) f g).inv ≫
      (tensorId a b).hom ▷ tensorHom f g = (λ_ (tensorHom f g)).inv := by
    rw [← cancel_mono (λ_ (tensorHom f g)).hom]
    simp only [Category.assoc, Iso.inv_hom_id]
    rw [← hl, Iso.inv_hom_id_assoc, ← HomFunctor.tensorHom₂_comp, Iso.inv_hom_id, Iso.inv_hom_id,
      HomFunctor.tensorHom₂_id]
  have h₁ := HomFunctor.tensorComp_natural (𝟙 (tensorHom f g)) (𝟙 (𝟙 c)) (tensorId a' b').hom (𝟙 Q)
  have h₂ := HomFunctor.tensorComp_natural (tensorId a b).hom (𝟙 Q) (𝟙 (tensorHom f g))
    (𝟙 (𝟙 c'))
  simp only [HomFunctor.tensorHom₂_id, Bicategory.whiskerLeft_id, id_whiskerRight,
    Category.id_comp, Category.comp_id] at h₁ h₂
  rw [show (interchange (tensorHom f g) Q).hom = (tensorComp _ _ _ _).hom ≫
    tensorHom₂ ((ρ_ _).hom ≫ (λ_ _).inv) ((λ_ Q).hom ≫ (ρ_ Q).inv) ≫
      (tensorComp _ _ _ _).inv from rfl]
  rw [← cancel_mono (tensorComp (𝟙 (tensorObj a b)) Q (tensorHom f g) (𝟙 c')).hom]
  simp only [Category.assoc, h₂, Iso.trans_hom, Iso.trans_inv, Iso.inv_hom_id_assoc]
  have hI : ∀ {a a' b b' : B} {p p' : a ⟶ a'} {s s' : b ⟶ b'} (η : p ≅ p') (θ : s ≅ s'),
      (tensorIso η θ).hom = tensorHom₂ η.hom θ.hom ∧ (tensorIso η θ).inv = tensorHom₂ η.inv θ.inv :=
    fun _ _ => ⟨rfl, rfl⟩
  simp only [Iso.inv_hom_id, Category.comp_id, reassoc_of% h₁, hI, Iso.refl_hom,
    Iso.refl_inv, ← HomFunctor.tensorHom₂_comp, Category.id_comp]
  refine congrArg (_ ≫ ·) (congrArg₂ (fun p q => tensorHom₂ p q) ?_ rfl)
  rw [HomFunctor.tensorHom₂_comp, Category.assoc, hl', hr]
  simp

namespace SymmetricMonoidalComputad.LayerReading

variable {O : Type t} {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
  {obj : O → B} {H : Word O → Word O → Type t}
  {hom : ∀ {a b : Word O}, H a b → (a.eval obj ⟶ b.eval obj)} {G : List O → List O → Type g}
  {layerHom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L')}
  {R : LayerReading obj hom G layerHom}
  {P : ∀ {L L' : List O} {p q : Layers G L L'},
    (p.eval obj layerHom ≅ q.eval obj layerHom) → Prop}

/-- The exchange of a tensor product is that of its second factor, then that of its first. -/
theorem exchange_tensor {x x' y y' : Word O} (f : Sentence H x x') (g : Sentence H y y')
    {m m' : List O} (q : Layers G m m') :
    (exchange (R.square (.tensor f g) m) (R.square (.tensor f g) m') q).hom =
      ((R.layers f (y.flatten m)).evalAppend obj layerHom (x'.liftLayers (R.layers g m))).hom ▷ _ ≫
        (α_ _ _ _).hom ≫
        _ ◁ (((x'.liftLayers (R.layers g m)).evalAppend obj layerHom
              (x'.liftLayers (y'.liftLayers q))).inv ≫
          eqToHom (congrArg (Layers.eval obj layerHom)
            (x'.liftLayers_append (R.layers g m) (y'.liftLayers q))).symm ≫
          (x'.liftIso ((R.layers g m).evalAppend obj layerHom (y'.liftLayers q) ≪≫
            exchange (R.square g m) (R.square g m') q ≪≫
            ((y.liftLayers q).evalAppend obj layerHom (R.layers g m')).symm)).hom ≫
          eqToHom (congrArg (Layers.eval obj layerHom)
            (x'.liftLayers_append (y.liftLayers q) (R.layers g m'))) ≫
          ((x'.liftLayers (y.liftLayers q)).evalAppend obj layerHom
              (x'.liftLayers (R.layers g m'))).hom) ≫
        (α_ _ _ _).inv ≫
        (exchange (R.square f (y.flatten m)) (R.square f (y.flatten m')) (y.liftLayers q)).hom ▷ _ ≫
        (α_ _ _ _).hom ≫
        _ ◁ ((R.layers f (y.flatten m')).evalAppend obj layerHom
          (x'.liftLayers (R.layers g m'))).inv := by
  let Q := q.eval obj layerHom
  refine (BicatSquare.IsNatural.eq_transport ((Word.tensor x y).readingInverse obj m) ?_).symm
  change BicatSquare.IsNatural
    (BicatSquare.comp
      (BicatSquare.paste (associatorNat (f.eval obj hom) (g.eval obj hom) (𝟙 (nest obj m)))
        (BicatSquare.paste
          (BicatSquare.tensor (BicatSquare.id (f.eval obj hom)) (R.square g m))
          (BicatSquare.changeSides _ _ (BicatSquare.comp (R.square f (y.flatten m))
            (x'.slide obj layerHom (R.layers g m))))))
      (BicatSquare.paste (BicatSquare.changeSides _ _
          (associatorNat (𝟙 (x'.eval obj)) (𝟙 (y'.eval obj)) Q))
        (BicatSquare.paste
          (BicatSquare.tensor (BicatSquare.id (𝟙 (x'.eval obj))) (y'.slide obj layerHom q))
          (x'.slide obj layerHom (y'.liftLayers q)))))
    (BicatSquare.comp
      (BicatSquare.paste (BicatSquare.changeSides _ _
          (associatorNat (𝟙 (x.eval obj)) (𝟙 (y.eval obj)) Q))
        (BicatSquare.paste
          (BicatSquare.tensor (BicatSquare.id (𝟙 (x.eval obj))) (y.slide obj layerHom q))
          (x.slide obj layerHom (y.liftLayers q))))
      (BicatSquare.paste (associatorNat (f.eval obj hom) (g.eval obj hom) (𝟙 (nest obj m')))
        (BicatSquare.paste
          (BicatSquare.tensor (BicatSquare.id (f.eval obj hom)) (R.square g m'))
          (BicatSquare.changeSides _ _ (BicatSquare.comp (R.square f (y.flatten m'))
            (x'.slide obj layerHom (R.layers g m'))))))) _ _
  rw [← BicatSquare.comp_paste, ← BicatSquare.comp_paste, ← BicatSquare.comp_paste,
    ← BicatSquare.comp_paste, BicatSquare.comp_changeSides_left, BicatSquare.comp_changeSides_left,
    BicatSquare.comp_changeSides_right, BicatSquare.comp_changeSides_right]
  let E : ((R.layers g m).append (y'.liftLayers q)).eval obj layerHom ≅
      ((y.liftLayers q).append (R.layers g m')).eval obj layerHom :=
    (R.layers g m).evalAppend obj layerHom (y'.liftLayers q) ≪≫
      exchange (R.square g m) (R.square g m') q ≪≫
      ((y.liftLayers q).evalAppend obj layerHom (R.layers g m')).symm
  have hA : BicatSquare.IsNatural
      (associatorNat (f.eval obj hom ≫ 𝟙 _) (g.eval obj hom ≫ 𝟙 _) (𝟙 (nest obj m) ≫ Q))
      (associatorNat (𝟙 _ ≫ f.eval obj hom) (𝟙 _ ≫ g.eval obj hom) (Q ≫ 𝟙 (nest obj m'))) _ _ :=
    SymmetricMonoidalBicategory.isTransformation.associatorNat_natural
      ((ρ_ (f.eval obj hom)).hom ≫ (λ_ (f.eval obj hom)).inv)
      ((ρ_ (g.eval obj hom)).hom ≫ (λ_ (g.eval obj hom)).inv) ((λ_ Q).hom ≫ (ρ_ Q).inv)
  rw [SymmetricMonoidalBicategory.isTransformation.associatorNat_comp',
    SymmetricMonoidalBicategory.isTransformation.associatorNat_comp'] at hA
  have hA' := ((BicatSquare.isNatural_changeSides _ _ _).trans hA).trans
    (BicatSquare.isNatural_changeSides _ _ _).inv_cells
  have hB := (BicatSquare.isNatural_id
      ((ρ_ (f.eval obj hom)).hom ≫ (λ_ (f.eval obj hom)).inv)).tensor
    (isNatural_exchange (R.square g m) (R.square g m') q)
  rw [← BicatSquare.id_comp, ← BicatSquare.id_comp, BicatSquare.tensor_comp,
    BicatSquare.tensor_comp] at hB
  have hB' := ((BicatSquare.isNatural_changeSides _ _ _).trans hB).trans
    (BicatSquare.isNatural_changeSides _ _ _).inv_cells
  have hS := x'.isNatural_slide E.hom
  rw [x'.slide_append (R.layers g m) (y'.liftLayers q) _ rfl,
    x'.slide_append (y.liftLayers q) (R.layers g m') _ rfl] at hS
  have hS' := ((BicatSquare.isNatural_changeSides _ _ _).trans hS).trans
    (BicatSquare.isNatural_changeSides _ _ _).inv_cells
  have hC := ((((BicatSquare.isNatural_comp_assoc (R.square f (y.flatten m))
        (x'.slide obj layerHom (R.layers g m)) (x'.slide obj layerHom (y'.liftLayers q))).trans
      ((BicatSquare.isNatural_refl (R.square f (y.flatten m))).comp hS')).trans
      (BicatSquare.isNatural_comp_assoc (R.square f (y.flatten m))
        (x'.slide obj layerHom (y.liftLayers q))
        (x'.slide obj layerHom (R.layers g m'))).inv_cells).trans
      ((isNatural_exchange (R.square f (y.flatten m)) (R.square f (y.flatten m'))
        (y.liftLayers q)).comp (BicatSquare.isNatural_refl
          (x'.slide obj layerHom (R.layers g m'))))).trans
    (BicatSquare.isNatural_comp_assoc (x.slide obj layerHom (y.liftLayers q))
      (R.square f (y.flatten m')) (x'.slide obj layerHom (R.layers g m')))
  refine BicatSquare.IsNatural.paste (hA'.changeSides ?p₁ ?q₁)
    (BicatSquare.IsNatural.paste hB' (hC.changeSides ?p₃ ?q₃))
  case p₁ => exact interchange_tensorHom _ _ _
  case q₁ =>
    simp only [whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom]
    erw [Bicategory.whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id]
    change ((tensorComp _ _ _ _).hom ≫
        tensorHom₂ _ ((tensorComp _ _ _ _).hom ≫ tensorHom₂ _ _ ≫ (tensorComp _ _ _ _).inv)) ≫ _ =
      (((tensorComp _ _ _ _).hom ≫ tensorHom₂ (𝟙 _) _) ≫ tensorHom₂ _ _) ≫
        tensorHom₂ (𝟙 _) _ ≫ (tensorComp _ _ _ _).inv
    simp only [Category.assoc]
    rw [← reassoc_of% HomFunctor.tensorHom₂_comp, ← reassoc_of% HomFunctor.tensorHom₂_comp,
        Category.id_comp,
      Category.comp_id]
    simp only [Category.assoc]
    rfl
  case p₃ =>
    have h := interchange_tensorPath (f.eval obj hom) ((R.layers g m).eval obj layerHom)
      ((y'.liftLayers q).eval obj layerHom) ((y.liftLayers q).eval obj layerHom)
      ((R.layers g m').eval obj layerHom) (exchange (R.square g m) (R.square g m') q).hom
    have hI : ∀ {a a' b b' : B} {p p' : a ⟶ a'} {s s' : b ⟶ b'} (η : p ≅ p') (θ : s ≅ s'),
        (tensorIso η θ).hom = tensorHom₂ η.hom θ.hom ∧
          (tensorIso η θ).inv = tensorHom₂ η.inv θ.inv := fun _ _ => ⟨rfl, rfl⟩
    have hE : tensorHom₂ (𝟙 (𝟙 (x'.eval obj)))
          ((R.layers g m).evalAppend obj layerHom (y'.liftLayers q)).inv ≫
        tensorHom₂ (𝟙 (𝟙 (x'.eval obj))) E.hom ≫
        tensorHom₂ (𝟙 (𝟙 (x'.eval obj)))
          ((y.liftLayers q).evalAppend obj layerHom (R.layers g m')).hom =
        tensorHom₂ (𝟙 (𝟙 (x'.eval obj))) (exchange (R.square g m) (R.square g m') q).hom := by
      simp [E, ← HomFunctor.tensorHom₂_comp]
    simp only [whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, Iso.trans_inv, eqToIso_refl,
      Iso.refl_hom, Iso.refl_inv, Iso.symm_inv, hI, id_whiskerRight, Bicategory.whiskerLeft_id,
      Category.id_comp, Category.comp_id, Category.assoc] at h ⊢
    refine h.trans ?_
    rw [← hE]
    simp only [Category.assoc]
    rfl
  case q₃ => simp [E, Word.liftIso_hom]

/-- A tensor product of sliding sentences slides. -/
theorem Slides.tensor (h : IsLayerCongruence (obj := obj) (hom := layerHom) P)
    {x x' y y' : Word O} {f : Sentence H x x'} {g : Sentence H y y'} (hf : R.Slides P f)
    (hg : R.Slides P g) : R.Slides P (.tensor f g) := by
  intro m m' q
  have hM := h.trans (h.eqToIso (x'.liftLayers_append (R.layers g m) (y'.liftLayers q)).symm)
    (h.trans (x'.liftIso_mem h (hg q))
      (h.eqToIso (x'.liftLayers_append (y.liftLayers q) (R.layers g m'))))
  have hq := h.trans (h.eqToIso (Layers.append_assoc (R.layers f (y.flatten m))
      (x'.liftLayers (R.layers g m)) (x'.liftLayers (y'.liftLayers q))))
    (h.trans (h.prependPath (R.layers f (y.flatten m)) hM)
      (h.trans (h.eqToIso (Layers.append_assoc (R.layers f (y.flatten m))
          (x'.liftLayers (y.liftLayers q)) (x'.liftLayers (R.layers g m'))).symm)
        (h.trans (h.append (x'.liftLayers (R.layers g m')) (hf (y.liftLayers q)))
          (h.eqToIso (Layers.append_assoc (x.liftLayers (y.liftLayers q))
            (R.layers f (y.flatten m')) (x'.liftLayers (R.layers g m')))))))
  refine (congrArg (fun i => P (p := (R.layers (.tensor f g) m).append
      ((Word.tensor x' y').liftLayers q))
    (q := ((Word.tensor x y).liftLayers q).append (R.layers (.tensor f g) m')) i)
    (Iso.ext ?_)).mpr hq
  have h₁ := Layers.evalAppend_assoc (obj := obj) (hom := layerHom) (R.layers f (y.flatten m))
    (x'.liftLayers (R.layers g m)) (x'.liftLayers (y'.liftLayers q))
  have h₂ := Layers.evalAppend_assoc (obj := obj) (hom := layerHom) (R.layers f (y.flatten m))
    (x'.liftLayers (y.liftLayers q)) (x'.liftLayers (R.layers g m'))
  have h₃ := Layers.evalAppend_assoc (obj := obj) (hom := layerHom)
    (x.liftLayers (y.liftLayers q)) (R.layers f (y.flatten m')) (x'.liftLayers (R.layers g m'))
  rw [← cancel_mono (whiskerLeftIso _ (Layers.evalAppend obj layerHom _ _)).inv] at h₁ h₃
  rw [← cancel_mono (Layers.evalAppend obj layerHom _ _).inv] at h₁ h₃
  simp only [whiskerLeftIso_inv, Category.assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id,
    Category.comp_id] at h₁ h₃
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, eqToIso.hom, Iso.symm_hom,
    exchange_tensor, comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
  have h₂' : eqToHom (congrArg (Layers.eval obj layerHom)
        (Layers.append_assoc (R.layers f (y.flatten m)) (x'.liftLayers (y.liftLayers q))
          (x'.liftLayers (R.layers g m'))).symm) ≫
        (Layers.evalAppend obj layerHom ((R.layers f (y.flatten m)).append
            (x'.liftLayers (y.liftLayers q))) (x'.liftLayers (R.layers g m'))).hom ≫
          (Layers.evalAppend obj layerHom (R.layers f (y.flatten m))
            (x'.liftLayers (y.liftLayers q))).hom ▷ _ =
      (Layers.evalAppend obj layerHom (R.layers f (y.flatten m)) _).hom ≫
        _ ◁ (Layers.evalAppend obj layerHom (x'.liftLayers (y.liftLayers q))
          (x'.liftLayers (R.layers g m'))).hom ≫ (α_ _ _ _).inv := by
    rw [← cancel_mono (α_ _ _ _).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← h₂, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [h₁, h₃, reassoc_of% h₂']
  simp

end SymmetricMonoidalComputad.LayerReading

end Canon
