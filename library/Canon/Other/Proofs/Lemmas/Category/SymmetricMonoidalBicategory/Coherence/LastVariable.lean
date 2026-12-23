import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.FurtherFactor.OneVariable
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.StructureSlides
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.IdentityHomomorphism

/-!
# The associator square and the pentagonator in the last variable

The associator square in the third variable respects composites, and the pentagonator is natural in
its fourth variable, with the comparisons of identities taken out.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategory HomFunctor

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {c c' c'' c₃ : M}

/-- The associator square in the third variable as a change of sides. -/
theorem associatorNatThird_eq (a b : M) {c c' : M} (h : c ⟶ c') :
    (associatorNatThird a b h : BicatSquare (associator a b c).hom (associator a b c').hom _ _) =
      BicatSquare.changeSides (tensorIso (tensorId a b) (Iso.refl h)) (Iso.refl _)
        (associatorNat (𝟙 a) (𝟙 b) h) := by
  ext; simp

/-- The associator square in the third variable respects composites. -/
theorem associatorNatThird_comp (a b : M) (g : c ⟶ c') (h : c' ⟶ c'') :
    (compTensorLeft (tensorObj a b) g h).hom ▷ (associator a b c'').hom ≫
        (associatorNatThird a b (g ≫ h)).hom =
      𝟙 _ ⊗≫ tensorHom (𝟙 (tensorObj a b)) g ◁ (associatorNatThird a b h).hom ⊗≫
        (associatorNatThird a b g).hom ▷ tensorHom (𝟙 a) (tensorHom (𝟙 b) h) ⊗≫
        (associator a b c).hom ◁ ((compTensorLeft a (tensorHom (𝟙 b) g) (tensorHom (𝟙 b) h)).hom ≫
          tensorHom₂ (𝟙 (𝟙 a)) (compTensorLeft b g h).hom) := by
  have h₁ := BicatSquare.isNatural_changeSides
    ((associatorNat (𝟙 a) (𝟙 b) g).comp (associatorNat (𝟙 a) (𝟙 b) h))
    (tensorComp (tensorHom (𝟙 a) (𝟙 b)) g (tensorHom (𝟙 a) (𝟙 b)) h ≪≫
      tensorIso (tensorComp (𝟙 a) (𝟙 b) (𝟙 a) (𝟙 b)) (Iso.refl _))
    (tensorComp (𝟙 a) (tensorHom (𝟙 b) g) (𝟙 a) (tensorHom (𝟙 b) h) ≪≫
      tensorIso (Iso.refl _) (tensorComp (𝟙 b) g (𝟙 b) h))
  rw [← isTransformation.associatorNat_comp'] at h₁
  have h₂ : BicatSquare.IsNatural _ _ _ _ :=
    isTransformation.associatorNat_natural (λ_ (𝟙 a)).hom (λ_ (𝟙 b)).hom (𝟙 (g ≫ h))
  have key : BicatSquare.IsNatural (u := (associator a b c).hom) (v := (associator a b c'').hom)
      (BicatSquare.comp (u := (associator a b c).hom) (v := (associator a b c').hom)
        (w := (associator a b c'').hom) (associatorNatThird a b g) (associatorNatThird a b h))
      (associatorNatThird a b (g ≫ h))
      (compTensorLeft (tensorObj a b) g h).hom
      ((compTensorLeft a (tensorHom (𝟙 b) g) (tensorHom (𝟙 b) h)).hom ≫
        tensorHom₂ (𝟙 (𝟙 a)) (compTensorLeft b g h).hom) := by
    rw [associatorNatThird_eq, associatorNatThird_eq, associatorNatThird_eq a b (g ≫ h),
      BicatSquare.comp_changeSides_left, BicatSquare.comp_changeSides_right,
      BicatSquare.changeSides_changeSides]
    refine BicatSquare.IsNatural.changeSides (h₁.trans h₂) ?_ ?_
    · simp
      rw [whisker_exchange_assoc]
      erw [reassoc_of% (tensorComp_natural (tensorId a b).hom (𝟙 g) (tensorId a b).hom (𝟙 h)),
        ← tensorHom₂_comp, ← tensorHom₂_comp, ← tensorHom₂_comp]
      congr 2
      · have e := tensorComp_id a b
        have e' := congrArg Iso.hom e
        simp only [Iso.trans_hom, whiskerRightIso_hom] at e'
        simp only [← unitors_equal, Category.assoc]
        erw [reassoc_of% e']
        rw [leftUnitor_naturality]
      · simp
    · simp
      erw [← tensorHom₂_comp, ← tensorHom₂_comp]
      simp
  simp only [BicatSquare.IsNatural] at key
  rw [key]
  simp only [BicatSquare.comp, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The inverse associator square in the third variable respects composites. -/
theorem associatorNatThird_inv_comp (a b : M) (g : c ⟶ c') (h : c' ⟶ c'') :
    (associatorNatThird a b (g ≫ h)).inv ≫
        (compTensorLeft (tensorObj a b) g h).inv ▷ (associator a b c'').hom =
      𝟙 _ ⊗≫ (associator a b c).hom ◁ (tensorHom₂ (𝟙 (𝟙 a)) (compTensorLeft b g h).inv ≫
          (compTensorLeft a (tensorHom (𝟙 b) g) (tensorHom (𝟙 b) h)).inv) ⊗≫
        (associatorNatThird a b g).inv ▷ tensorHom (𝟙 a) (tensorHom (𝟙 b) h) ⊗≫
        tensorHom (𝟙 (tensorObj a b)) g ◁ (associatorNatThird a b h).inv ⊗≫ 𝟙 _ := by
  have e : whiskerRightIso (compTensorLeft (tensorObj a b) g h) (associator a b c'').hom ≪≫
      associatorNatThird a b (g ≫ h) =
    α_ _ _ _ ≪≫ whiskerLeftIso _ (associatorNatThird a b h) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (associatorNatThird a b g) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (compTensorLeft a (tensorHom (𝟙 b) g) (tensorHom (𝟙 b) h) ≪≫
        tensorIso (Iso.refl (𝟙 a)) (compTensorLeft b g h)) := by
    ext
    refine (associatorNatThird_comp a b g h).trans ?_
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
    bicategory
  refine (congrArg Iso.inv e).trans ?_
  simp only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv]
  bicategory

/-- The inverse associator square in the third variable respects composites of three. -/
theorem associatorNatThird_inv_comp₃ (a b : M) (f : c ⟶ c') (g : c' ⟶ c'') (h : c'' ⟶ c₃) :
    (associatorNatThird a b (f ≫ g ≫ h)).inv ≫
        (comp₃TensorLeft (tensorObj a b) f g h).inv ▷ (associator a b c₃).hom =
      𝟙 _ ⊗≫ (associator a b c).hom ◁ (tensorHom₂ (𝟙 (𝟙 a)) (comp₃TensorLeft b f g h).inv ≫
          (comp₃TensorLeft a (tensorHom (𝟙 b) f) (tensorHom (𝟙 b) g) (tensorHom (𝟙 b) h)).inv) ⊗≫
        (associatorNatThird a b f).inv ▷
          (tensorHom (𝟙 a) (tensorHom (𝟙 b) g) ≫ tensorHom (𝟙 a) (tensorHom (𝟙 b) h)) ⊗≫
        tensorHom (𝟙 (tensorObj a b)) f ◁ (associatorNatThird a b g).inv ▷
          tensorHom (𝟙 a) (tensorHom (𝟙 b) h) ⊗≫
        tensorHom (𝟙 (tensorObj a b)) f ◁ tensorHom (𝟙 (tensorObj a b)) g ◁
          (associatorNatThird a b h).inv ⊗≫ 𝟙 _ := by
  have e₁ := associatorNatThird_inv_comp a b f (g ≫ h)
  have e₂ := associatorNatThird_inv_comp a b g h
  have e₃ : (compTensorLeft a (tensorHom (𝟙 b) f) (tensorHom (𝟙 b) (g ≫ h))).inv ≫
        tensorHom (𝟙 a) (tensorHom (𝟙 b) f) ◁
          tensorHom₂ (𝟙 (𝟙 a)) (compTensorLeft b g h).inv =
      tensorHom₂ (𝟙 (𝟙 a)) (tensorHom (𝟙 b) f ◁ (compTensorLeft b g h).inv) ≫
        (compTensorLeft a (tensorHom (𝟙 b) f)
          (tensorHom (𝟙 b) g ≫ tensorHom (𝟙 b) h)).inv := by
    let F := SymmetricMonoidalHomomorphism.leftTensoring a
    have key : ∀ {x y z : M} (p : x ⟶ y) {q q' : y ⟶ z} (θ : q ⟶ q'),
        (F.mapComp p q).hom ≫ F.map p ◁ F.map₂ θ = F.map₂ (p ◁ θ) ≫ (F.mapComp p q').hom :=
      fun p {_ _} θ => by simp [F.map₂_whisker_left]
    rw [SymmetricMonoidalHomomorphism.compTensorLeft_eq a,
      SymmetricMonoidalHomomorphism.compTensorLeft_eq a]
    exact key _ _
  calc
    _ = ((associatorNatThird a b (f ≫ g ≫ h)).inv ≫
          (compTensorLeft (tensorObj a b) f (g ≫ h)).inv ▷ (associator a b c₃).hom) ⊗≫
        tensorHom (𝟙 (tensorObj a b)) f ◁
          (compTensorLeft (tensorObj a b) g h).inv ▷ (associator a b c₃).hom ⊗≫ 𝟙 _ := by
      simp only [comp₃TensorLeft, whiskerLeftIso_inv, associatorNatThird, compTensorLeft,
        tensorComp, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv]
      bicategory
    _ = 𝟙 _ ⊗≫ (associator a b c).hom ◁ (tensorHom₂ (𝟙 (𝟙 a)) (compTensorLeft b f (g ≫ h)).inv ≫
          (compTensorLeft a (tensorHom (𝟙 b) f) (tensorHom (𝟙 b) (g ≫ h))).inv) ⊗≫
        (associatorNatThird a b f).inv ▷ tensorHom (𝟙 a) (tensorHom (𝟙 b) (g ≫ h)) ⊗≫
        tensorHom (𝟙 (tensorObj a b)) f ◁ ((associatorNatThird a b (g ≫ h)).inv ≫
          (compTensorLeft (tensorObj a b) g h).inv ▷ (associator a b c₃).hom) ⊗≫ 𝟙 _ := by
      rw [e₁]
      simp only [associatorNatThird, compTensorLeft, tensorComp, Iso.trans_inv, Iso.symm_inv,
        whiskerRightIso_inv]
      bicategory
    _ = 𝟙 _ ⊗≫ (associator a b c).hom ◁ (tensorHom₂ (𝟙 (𝟙 a)) (compTensorLeft b f (g ≫ h)).inv ≫
          (compTensorLeft a (tensorHom (𝟙 b) f) (tensorHom (𝟙 b) (g ≫ h))).inv) ⊗≫
        ((associatorNatThird a b f).inv ▷ tensorHom (𝟙 a) (tensorHom (𝟙 b) (g ≫ h)) ≫
          (tensorHom (𝟙 (tensorObj a b)) f ≫ (associator a b c').hom) ◁
            tensorHom₂ (𝟙 (𝟙 a)) (compTensorLeft b g h).inv) ⊗≫
        tensorHom (𝟙 (tensorObj a b)) f ◁ (associator a b c').hom ◁
          (compTensorLeft a (tensorHom (𝟙 b) g) (tensorHom (𝟙 b) h)).inv ⊗≫
        tensorHom (𝟙 (tensorObj a b)) f ◁ (associatorNatThird a b g).inv ▷
          tensorHom (𝟙 a) (tensorHom (𝟙 b) h) ⊗≫
        tensorHom (𝟙 (tensorObj a b)) f ◁ tensorHom (𝟙 (tensorObj a b)) g ◁
          (associatorNatThird a b h).inv ⊗≫ 𝟙 _ := by
      rw [e₂]
      simp only [associatorNatThird, compTensorLeft, tensorComp, Iso.trans_inv, Iso.symm_inv,
        whiskerRightIso_inv]
      bicategory
    _ = 𝟙 _ ⊗≫ (associator a b c).hom ◁ (tensorHom₂ (𝟙 (𝟙 a)) (compTensorLeft b f (g ≫ h)).inv ≫
          (compTensorLeft a (tensorHom (𝟙 b) f) (tensorHom (𝟙 b) (g ≫ h))).inv ≫
          tensorHom (𝟙 a) (tensorHom (𝟙 b) f) ◁
            tensorHom₂ (𝟙 (𝟙 a)) (compTensorLeft b g h).inv) ⊗≫
        ((associatorNatThird a b f).inv ▷
            (tensorHom (𝟙 a) (tensorHom (𝟙 b) g ≫ tensorHom (𝟙 b) h)) ≫
          (tensorHom (𝟙 (tensorObj a b)) f ≫ (associator a b c').hom) ◁
            (compTensorLeft a (tensorHom (𝟙 b) g) (tensorHom (𝟙 b) h)).inv) ⊗≫
        tensorHom (𝟙 (tensorObj a b)) f ◁ (associatorNatThird a b g).inv ▷
          tensorHom (𝟙 a) (tensorHom (𝟙 b) h) ⊗≫
        tensorHom (𝟙 (tensorObj a b)) f ◁ tensorHom (𝟙 (tensorObj a b)) g ◁
          (associatorNatThird a b h).inv ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      simp only [associatorNatThird, compTensorLeft, tensorComp, Iso.trans_inv, Iso.symm_inv,
        whiskerRightIso_inv]
      bicategory
    _ = _ := by
      rw [e₃, ← whisker_exchange]
      simp only [comp₃TensorLeft, Iso.trans_inv, whiskerLeftIso_inv]
      erw [← reassoc_of% (tensorHom₂_comp (B := M))]
      rw [Category.id_comp]
      simp only [tensorComp, Iso.symm_inv, whiskerRightIso_inv]
      bicategory

/-- The pentagonator is natural in a 1-morphism in its last variable, with comparisons of
identities taken out. -/
theorem pentagonator_natural_last (a b c : M) {d d' : M} (k : d ⟶ d') :
    BicatSquare.IsCompatible
      (BicatSquare.paste (interchange (associator a b c).hom k).symm
        (BicatSquare.paste (associatorNatThird a (tensorObj b c) k)
          (BicatSquare.tensor (u' := (associator b c d).hom) (v' := (associator b c d').hom)
            (BicatSquare.id (𝟙 a)) (associatorNatThird b c k))))
      (BicatSquare.paste (u := (associator (tensorObj a b) c d).hom)
          (v := (associator (tensorObj a b) c d').hom)
        (associatorNatThird (tensorObj a b) c k) (associatorNatThird a b (tensorHom (𝟙 c) k)))
      (pentagonator a b c d) (pentagonator a b c d') := by
  let B := tensorIso (tensorId a b) (Iso.refl (tensorHom (𝟙 c) k))
  let C₀ := tensorIso (tensorId a b) (Iso.refl (𝟙 c)) ≪≫ tensorId (tensorObj a b) c
  let C := tensorIso C₀ (Iso.refl k)
  let E₀ := tensorIso (Iso.refl (𝟙 a)) (tensorId b c) ≪≫ tensorId a (tensorObj b c)
  let C₂ := tensorIso E₀ (Iso.refl k)
  let D := tensorIso (Iso.refl (𝟙 a)) (tensorIso (tensorId b c) (Iso.refl k))
  have h := (isModification.pentagonator_natural (𝟙 a) (𝟙 b) (𝟙 c) k).changeSides C (Iso.refl _)
  have e₁ : BicatSquare.changeSides C B (associatorNat (tensorHom (𝟙 a) (𝟙 b)) (𝟙 c) k) =
      (associatorNatThird (tensorObj a b) c k :
        BicatSquare (associator (tensorObj a b) c d).hom (associator (tensorObj a b) c d').hom
          _ _) := by
    have h₀ : BicatSquare.IsNatural _ _ _ _ := isTransformation.associatorNat_natural
      (tensorId a b).hom (𝟙 (𝟙 c)) (𝟙 k)
    have hC : C = tensorIso (tensorIso (tensorId a b) (Iso.refl (𝟙 c))) (Iso.refl k) ≪≫
        tensorIso (tensorId (tensorObj a b) c) (Iso.refl k) := by
      ext; simp [C, C₀]; erw [← tensorHom₂_comp]; simp
    rw [associatorNatThird_eq, hC, ← Iso.trans_refl B,
      ← BicatSquare.changeSides_changeSides,
      show BicatSquare.changeSides (tensorIso (tensorIso (tensorId a b) (Iso.refl (𝟙 c)))
          (Iso.refl k)) B (associatorNat (tensorHom (𝟙 a) (𝟙 b)) (𝟙 c) k) =
        associatorNat (𝟙 (tensorObj a b)) (𝟙 c) k from
        BicatSquare.IsNatural.changeSides_eq (by simpa [B, tensorHom₂_id] using h₀)]
  have e₂ : BicatSquare.changeSides C₂ D (associatorNat (𝟙 a) (tensorHom (𝟙 b) (𝟙 c)) k) =
      (associatorNatThird a (tensorObj b c) k :
        BicatSquare (associator a (tensorObj b c) d).hom (associator a (tensorObj b c) d').hom
          _ _) := by
    have h₀ : BicatSquare.IsNatural _ _ _ _ := isTransformation.associatorNat_natural
      (𝟙 (𝟙 a)) (tensorId b c).hom (𝟙 k)
    have hC : C₂ = tensorIso (tensorIso (Iso.refl (𝟙 a)) (tensorId b c)) (Iso.refl k) ≪≫
        tensorIso (tensorId a (tensorObj b c)) (Iso.refl k) := by
      ext; simp [C₂, E₀]; erw [← tensorHom₂_comp]; simp
    rw [associatorNatThird_eq, hC, ← Iso.trans_refl D,
      ← BicatSquare.changeSides_changeSides,
      show BicatSquare.changeSides (tensorIso (tensorIso (Iso.refl (𝟙 a)) (tensorId b c))
          (Iso.refl k)) D (associatorNat (𝟙 a) (tensorHom (𝟙 b) (𝟙 c)) k) =
        associatorNat (𝟙 a) (𝟙 (tensorObj b c)) k from
        BicatSquare.IsNatural.changeSides_eq (by simpa [D, tensorHom₂_id] using h₀)]
  have e₃ : BicatSquare.changeSides C C₂
      (BicatSquare.tensor (associatorNat (𝟙 a) (𝟙 b) (𝟙 c)) (BicatSquare.id k)) =
      (interchange (associator a b c).hom k).symm := by
    rw [← BicatSquare.tensor_idSides_id, isTransformation.associatorNat_id',
      ← BicatSquare.changeSides_refl (BicatSquare.id k), ← BicatSquare.tensor_changeSides]
    simp only [C₀, E₀, BicatSquare.changeSides_changeSides, Iso.symm_self_id,
      BicatSquare.changeSides_refl]
  have e₄ : BicatSquare.changeSides D (Iso.refl _)
      (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (associatorNat (𝟙 b) (𝟙 c) k)) =
      BicatSquare.tensor (u' := (associator b c d).hom) (v' := (associator b c d').hom)
        (BicatSquare.id (𝟙 a)) (associatorNatThird b c k) := by
    rw [associatorNatThird_eq, ← BicatSquare.changeSides_refl (BicatSquare.id (𝟙 a)),
      BicatSquare.tensor_changeSides, tensorIso_refl, BicatSquare.changeSides_refl]
  rw [← BicatSquare.paste_changeSides C B (Iso.refl _), e₁, ← associatorNatThird_eq,
    ← BicatSquare.paste_changeSides C C₂ (Iso.refl _), e₃,
    ← BicatSquare.paste_changeSides C₂ D (Iso.refl _), e₂, e₄] at h
  exact h

/-- Naturality of the pentagonator in its last variable as an equation of pastings. -/
theorem pentagonator_natural_last' (a b c : M) {d d' : M} (k : d ⟶ d') :
    𝟙 (tensorHom (associator a b c).hom (𝟙 d) ≫ (associator a (tensorObj b c) d).hom ≫
          tensorHom (𝟙 a) (associator b c d).hom ≫
          tensorHom (𝟙 a) (tensorHom (𝟙 b) (tensorHom (𝟙 c) k))) ⊗≫
      tensorHom (associator a b c).hom (𝟙 d) ◁ (associator a (tensorObj b c) d).hom ◁
        ((compTensorLeft a (associator b c d).hom (tensorHom (𝟙 b) (tensorHom (𝟙 c) k))).hom ≫
          tensorHom₂ (𝟙 (𝟙 a)) (associatorNatThird b c k).inv ≫
          (compTensorLeft a (tensorHom (𝟙 (tensorObj b c)) k) (associator b c d').hom).inv) ⊗≫
      tensorHom (associator a b c).hom (𝟙 d) ◁ (associatorNatThird a (tensorObj b c) k).inv ▷
        tensorHom (𝟙 a) (associator b c d').hom ⊗≫
      (interchange (associator a b c).hom k).hom ▷
        ((associator a (tensorObj b c) d').hom ≫ tensorHom (𝟙 a) (associator b c d').hom) ⊗≫
      tensorHom (𝟙 (tensorObj (tensorObj a b) c)) k ◁ (pentagonator a b c d').hom ⊗≫
      𝟙 (tensorHom (𝟙 (tensorObj (tensorObj a b) c)) k ≫
        (associator (tensorObj a b) c d').hom ≫ (associator a b (tensorObj c d')).hom) =
    𝟙 _ ⊗≫ (pentagonator a b c d).hom ▷ tensorHom (𝟙 a) (tensorHom (𝟙 b) (tensorHom (𝟙 c) k)) ⊗≫
      (associator (tensorObj a b) c d).hom ◁ (associatorNatThird a b (tensorHom (𝟙 c) k)).inv ⊗≫
      (associatorNatThird (tensorObj a b) c k).inv ▷ (associator a b (tensorObj c d')).hom ⊗≫
      𝟙 _ := by
  have hX : (BicatSquare.tensor (u' := (associator b c d).hom) (v' := (associator b c d').hom)
      (BicatSquare.id (𝟙 a)) (associatorNatThird b c k)).inv =
      (compTensorLeft a (associator b c d).hom (tensorHom (𝟙 b) (tensorHom (𝟙 c) k))).hom ≫
        tensorHom₂ (𝟙 (𝟙 a)) (associatorNatThird b c k).inv ≫
        (compTensorLeft a (tensorHom (𝟙 (tensorObj b c)) k) (associator b c d').hom).inv := by
    simp
    erw [← reassoc_of% (tensorHom₂_comp (B := M)), ← reassoc_of% (tensorHom₂_comp (B := M))]
    simp
  have h := pentagonator_natural_last a b c k
  simp only [BicatSquare.IsCompatible] at h
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv] at h
  rw [← hX]
  generalize associatorNatThird a (tensorObj b c) k = N₁ at h ⊢
  generalize associatorNatThird (tensorObj a b) c k = N₂ at h ⊢
  generalize associatorNatThird a b (tensorHom (𝟙 c) k) = N₃ at h ⊢
  generalize interchange (associator a b c).hom k = I at h ⊢
  generalize BicatSquare.tensor (u' := (associator b c d).hom) (v' := (associator b c d').hom)
    (BicatSquare.id (𝟙 a)) (associatorNatThird b c k) = X at h ⊢
  calc _ = 𝟙 _ ⊗≫ ((BicatSquare.paste I.symm (BicatSquare.paste N₁ X)).inv ≫
        tensorHom (𝟙 (tensorObj (tensorObj a b) c)) k ◁ (pentagonator a b c d').hom) ⊗≫ 𝟙 _ := by
        dsimp [whiskerLeftIso, whiskerRightIso]
        bicategory
    _ = _ := by
        rw [h]
        dsimp [whiskerLeftIso, whiskerRightIso]
        bicategory

end Canon.SymmetricMonoidalBicategoryData
