import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ElbowExchange
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ExchangeNatural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.TensorFunctor

/-!
# Naturality of the interchange of a head elbow

The squares by which the removal or the insertion of a pair at the head commutes with what follows
are natural in 2-cells.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategory

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a b c c' : M}

/-- The interchange of a removed pair is natural in 2-cells. -/
theorem evHeadNat_natural (e : tensorObj a b ⟶ unit) {h h₁ : c ⟶ c'} (ζ : h ⟶ h₁) :
    BicatSquare.IsNatural (evHeadNat e h) (evHeadNat e h₁)
      (tensorHom₂ (𝟙 (𝟙 a)) (tensorHom₂ (𝟙 (𝟙 b)) ζ)) ζ := by
  have he : BicatSquare.IsNatural
      (whiskerRightIso (tensorId a b) e ≪≫ λ_ e ≪≫ (ρ_ e).symm : BicatSquare e e _ (𝟙 unit))
      (whiskerRightIso (tensorId a b) e ≪≫ λ_ e ≪≫ (ρ_ e).symm : BicatSquare e e _ (𝟙 unit))
      (tensorHom₂ (𝟙 (𝟙 a)) (𝟙 (𝟙 b))) (𝟙 (𝟙 unit)) := by
    rw [HomFunctor.tensorHom₂_id]
    exact BicatSquare.isNatural_refl _
  exact (associatorInvNat_natural (𝟙 (𝟙 a)) (𝟙 (𝟙 b)) ζ).paste
    ((he.tensor (BicatSquare.isNatural_id ζ)).paste (isTransformation.leftUnitorNat_natural ζ))

/-- The interchange of an inserted pair is natural in 2-cells. -/
theorem coevHeadNat_natural (e : unit ⟶ tensorObj a b) {h h₁ : c ⟶ c'} (ζ : h ⟶ h₁) :
    BicatSquare.IsNatural (coevHeadNat e h) (coevHeadNat e h₁)
      ζ (tensorHom₂ (𝟙 (𝟙 a)) (tensorHom₂ (𝟙 (𝟙 b)) ζ)) := by
  have he : BicatSquare.IsNatural
      (λ_ e ≪≫ (ρ_ e).symm ≪≫ whiskerLeftIso e (tensorId a b).symm : BicatSquare e e (𝟙 unit) _)
      (λ_ e ≪≫ (ρ_ e).symm ≪≫ whiskerLeftIso e (tensorId a b).symm : BicatSquare e e (𝟙 unit) _)
      (𝟙 (𝟙 unit)) (tensorHom₂ (𝟙 (𝟙 a)) (𝟙 (𝟙 b))) := by
    rw [HomFunctor.tensorHom₂_id]
    exact BicatSquare.isNatural_refl _
  have hl : BicatSquare.IsNatural (leftUnitorNat h).mate (leftUnitorNat h₁).mate ζ
      (tensorHom₂ (𝟙 (𝟙 unit)) ζ) :=
    BicatSquare.mate_natural _ _ _ _ (isTransformation.leftUnitorNat_natural ζ)
  exact hl.paste ((he.tensor (BicatSquare.isNatural_id ζ)).paste
    (isTransformation.associatorNat_natural (𝟙 (𝟙 a)) (𝟙 (𝟙 b)) ζ))

/-- The square of two identities on a 1-morphism to the unit composed with itself. -/
theorem evSquare_comp (e : tensorObj a b ⟶ unit) :
    (whiskerRightIso (tensorId a b) e ≪≫ λ_ e ≪≫ (ρ_ e).symm :
        BicatSquare e e (tensorHom (𝟙 a) (𝟙 b)) (𝟙 (unit : M))) =
      BicatSquare.changeSides
        (tensorComp (𝟙 a) (𝟙 b) (𝟙 a) (𝟙 b) ≪≫ tensorIso (λ_ (𝟙 a)) (λ_ (𝟙 b))) (λ_ (𝟙 unit))
        (BicatSquare.comp (whiskerRightIso (tensorId a b) e ≪≫ λ_ e ≪≫ (ρ_ e).symm)
          (whiskerRightIso (tensorId a b) e ≪≫ λ_ e ≪≫ (ρ_ e).symm)) := by
  refine BicatSquare.eq_changeSides ?_
  have hl : tensor.map₂ ((ρ_ (𝟙 a)).hom ×ₘ (ρ_ (𝟙 b)).hom) =
      (tensor.mapComp (𝟙 a ×ₘ 𝟙 b) (𝟙 a ×ₘ 𝟙 b)).hom ≫
        (tensor.mapId (a, b)).hom ▷ (tensorHom (𝟙 a) (𝟙 b)) ≫ (λ_ _).hom := by
    rw [← unitors_equal, ← unitors_equal]
    exact tensor.map₂_left_unitor (𝟙 a ×ₘ 𝟙 b)
  simp [tensorIso, tensorComp, tensorId, whiskerLeftIso, whiskerRightIso, BicatSquare.comp, hl]
  rw [← whiskerLeft_comp_assoc, whisker_exchange_assoc]
  simp

/-- The interchange of a removed pair with a composite is the composite of the interchanges. -/
theorem evHeadNat_comp (e : tensorObj a b ⟶ unit) {c'' : M} (h : c ⟶ c') (h' : c' ⟶ c'') :
    evHeadNat e (h ≫ h') =
      BicatSquare.changeSides
        (tensorComp (𝟙 a) (tensorHom (𝟙 b) h) (𝟙 a) (tensorHom (𝟙 b) h') ≪≫
          tensorIso (λ_ (𝟙 a)) (compTensorLeft b h h'))
        (Iso.refl _) ((evHeadNat e h).comp (evHeadNat e h')) := by
  have hT := isTransformation (B := M)
  have ht : ∀ {x x' y y' : M} {f f' f'' : x ⟶ x'} {g g' g'' : y ⟶ y'} (p : f ≅ f') (p' : f' ≅ f'')
      (q : g ≅ g') (q' : g' ≅ g''),
      tensorIso (p ≪≫ p') (q ≪≫ q') = tensorIso p q ≪≫ tensorIso p' q' := fun p p' q q' => by
    ext
    exact HomFunctor.tensorHom₂_comp _ _ _ _
  have e₁ : associatorInvNat (𝟙 a) (𝟙 b) (h ≫ h') =
      BicatSquare.changeSides
        (tensorComp (𝟙 a) (tensorHom (𝟙 b) h) (𝟙 a) (tensorHom (𝟙 b) h') ≪≫
          tensorIso (λ_ (𝟙 a)) (compTensorLeft b h h'))
        (tensorComp (tensorHom (𝟙 a) (𝟙 b)) h (tensorHom (𝟙 a) (𝟙 b)) h' ≪≫
          tensorIso (tensorComp (𝟙 a) (𝟙 b) (𝟙 a) (𝟙 b) ≪≫ tensorIso (λ_ (𝟙 a)) (λ_ (𝟙 b)))
            (Iso.refl _))
        ((associatorInvNat (𝟙 a) (𝟙 b) h).comp (associatorInvNat (𝟙 a) (𝟙 b) h')) := by
    have e₀ : associatorInvNat (𝟙 a) (𝟙 b) (h ≫ h') =
        BicatSquare.changeSides (tensorIso (λ_ (𝟙 a)) (tensorIso (λ_ (𝟙 b)) (Iso.refl _)))
          (tensorIso (tensorIso (λ_ (𝟙 a)) (λ_ (𝟙 b))) (Iso.refl _))
          (associatorInvNat (𝟙 a ≫ 𝟙 a) (𝟙 b ≫ 𝟙 b) (h ≫ h')) :=
      BicatSquare.eq_changeSides
        (associatorInvNat_natural (λ_ (𝟙 a)).hom (λ_ (𝟙 b)).hom (𝟙 (h ≫ h')))
    rw [e₀]
    simp only [associatorInvNat]
    rw [hT.associatorNat_comp' (𝟙 a) (𝟙 a) (𝟙 b) (𝟙 b) h h', BicatSquare.mate_changeSides,
      BicatSquare.mate_comp, BicatSquare.changeSides_changeSides, Iso.trans_assoc, Iso.trans_assoc,
      ← ht, ← ht, Iso.refl_trans, Iso.trans_refl]
  have e₂ : BicatSquare.tensor
      (whiskerRightIso (tensorId a b) e ≪≫ λ_ e ≪≫ (ρ_ e).symm : BicatSquare e e _ (𝟙 unit))
      (BicatSquare.id (h ≫ h')) =
      BicatSquare.changeSides
        (tensorComp (tensorHom (𝟙 a) (𝟙 b)) h (tensorHom (𝟙 a) (𝟙 b)) h' ≪≫
          tensorIso (tensorComp (𝟙 a) (𝟙 b) (𝟙 a) (𝟙 b) ≪≫ tensorIso (λ_ (𝟙 a)) (λ_ (𝟙 b)))
            (Iso.refl _))
        (compTensorLeft unit h h')
        ((BicatSquare.tensor
            (whiskerRightIso (tensorId a b) e ≪≫ λ_ e ≪≫ (ρ_ e).symm : BicatSquare e e _ (𝟙 unit))
            (BicatSquare.id h)).comp
          (BicatSquare.tensor
            (whiskerRightIso (tensorId a b) e ≪≫ λ_ e ≪≫ (ρ_ e).symm : BicatSquare e e _ (𝟙 unit))
            (BicatSquare.id h'))) := by
    conv_lhs => rw [evSquare_comp e]
    rw [← BicatSquare.id_comp h h',
      ← BicatSquare.changeSides_refl (BicatSquare.comp (BicatSquare.id h) (BicatSquare.id h')),
      BicatSquare.tensor_changeSides, BicatSquare.tensor_comp,
      BicatSquare.changeSides_changeSides]
  simp only [evHeadNat]
  rw [e₁, e₂, hT.leftUnitorNat_comp' h h', BicatSquare.paste_changeSides,
    BicatSquare.paste_changeSides, BicatSquare.comp_paste, BicatSquare.comp_paste]

/-- The square of two identities on a 1-morphism from the unit composed with itself. -/
theorem coevSquare_comp (e : unit ⟶ tensorObj a b) :
    (λ_ e ≪≫ (ρ_ e).symm ≪≫ whiskerLeftIso e (tensorId a b).symm :
        BicatSquare e e (𝟙 (unit : M)) (tensorHom (𝟙 a) (𝟙 b))) =
      BicatSquare.changeSides (λ_ (𝟙 unit))
        (tensorComp (𝟙 a) (𝟙 b) (𝟙 a) (𝟙 b) ≪≫ tensorIso (λ_ (𝟙 a)) (λ_ (𝟙 b)))
        (BicatSquare.comp (λ_ e ≪≫ (ρ_ e).symm ≪≫ whiskerLeftIso e (tensorId a b).symm)
          (λ_ e ≪≫ (ρ_ e).symm ≪≫ whiskerLeftIso e (tensorId a b).symm)) := by
  refine BicatSquare.eq_changeSides ?_
  have hl : tensor.map₂ ((ρ_ (𝟙 a)).hom ×ₘ (ρ_ (𝟙 b)).hom) =
      (tensor.mapComp (𝟙 a ×ₘ 𝟙 b) (𝟙 a ×ₘ 𝟙 b)).hom ≫
        (tensor.mapId (a, b)).hom ▷ (tensorHom (𝟙 a) (𝟙 b)) ≫ (λ_ _).hom := by
    rw [← unitors_equal, ← unitors_equal]
    exact tensor.map₂_left_unitor (𝟙 a ×ₘ 𝟙 b)
  simp [tensorIso, tensorComp, tensorId, whiskerLeftIso, whiskerRightIso, BicatSquare.comp, hl]
  bicategory

/-- The interchange of an inserted pair with a composite is the composite of the interchanges. -/
theorem coevHeadNat_comp (e : unit ⟶ tensorObj a b) {c'' : M} (h : c ⟶ c') (h' : c' ⟶ c'') :
    coevHeadNat e (h ≫ h') =
      BicatSquare.changeSides (Iso.refl _)
        (tensorComp (𝟙 a) (tensorHom (𝟙 b) h) (𝟙 a) (tensorHom (𝟙 b) h') ≪≫
          tensorIso (λ_ (𝟙 a)) (compTensorLeft b h h'))
        ((coevHeadNat e h).comp (coevHeadNat e h')) := by
  have hT := isTransformation (B := M)
  have ht : ∀ {x x' y y' : M} {f f' f'' : x ⟶ x'} {g g' g'' : y ⟶ y'} (p : f ≅ f') (p' : f' ≅ f'')
      (q : g ≅ g') (q' : g' ≅ g''),
      tensorIso (p ≪≫ p') (q ≪≫ q') = tensorIso p q ≪≫ tensorIso p' q' := fun p p' q q' => by
    ext
    exact HomFunctor.tensorHom₂_comp _ _ _ _
  have e₁ : associatorNat (𝟙 a) (𝟙 b) (h ≫ h') =
      BicatSquare.changeSides
        (tensorComp (tensorHom (𝟙 a) (𝟙 b)) h (tensorHom (𝟙 a) (𝟙 b)) h' ≪≫
          tensorIso (tensorComp (𝟙 a) (𝟙 b) (𝟙 a) (𝟙 b) ≪≫ tensorIso (λ_ (𝟙 a)) (λ_ (𝟙 b)))
            (Iso.refl _))
        (tensorComp (𝟙 a) (tensorHom (𝟙 b) h) (𝟙 a) (tensorHom (𝟙 b) h') ≪≫
          tensorIso (λ_ (𝟙 a)) (compTensorLeft b h h'))
        ((associatorNat (𝟙 a) (𝟙 b) h).comp (associatorNat (𝟙 a) (𝟙 b) h')) := by
    have e₀ : associatorNat (𝟙 a) (𝟙 b) (h ≫ h') =
        BicatSquare.changeSides
          (tensorIso (tensorIso (λ_ (𝟙 a)) (λ_ (𝟙 b))) (Iso.refl _))
          (tensorIso (λ_ (𝟙 a)) (tensorIso (λ_ (𝟙 b)) (Iso.refl _)))
          (associatorNat (𝟙 a ≫ 𝟙 a) (𝟙 b ≫ 𝟙 b) (h ≫ h')) :=
      BicatSquare.eq_changeSides
        (hT.associatorNat_natural (λ_ (𝟙 a)).hom (λ_ (𝟙 b)).hom (𝟙 (h ≫ h')))
    rw [e₀, hT.associatorNat_comp' (𝟙 a) (𝟙 a) (𝟙 b) (𝟙 b) h h',
      BicatSquare.changeSides_changeSides, Iso.trans_assoc, Iso.trans_assoc,
      ← ht, ← ht]
    simp only [Iso.refl_trans, Iso.trans_refl]
  have e₂ : BicatSquare.tensor
      (λ_ e ≪≫ (ρ_ e).symm ≪≫ whiskerLeftIso e (tensorId a b).symm :
        BicatSquare e e (𝟙 unit) _) (BicatSquare.id (h ≫ h')) =
      BicatSquare.changeSides (compTensorLeft unit h h')
        (tensorComp (tensorHom (𝟙 a) (𝟙 b)) h (tensorHom (𝟙 a) (𝟙 b)) h' ≪≫
          tensorIso (tensorComp (𝟙 a) (𝟙 b) (𝟙 a) (𝟙 b) ≪≫ tensorIso (λ_ (𝟙 a)) (λ_ (𝟙 b)))
            (Iso.refl _))
        ((BicatSquare.tensor
            (λ_ e ≪≫ (ρ_ e).symm ≪≫ whiskerLeftIso e (tensorId a b).symm :
              BicatSquare e e (𝟙 unit) _) (BicatSquare.id h)).comp
          (BicatSquare.tensor
            (λ_ e ≪≫ (ρ_ e).symm ≪≫ whiskerLeftIso e (tensorId a b).symm :
              BicatSquare e e (𝟙 unit) _) (BicatSquare.id h'))) := by
    conv_lhs => rw [coevSquare_comp e]
    rw [← BicatSquare.id_comp h h',
      ← BicatSquare.changeSides_refl (BicatSquare.comp (BicatSquare.id h) (BicatSquare.id h')),
      BicatSquare.tensor_changeSides, BicatSquare.tensor_comp,
      BicatSquare.changeSides_changeSides]
  simp only [coevHeadNat]
  rw [e₁, e₂, hT.leftUnitorNat_comp' h h', BicatSquare.mate_changeSides, BicatSquare.mate_comp,
    BicatSquare.paste_changeSides, BicatSquare.paste_changeSides, BicatSquare.comp_paste,
    BicatSquare.comp_paste]

/-- The interchange of a removed pair with an identity is the square of identities. -/
theorem evHeadNat_id (e : tensorObj a b ⟶ unit) (c : M) :
    evHeadNat e (𝟙 c) =
      BicatSquare.changeSides
        (tensorIso (Iso.refl _) (tensorId b c) ≪≫ tensorId a (tensorObj b c)).symm
        (Iso.refl _) (BicatSquare.idSides (evHead e c)) := by
  have hT := isTransformation (B := M)
  have e₁ : associatorInvNat (𝟙 a) (𝟙 b) (𝟙 c) =
      BicatSquare.changeSides
        (tensorIso (Iso.refl _) (tensorId b c) ≪≫ tensorId a (tensorObj b c)).symm
        (tensorIso (tensorId a b) (Iso.refl _) ≪≫ tensorId (tensorObj a b) c).symm
        (BicatSquare.idSides (associator a b c).inv) := by
    simp only [associatorInvNat]
    rw [hT.associatorNat_id' a b c, BicatSquare.mate_changeSides, BicatSquare.mate_idSides]
  have e₂ : BicatSquare.tensor
      (whiskerRightIso (tensorId a b) e ≪≫ λ_ e ≪≫ (ρ_ e).symm : BicatSquare e e _ (𝟙 unit))
      (BicatSquare.id (𝟙 c)) =
      BicatSquare.changeSides
        (tensorIso (tensorId a b) (Iso.refl _) ≪≫ tensorId (tensorObj a b) c).symm
        (tensorId unit c).symm (BicatSquare.idSides (tensorHom e (𝟙 c))) := by
    have he : (whiskerRightIso (tensorId a b) e ≪≫ λ_ e ≪≫ (ρ_ e).symm :
        BicatSquare e e _ (𝟙 unit)) =
        BicatSquare.changeSides (tensorId a b).symm (Iso.refl _) (BicatSquare.idSides e) := by
      ext
      simp [whiskerLeftIso, whiskerRightIso]
    rw [he, BicatSquare.id_id c, ← BicatSquare.changeSides_refl (BicatSquare.idSides (𝟙 c)),
      BicatSquare.tensor_changeSides, BicatSquare.tensor_idSides,
      BicatSquare.changeSides_changeSides]
    congr 1
    ext
    simp only [Iso.trans_hom, Iso.symm_hom, tensorIso, PrelaxFunctor.map₂Iso_hom]
    exact (congrArg (_ ≫ ·) (tensor.map₂_id _)).trans (Category.comp_id _)
  simp only [evHeadNat]
  rw [e₁, e₂, hT.leftUnitorNat_id' c, BicatSquare.paste_changeSides,
    BicatSquare.paste_changeSides, BicatSquare.paste_idSides, BicatSquare.paste_idSides]

/-- The interchange of an inserted pair with an identity is the square of identities. -/
theorem coevHeadNat_id (e : unit ⟶ tensorObj a b) (c : M) :
    coevHeadNat e (𝟙 c) =
      BicatSquare.changeSides (Iso.refl _)
        (tensorIso (Iso.refl _) (tensorId b c) ≪≫ tensorId a (tensorObj b c)).symm
        (BicatSquare.idSides (coevHead e c)) := by
  have hT := isTransformation (B := M)
  have e₂ : BicatSquare.tensor
      (λ_ e ≪≫ (ρ_ e).symm ≪≫ whiskerLeftIso e (tensorId a b).symm :
        BicatSquare e e (𝟙 unit) _) (BicatSquare.id (𝟙 c)) =
      BicatSquare.changeSides (tensorId unit c).symm
        (tensorIso (tensorId a b) (Iso.refl _) ≪≫ tensorId (tensorObj a b) c).symm
        (BicatSquare.idSides (tensorHom e (𝟙 c))) := by
    have he : (λ_ e ≪≫ (ρ_ e).symm ≪≫ whiskerLeftIso e (tensorId a b).symm :
        BicatSquare e e (𝟙 unit) _) =
        BicatSquare.changeSides (Iso.refl _) (tensorId a b).symm (BicatSquare.idSides e) := by
      ext
      simp [whiskerLeftIso, whiskerRightIso]
    rw [he, BicatSquare.id_id c, ← BicatSquare.changeSides_refl (BicatSquare.idSides (𝟙 c)),
      BicatSquare.tensor_changeSides, BicatSquare.tensor_idSides,
      BicatSquare.changeSides_changeSides]
    congr 1
    ext
    simp only [Iso.trans_hom, Iso.symm_hom, tensorIso, PrelaxFunctor.map₂Iso_hom]
    exact (congrArg (_ ≫ ·) (tensor.map₂_id _)).trans (Category.comp_id _)
  simp only [coevHeadNat]
  rw [e₂, hT.leftUnitorNat_id' c, hT.associatorNat_id' a b c, BicatSquare.mate_changeSides,
    BicatSquare.mate_idSides, BicatSquare.paste_changeSides, BicatSquare.paste_changeSides,
    BicatSquare.paste_idSides, BicatSquare.paste_idSides]

end Canon.SymmetricMonoidalBicategoryData
