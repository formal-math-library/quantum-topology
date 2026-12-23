import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ExchangeInvolution
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Pull
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.TensorFunctor

/-!
# Opposite exchanges past a further factor

The square which carries an exchange past a further factor, composed with the square of the
opposite exchange, is natural along the involution. The same holds for the square on the inverse
bracketings, which is used to push a letter past an exchange.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory HomFunctor

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- A cancellation tensored on the right respects composites of three. -/
theorem cancelTensorRight_cancelIso₃ {a b c d : M} {e₁ : a ⟶ b} {e₂ : b ⟶ c} {e₃ : c ⟶ d}
    {f₃ : d ⟶ c} {f₂ : c ⟶ b} {f₁ : b ⟶ a} (p₁ : e₁ ≫ f₁ ≅ 𝟙 a) (p₂ : e₂ ≫ f₂ ≅ 𝟙 b)
    (p₃ : e₃ ≫ f₃ ≅ 𝟙 c) (x : M) :
    ((comp₃TensorRight e₁ e₂ e₃ x).hom ▷ _ ≫ _ ◁ (comp₃TensorRight f₃ f₂ f₁ x).hom) ≫
        (cancelTensorRight (cancelIso₃ p₁ p₂ p₃) x).hom =
      (cancelIso₃ (cancelTensorRight p₁ x) (cancelTensorRight p₂ x)
        (cancelTensorRight p₃ x)).hom := by
  let F := SymmetricMonoidalHomomorphism.rightTensoring x
  simp only [cancelTensorRight, ← rightTensoring_mapId]
  change (((F.map e₁ ◁ (F.mapComp e₂ e₃).inv ≫ (F.mapComp e₁ (e₂ ≫ e₃)).inv) ▷ _ ≫
      _ ◁ (F.map f₃ ◁ (F.mapComp f₂ f₁).inv ≫ (F.mapComp f₃ (f₂ ≫ f₁)).inv)) ≫
      (F.mapComp (e₁ ≫ e₂ ≫ e₃) (f₃ ≫ f₂ ≫ f₁)).inv ≫ F.map₂ (cancelIso₃ p₁ p₂ p₃).hom ≫
        (F.mapId a).hom) =
    (cancelIso₃ ((F.mapComp e₁ f₁).symm ≪≫ F.map₂Iso p₁ ≪≫ F.mapId a)
      ((F.mapComp e₂ f₂).symm ≪≫ F.map₂Iso p₂ ≪≫ F.mapId b)
      ((F.mapComp e₃ f₃).symm ≪≫ F.map₂Iso p₃ ≪≫ F.mapId c)).hom
  rw [← whisker_exchange]
  simp [cancelIso₃, BicatSquare.map₂_associator_inv]
  simp only [← Bicategory.whiskerLeft_comp_assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
    id_whiskerRight, Bicategory.whiskerLeft_id, Category.id_comp, Iso.inv_hom_id_assoc]
  congr 3
  refine congrArg (fun z => F.map e₂ ◁ z ≫ _) ?_
  simp only [comp_whiskerRight, Category.assoc]
  calc
    _ = 𝟙 _ ⊗≫ (F.map e₃ ≫ F.map f₃) ◁ (F.mapComp f₂ f₁).inv ⊗≫
          (F.mapComp e₃ f₃).inv ▷ F.map (f₂ ≫ f₁) ⊗≫
          (F.map (e₃ ≫ f₃) ◁ (F.mapComp f₂ f₁).hom ≫
            F.map₂ p₃.hom ▷ (F.map f₂ ≫ F.map f₁) ≫ F.map (𝟙 c) ◁ (F.mapComp f₂ f₁).inv) ⊗≫
          (F.mapId c).hom ▷ F.map (f₂ ≫ f₁) ⊗≫ (F.mapComp f₂ f₁).hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ ((F.map e₃ ≫ F.map f₃) ◁ (F.mapComp f₂ f₁).inv ≫
          ((F.mapComp e₃ f₃).inv ≫ F.map₂ p₃.hom ≫ (F.mapId c).hom) ▷ F.map (f₂ ≫ f₁)) ⊗≫
          (F.mapComp f₂ f₁).hom ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, whiskerLeft_hom_inv_assoc]; bicategory
    _ = 𝟙 _ ⊗≫ ((F.mapComp e₃ f₃).inv ≫ F.map₂ p₃.hom ≫ (F.mapId c).hom) ▷
            (F.map f₂ ≫ F.map f₁) ⊗≫
          ((F.mapComp f₂ f₁).inv ≫ (F.mapComp f₂ f₁).hom) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- The square of the associator in its first variable respects cancellations. -/
theorem associatorNatFirst_cancel {a b : M} {f : a ⟶ b} {g : b ⟶ a} (p : f ≫ g ≅ 𝟙 a) (c d : M) :
    BicatSquare.IsNatural
      (BicatSquare.comp (u := (associator a c d).hom) (v := (associator b c d).hom)
        (w := (associator a c d).hom) (associatorNatFirst f c d) (associatorNatFirst g c d))
      (BicatSquare.idSides (associator a c d).hom)
      (cancelTensorRight (cancelTensorRight p c) d).hom
      (cancelTensorRight p (tensorObj c d)).hom := by
  have e : ∀ {x y : M} (k : x ⟶ y),
      (associatorNatFirst k c d : BicatSquare (associator x c d).hom (associator y c d).hom _ _) =
        BicatSquare.changeSides (Iso.refl _) (tensorIso (Iso.refl k) (tensorId c d))
          (associatorNat k (𝟙 c) (𝟙 d)) := fun k => by ext; simp
  rw [e f, e g, BicatSquare.comp_changeSides_left, BicatSquare.comp_changeSides_right,
    BicatSquare.changeSides_changeSides]
  have h₁ := BicatSquare.isNatural_changeSides
    ((associatorNat f (𝟙 c) (𝟙 d)).comp (associatorNat g (𝟙 c) (𝟙 d)))
    (tensorComp (tensorHom f (𝟙 c)) (𝟙 d) (tensorHom g (𝟙 c)) (𝟙 d) ≪≫
      tensorIso (tensorComp f (𝟙 c) g (𝟙 c)) (Iso.refl _))
    (tensorComp f (tensorHom (𝟙 c) (𝟙 d)) g (tensorHom (𝟙 c) (𝟙 d)) ≪≫
      tensorIso (Iso.refl _) (tensorComp (𝟙 c) (𝟙 d) (𝟙 c) (𝟙 d)))
  rw [← isTransformation.associatorNat_comp'] at h₁
  have h₂ : BicatSquare.IsNatural _ _ _ _ :=
    isTransformation.associatorNat_natural p.hom (λ_ (𝟙 c)).hom (λ_ (𝟙 d)).hom
  have h₃ := (BicatSquare.isNatural_changeSides (BicatSquare.idSides (associator a c d).hom)
    (tensorIso (tensorId a c) (Iso.refl _) ≪≫ tensorId (tensorObj a c) d).symm
    (tensorIso (Iso.refl _) (tensorId c d) ≪≫ tensorId a (tensorObj c d)).symm)
  rw [← isTransformation.associatorNat_id'] at h₃
  convert (BicatSquare.isNatural_changeSides _ _ _).inv_cells.trans
    (h₁.trans (h₂.trans h₃.inv_cells)) using 1
  · simp
    simp only [← Category.assoc]
    congr 1
    simp only [Category.assoc]
    erw [← tensorHom₂_comp, ← tensorHom₂_comp, ← tensorHom₂_comp]
    simp
    erw [← reassoc_of% (tensorHom₂_comp _ _ _ _)]
    simp
  · simp
    erw [reassoc_of% (tensorComp_natural (𝟙 f) (tensorId c d).inv (𝟙 g) (tensorId c d).inv)]
    simp only [← Category.assoc]
    congr 1
    simp only [Category.assoc]
    erw [← tensorHom₂_comp, ← tensorHom₂_comp, ← tensorHom₂_comp, ← tensorHom₂_comp]
    have hu : (tensor.mapComp (Prod.mkHom (𝟙 c) (𝟙 d)) (Prod.mkHom (𝟙 c) (𝟙 d))).inv ≫
        tensorHom₂ (ρ_ (𝟙 c)).hom (ρ_ (𝟙 d)).hom =
        tensorHom (𝟙 c) (𝟙 d) ◁ (tensorId c d).hom ≫ (ρ_ _).hom := by
      have h := tensor.map₂_right_unitor (Prod.mkHom (𝟙 c) (𝟙 d) : (c, d) ⟶ (c, d))
      change tensorHom₂ (ρ_ (𝟙 c)).hom (ρ_ (𝟙 d)).hom = _ at h
      rw [h]
      simp
    congr 2
    · simp
    · simp only [Category.assoc]
      rw [reassoc_of% hu]
      simp

/-- Two opposite exchanges past a further factor compose to the involution. -/
theorem chartTripleHead_involution (a b c d : M) :
    BicatSquare.IsNatural
      (BicatSquare.comp (chartTripleHead a b c d) (chartTripleHead b a c d))
      (BicatSquare.idSides (chartTriple a b c d))
      (cancelTensorRight (swapHeadInvolution a b c) d).hom
      (swapHeadInvolution a b (tensorObj c d)).hom := by
  have k := BicatSquare.IsNatural.cancel₃
    (p₃ := ((WeakInverse.ofEquivalence (associator b a c)).tensorRight d).unit.symm)
    (p₃' := (associator b a (tensorObj c d)).unit.symm)
    (BicatSquare.isNatural_invert_comp (u := (associator (tensorObj a b) c d).hom)
      (v := chartTriple a b c d) (f := tensorHom (associator a b c).hom (𝟙 d))
      (g := (associator a b (tensorObj c d)).hom) (pentagonator a b c d)
      ((WeakInverse.ofEquivalence (associator a b c)).tensorRight d)
      (.ofEquivalence (associator a b (tensorObj c d))) (isZigzag_equivalence _))
    (associatorNatFirst_cancel (syllepsis a b).symm c d)
    (BicatSquare.isNatural_comp_invert (u := (associator (tensorObj b a) c d).hom)
      (v := chartTriple b a c d) (f := tensorHom (associator b a c).hom (𝟙 d))
      (g := (associator b a (tensorObj c d)).hom) (pentagonator b a c d)
      ((WeakInverse.ofEquivalence (associator b a c)).tensorRight d)
      (.ofEquivalence (associator b a (tensorObj c d))) (by
        convert isZigzag_cancelTensorRight (isZigzag_equivalence (associator b a c)) d using 1
        ext; simp))
  simp only [chartTripleHead]
  rw [BicatSquare.comp_changeSides_left, BicatSquare.comp_changeSides_right,
    BicatSquare.changeSides_changeSides]
  convert (BicatSquare.isNatural_changeSides _ _ _).inv_cells.trans k using 1
  · have hu : ((WeakInverse.ofEquivalence (associator b a c)).tensorRight d).unit.symm =
        cancelTensorRight (associator b a c).unit.symm d := by ext; simp
    have hc : ((WeakInverse.ofEquivalence (associator a b c)).tensorRight d).counit =
        cancelTensorRight (associator a b c).counit d := rfl
    rw [swapHeadInvolution_eq, hu, hc, ← cancelTensorRight_cancelIso₃]
    rw [Iso.eq_inv_comp, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whisker_exchange]
  · rw [swapHeadInvolution_eq]
    simp

/-- Two opposite exchanges on the inverse bracketings compose to the involution. -/
theorem swapHeadChart_involution (a b c d : M) :
    BicatSquare.IsNatural
      (BicatSquare.comp (swapHeadChart a b c d) (swapHeadChart b a c d))
      (BicatSquare.idSides
        (tensorHom (𝟙 a) (associator b c d).inv ≫ (associator a (tensorObj b c) d).inv))
      (swapHeadInvolution a b (tensorObj c d)).hom
      (cancelTensorRight (swapHeadInvolution a b c) d).hom := by
  have hA := BicatSquare.isCompatible_paste_invertSides (chartTripleHead a b c d)
    (chartTripleInverse a b c d) (chartTripleInverse b a c d)
  have hB := BicatSquare.isCompatible_paste_invertSides (chartTripleHead b a c d)
    (chartTripleInverse b a c d) (chartTripleInverse a b c d)
  have hs := hA.comp hB
  rw [BicatSquare.id_comp, ← BicatSquare.comp_paste] at hs
  have ht := BicatSquare.isCompatible_idSides (chartTripleInverse a b c d).unit.symm
  rw [← BicatSquare.id_id, ← BicatSquare.paste_idSides] at ht
  exact BicatSquare.IsNatural.of_paste_left (chartTripleInverse a b c d).counit
    (chartTripleHead_involution a b c d)
    (BicatSquare.IsNatural.congr hs.symm ht.symm (BicatSquare.isNatural_id _))

end Canon.SymmetricMonoidalBicategoryData
