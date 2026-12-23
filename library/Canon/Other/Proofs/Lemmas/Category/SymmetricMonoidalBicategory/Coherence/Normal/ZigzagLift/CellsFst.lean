import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.ZigzagLift.Cells
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Passage.CuspFst
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.Assembly
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.PairMove

/-!
# Cells of a zigzag on the first letter with a letter in front

The passages of the layers of a zigzag on the first letter compose to slides and an interchange.

## Main results

* `coevUnderPassage_eq`, `evHeadPassage_eq`: the passages as slides.
* `zigzagFstPass_conj`: the rearrangement.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategory

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a b : M}

/-- The passage of a removed pair is the slide and the interchange with the exchange behind. -/
theorem evHeadPassage_eq (e : tensorObj a b ⟶ unit) (x y z : M) :
    evHeadPassage e x y z =
      BicatSquare.changeEnds (exchangeRegroup x a _ _) (λ_ _)
        (BicatSquare.paste
          (ρ_ _ ≪≫ (evHeadSlide e x (tensorObj y z)).symm ≪≫ (α_ _ _ _).symm :
            BicatSquare (swapPair x a b (tensorObj y z)) (𝟙 (tensorObj x (tensorObj y z)))
              (tensorHom (𝟙 x) (evHead e (tensorObj y z)))
              (evHead e (tensorObj x (tensorObj y z))))
          (Iso.symm (evHeadNat e (swapHead x y z)) :
            BicatSquare (tensorHom (𝟙 a) (tensorHom (𝟙 b) (swapHead x y z))) (swapHead x y z)
              (evHead e (tensorObj x (tensorObj y z)))
              (evHead e (tensorObj y (tensorObj x z))))) := by
  have h : passFirst e x y z = BicatSquare.changeEnds (Iso.refl _) (Iso.refl _)
      (passFirst e x y z) := (BicatSquare.changeEnds_refl _).symm
  simp only [evHeadPassage, pairSecondBack, unitSecond]
  rw [h, BicatSquare.passComp_changeEnds, BicatSquare.passComp_changeEnds, ← evPassage_eq,
    evHeadNat_eq]
  simp only [passFirst, BicatSquare.passComp, BicatSquare.comp_changeSides_right,
    BicatSquare.changeSides_changeSides, ← BicatSquare.comp_paste]
  ext
  simp

/-- An inserted pair passed behind another factor, by the slide tensored on the left. -/
theorem coevUnderPassage_eq (c : unit ⟶ tensorObj a b) (x y z : M) :
    coevUnderPassage c x y z =
      BicatSquare.changeEnds (whiskerLeftIso _ (tensorId y (tensorObj x z)) ≪≫ ρ_ _) (Iso.refl _)
        (BicatSquare.paste (swapHeadNat (𝟙 x) (𝟙 y) (coevHead c z))
          (whiskerLeftIso _ (compTensorLeft y (swapHead x a (tensorObj b z))
              (tensorHom (𝟙 a) (swapHead x b z))).symm ≪≫
            (comp₃TensorLeft y (tensorHom (𝟙 x) (coevHead c z)) (swapHead x a (tensorObj b z))
              (tensorHom (𝟙 a) (swapHead x b z)) ≪≫
              tensorIso (Iso.refl (𝟙 y)) (coevHeadSlide c x z)) ≪≫ (λ_ _).symm ≪≫
            whiskerRightIso (tensorId y (tensorObj x z)).symm _ :
            BicatSquare (tensorHom (𝟙 y) (𝟙 (tensorObj x z))) (tensorHom (𝟙 y) (swapPair x a b z))
              (tensorHom (𝟙 y) (tensorHom (𝟙 x) (coevHead c z)))
              (tensorHom (𝟙 y) (coevHead c (tensorObj x z))))) := by
  simp only [coevUnderPassage, BicatSquare.passUnder]
  congr 2
  rw [show BicatSquare.passComp (unitInsertSquare x z :
        BicatSquare (𝟙 (tensorObj x z)) (swapHead x unit z)
          (tensorHom (𝟙 x) (leftUnitor z).inv) (leftUnitor (tensorObj x z)).inv)
      (BicatSquare.passComp (passMap c x z) (swapPairForward x a b z)) =
    (coevHeadSlide c x z ≪≫ (λ_ _).symm :
      BicatSquare (𝟙 (tensorObj x z)) (swapPair x a b z) (tensorHom (𝟙 x) (coevHead c z))
        (coevHead c (tensorObj x z))) from by
    simp only [coevHeadSlide_eq, slideLayers, pairInsertSquare_eq, BicatSquare.passComp,
      BicatSquare.comp_changeSides_right, BicatSquare.changeSides_changeSides]
    ext
    simp [coevPassSquare, swapElbowSquare]]
  rw [← Iso.symm_symm_eq (BicatSquare.tensor _ _), tensor_id_left_symm_eq]
  ext
  have k := compTensorLeft_id_comp y (coevHead c (tensorObj x z))
  have k' : (λ_ (tensorHom (𝟙 y) (coevHead c (tensorObj x z)))).inv ≫
      (tensorId y (tensorObj x z)).inv ▷ _ =
      tensorHom₂ (𝟙 (𝟙 y)) (λ_ (coevHead c (tensorObj x z))).inv ≫
        (compTensorLeft y (𝟙 (tensorObj x z)) (coevHead c (tensorObj x z))).inv := by
    rw [Iso.inv_comp_eq, ← k]
    simp only [Category.assoc]
    rw [← reassoc_of% HomFunctor.tensorHom₂_comp (B := M), Category.comp_id, Iso.hom_inv_id,
      HomFunctor.tensorHom₂_id, Category.id_comp, Iso.hom_inv_id, Category.comp_id]
  change ((compTensorLeft y _ _).hom ≫ _) ≫ _ =
    tensorHom (𝟙 y) (tensorHom (𝟙 x) (coevHead c z)) ◁ (compTensorLeft y _ _).inv ≫
      ((tensorHom (𝟙 y) (tensorHom (𝟙 x) (coevHead c z)) ◁ (compTensorLeft y _ _).hom ≫
        (compTensorLeft y (tensorHom (𝟙 x) (coevHead c z)) (swapPair x a b z)).hom) ≫
        tensorHom₂ (𝟙 (𝟙 y)) (coevHeadSlide c x z).hom) ≫
      (λ_ (tensorHom (𝟙 y) (coevHead c (tensorObj x z)))).inv ≫
        (tensorId y (tensorObj x z)).inv ▷ _
  rw [k']
  simp only [Category.assoc, ← Bicategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
    Bicategory.whiskerLeft_id, Category.id_comp]
  congr 1
  rw [← reassoc_of% HomFunctor.tensorHom₂_comp (B := M), Category.comp_id]
  rfl

/-- A square between composites of two, tensored on the left, by comparisons of three. -/
theorem tensor_pairSquare_eq (y : M) {p q r r' s' t : M} {f : p ⟶ q} {g : q ⟶ r} {h : r ⟶ t}
    {k : p ⟶ r'} {l : r' ⟶ s'} {m : s' ⟶ t} (β : f ≫ g ≫ h ≅ k ≫ l ≫ m) :
    BicatSquare.tensor (BicatSquare.id (𝟙 y))
        ((α_ _ _ _ ≪≫ β).symm : BicatSquare (f ≫ g) (l ≫ m) k h) =
      whiskerLeftIso _ (compTensorLeft y l m).symm ≪≫
        (comp₃TensorLeft y k l m ≪≫ tensorIso (Iso.refl (𝟙 y)) β.symm ≪≫
          (comp₃TensorLeft y f g h).symm) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (compTensorLeft y f g) _ := by
  rw [← Iso.symm_symm_eq (BicatSquare.tensor _ _), tensor_id_left_symm_eq]
  ext
  have e := comp₃TensorLeft_assoc_inv y f g h
  change ((compTensorLeft y k (l ≫ m)).hom ≫ _) ≫ (compTensorLeft y (f ≫ g) h).inv =
    tensorHom (𝟙 y) k ◁ (compTensorLeft y l m).inv ≫
      ((tensorHom (𝟙 y) k ◁ (compTensorLeft y l m).hom ≫ (compTensorLeft y k (l ≫ m)).hom) ≫
        tensorHom₂ (𝟙 (𝟙 y)) β.inv ≫ (comp₃TensorLeft y f g h).inv) ≫
      (α_ _ _ _).inv ≫ (compTensorLeft y f g).hom ▷ _
  simp only [Category.assoc]
  rw [e, ← Bicategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, Bicategory.whiskerLeft_id,
    Category.id_comp, ← reassoc_of% HomFunctor.tensorHom₂_comp (B := M), Category.comp_id]
  rfl

/-- An exchange within a pair behind a factor, with its ends changed. -/
theorem braidPass_conj {B : Type*} [Bicategory B] {A₁ A₂ A₃ A₄ A₅ A₆ A₇ A₈ : B} {W : A₁ ⟶ A₂}
    {T₀ : A₂ ⟶ A₃} {T₁ : A₃ ⟶ A₄} {t : A₄ ⟶ A₅} {T₀' : A₁ ⟶ A₆} {W₁ : A₆ ⟶ A₃} {r₁ : A₆ ⟶ A₇}
    {r₂ : A₇ ⟶ A₈} {Wy : A₈ ⟶ A₅} {Tr : A₆ ⟶ A₈} {Tt : A₃ ⟶ A₅} (Z : r₁ ≫ r₂ ≅ Tr)
    (Z' : T₁ ≫ t ≅ Tt) (n₂ : BicatSquare T₀' T₀ W W₁) (β : W₁ ≫ T₁ ≫ t ≅ r₁ ≫ r₂ ≫ Wy) :
    BicatSquare.paste n₂ (whiskerLeftIso W₁ Z'.symm ≪≫ β ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso Z Wy : BicatSquare Tr Tt W₁ Wy) =
      BicatSquare.changeEnds (α_ _ _ _ ≪≫ whiskerLeftIso T₀' Z) (α_ _ _ _ ≪≫ whiskerLeftIso T₀ Z')
        (Iso.refl _ ≪⊗≫ whiskerRightIso n₂ (T₁ ≫ t) ≪⊗≫ whiskerLeftIso T₀' β ≪⊗≫ Iso.refl _ :
          BicatSquare ((T₀' ≫ r₁) ≫ r₂) ((T₀ ≫ T₁) ≫ t) W Wy) := by
  ext
  dsimp [whiskerLeftIso, whiskerRightIso, bicategoricalIsoComp, BicategoricalCoherence.iso]
  calc
    _ = 𝟙 _ ⊗≫ (n₂.hom ▷ Tt ≫ (T₀' ≫ W₁) ◁ Z'.inv) ⊗≫ T₀' ◁ β.hom ⊗≫
          T₀' ◁ Z.hom ▷ Wy ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- An inserted pair behind a factor, with its ends changed. -/
theorem coevPass_conj {B : Type*} [Bicategory B] {A A₁ A₆ A₇ A₈ A₉ : B} {C : A ⟶ A₁}
    {T₀' : A₁ ⟶ A₆} {r₁ : A₆ ⟶ A₇} {r₂ : A₇ ⟶ A₈} {s₀ : A ⟶ A₉} {C₁ : A₉ ⟶ A₆} {Cy : A₉ ⟶ A₈}
    {tI : A₉ ⟶ A₉} {Tr : A₆ ⟶ A₈} (i : tI ≅ 𝟙 A₉) (Z : r₁ ≫ r₂ ≅ Tr)
    (n₁ : BicatSquare s₀ T₀' C C₁) (γ : C₁ ≫ r₁ ≫ r₂ ≅ Cy) :
    BicatSquare.changeEnds (whiskerLeftIso s₀ i ≪≫ ρ_ s₀) (Iso.refl _)
        (BicatSquare.paste n₁ (whiskerLeftIso C₁ Z.symm ≪≫ γ ≪≫ (λ_ _).symm ≪≫
          whiskerRightIso i.symm Cy : BicatSquare tI Tr C₁ Cy)) =
      BicatSquare.changeEnds (Iso.refl _) (α_ _ _ _ ≪≫ whiskerLeftIso T₀' Z)
        (Iso.refl _ ≪⊗≫ whiskerRightIso n₁ (r₁ ≫ r₂) ≪⊗≫ whiskerLeftIso s₀ γ ≪⊗≫ Iso.refl _ :
          BicatSquare s₀ ((T₀' ≫ r₁) ≫ r₂) C Cy) := by
  ext
  dsimp [whiskerLeftIso, whiskerRightIso, bicategoricalIsoComp, BicategoricalCoherence.iso]
  calc
    _ = 𝟙 _ ⊗≫ (n₁.hom ▷ Tr ≫ (s₀ ≫ C₁) ◁ Z.inv) ⊗≫ s₀ ◁ γ.hom ⊗≫
          s₀ ◁ (i.inv ≫ i.hom) ▷ Cy ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← whisker_exchange, Iso.inv_hom_id]; bicategory

/-- The composite of the squares of a passage on the first letter, as a composite of slides. -/
theorem zigzagFstPass_conj {B : Type*} [Bicategory B] {A A' A₁ A₂ A₃ A₄ A₅ A₆ A₇ A₈ A₉ A₀ : B}
    {C : A ⟶ A₁} {W : A₁ ⟶ A₂} {E : A₂ ⟶ A'} {s : A' ⟶ A₀} {T₀ : A₂ ⟶ A₃} {T₁ : A₃ ⟶ A₄}
    {Ev : A₄ ⟶ A'} {t : A₄ ⟶ A₅} {Ey : A₅ ⟶ A₀} {T₀' : A₁ ⟶ A₆} {W₁ : A₆ ⟶ A₃}
    {r₁ : A₆ ⟶ A₇} {r₂ : A₇ ⟶ A₈} {Wy : A₈ ⟶ A₅} {s₀ : A ⟶ A₉} {C₁ : A₉ ⟶ A₆}
    {Cy : A₉ ⟶ A₈} {WE : A₁ ⟶ A'} {CWE : A ⟶ A'} {tI : A₉ ⟶ A₉} {Tr : A₆ ⟶ A₈}
    {Tt : A₃ ⟶ A₅} (D₂ : W ≫ E ≅ WE) (D₁ : C ≫ WE ≅ CWE) (i : tI ≅ 𝟙 A₉) (Z : r₁ ≫ r₂ ≅ Tr)
    (Z' : T₁ ≫ t ≅ Tt) (η : E ≅ T₀ ≫ T₁ ≫ Ev) (ν : BicatSquare t s Ev Ey)
    (n₂ : BicatSquare T₀' T₀ W W₁) (β : W₁ ≫ T₁ ≫ t ≅ r₁ ≫ r₂ ≫ Wy)
    (n₁ : BicatSquare s₀ T₀' C C₁) (γ : C₁ ≫ r₁ ≫ r₂ ≅ Cy) :
    whiskerRightIso (whiskerLeftIso C D₂ ≪≫ D₁) s ≪≫
    (BicatSquare.changeSides D₁ (Iso.refl _)
      (BicatSquare.comp
        (BicatSquare.changeEnds (whiskerLeftIso s₀ i ≪≫ ρ_ s₀) (Iso.refl _)
          (BicatSquare.paste n₁
            (whiskerLeftIso C₁ Z.symm ≪≫ γ ≪≫ (λ_ _).symm ≪≫ whiskerRightIso i.symm Cy :
              BicatSquare tI Tr C₁ Cy)))
        (BicatSquare.changeSides D₂ (Iso.refl _)
          (BicatSquare.comp
            (BicatSquare.paste n₂
              (whiskerLeftIso W₁ Z'.symm ≪≫ β ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso Z Wy :
                BicatSquare Tr Tt W₁ Wy))
            (BicatSquare.changeEnds (α_ _ _ _ ≪≫ whiskerLeftIso T₀ Z') (λ_ s)
              (BicatSquare.paste
                (ρ_ E ≪≫ η ≪≫ (α_ _ _ _).symm : BicatSquare (T₀ ≫ T₁) (𝟙 A') E Ev) ν)))))) =
      Iso.refl _ ≪⊗≫ whiskerLeftIso C (whiskerLeftIso W (whiskerRightIso η s)) ≪⊗≫
        whiskerLeftIso C (whiskerLeftIso W (whiskerLeftIso T₀ (whiskerLeftIso T₁ ν))) ≪⊗≫
        whiskerLeftIso C (whiskerRightIso n₂ (T₁ ≫ t ≫ Ey)) ≪⊗≫
        whiskerLeftIso C (whiskerLeftIso T₀' (whiskerRightIso β Ey)) ≪⊗≫
        whiskerRightIso n₁ (r₁ ≫ r₂ ≫ Wy ≫ Ey) ≪⊗≫
        whiskerLeftIso s₀ (whiskerRightIso γ (Wy ≫ Ey)) ≪⊗≫ Iso.refl _ := by
  rw [braidPass_conj, coevPass_conj, comp_changeEnds, BicatSquare.comp_changeSides_right,
    comp_changeEnds]
  ext
  simp
  dsimp [whiskerLeftIso, whiskerRightIso, bicategoricalIsoComp, BicategoricalCoherence.iso]
  simp
  bicategory

end Canon.SymmetricMonoidalBicategoryData
