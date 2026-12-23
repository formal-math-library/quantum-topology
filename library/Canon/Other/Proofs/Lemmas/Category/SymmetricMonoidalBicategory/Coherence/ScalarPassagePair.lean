import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.FurtherFactor.Inverse
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.TwoPairs
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ScalarPassage
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.PairPrism
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.UnitInserted
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.TensorLeftThree

/-!
# A pair slides past an endomorphism of the unit object

Two factors slide past the action of an endomorphism of the unit object in three layers. Each is
the layer of their product, moved through the associator, as soon as the unit passes a product as
it passes its factors.

## Main results

* `isCompatible_scalarSlide_pair`: the slide of a product is that of both factors.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory BicatSquare

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- The exchange with a removed unit undoes that with an inserted one. -/
theorem layersCancel_swapHeadLeftUnitor (x z : M) :
    LayersCancel (leftUnitorInvSwapHead x z) (swapHeadLeftUnitor x z).symm
      (WeakInverse.tensorLeft x (.ofEquivalence (leftUnitor z))).unit
      (leftUnitor (tensorObj x z)).unit := by
  have h := isCompatible_swapUnitSquare_insert x z
  revert h
  unfold LayersCancel
  generalize (WeakInverse.tensorLeft x (.ofEquivalence (leftUnitor z))).unit = η
  intro h
  simp only [BicatSquare.IsCompatible, swapUnitSquare, unitInsertSquare] at h
  generalize swapHeadLeftUnitor x z = W, leftUnitorInvSwapHead x z = U,
    (leftUnitor (tensorObj x z)).unit = η' at h ⊢
  dsimp [whiskerLeftIso, whiskerRightIso] at h ⊢
  have h' : swapHead x unit z ◁ η'.inv ≫ (ρ_ (swapHead x unit z)).hom =
      𝟙 _ ⊗≫ W.hom ▷ (leftUnitor (tensorObj x z)).inv ⊗≫
        tensorHom (𝟙 x) (leftUnitor z).hom ◁ U.inv ⊗≫ η.inv ▷ swapHead x unit z ⊗≫ 𝟙 _ := by
    rw [← cancel_mono (λ_ (swapHead x unit z)).inv, Category.assoc, h]
    bicategory
  rw [h']
  calc
    _ = 𝟙 _ ⊗≫ η.hom ▷ swapHead x unit z ⊗≫ tensorHom (𝟙 x) (leftUnitor z).hom ◁ U.hom ⊗≫
          (W.inv ≫ W.hom) ▷ (leftUnitor (tensorObj x z)).inv ⊗≫
          tensorHom (𝟙 x) (leftUnitor z).hom ◁ U.inv ⊗≫ η.inv ▷ swapHead x unit z ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ η.hom ▷ swapHead x unit z ⊗≫
          tensorHom (𝟙 x) (leftUnitor z).hom ◁ (U.hom ≫ U.inv) ⊗≫ η.inv ▷ swapHead x unit z ⊗≫
          𝟙 _ := by rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ (η.hom ≫ η.inv) ▷ swapHead x unit z ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- An inserted unit passes two factors. -/
abbrev unitPassTwice (a b z : M) :
    tensorHom (𝟙 a) (tensorHom (𝟙 b) (leftUnitor z).inv) ≫ pullPair unit a b z ≅
      (leftUnitor (tensorObj a (tensorObj b z))).inv :=
  (α_ _ _ _).symm ≪≫
    whiskerRightIso (compTensorLeft a _ _ ≪≫ tensorIso (Iso.refl _) (leftUnitorInvSwapHead b z))
      _ ≪≫ leftUnitorInvSwapHead a (tensorObj b z)

/-- A removed unit passes two factors. -/
abbrev removedUnitPassTwice (a b z : M) :
    tensorHom (𝟙 a) (tensorHom (𝟙 b) (leftUnitor z).hom) ≅
      pullPair unit a b z ≫ (leftUnitor (tensorObj a (tensorObj b z))).hom :=
  (tensorIso (Iso.refl (𝟙 a)) (swapHeadLeftUnitor b z).symm ≪≫ (compTensorLeft a _ _).symm) ≪≫
    whiskerLeftIso _ (swapHeadLeftUnitor a (tensorObj b z)).symm ≪≫ (α_ _ _ _).symm

variable (s : (unit : M) ⟶ unit)

/-- Two factors slide past the action, one after the other. -/
abbrev scalarSlideTwice (a b z : M) :
    tensorHom (𝟙 a) (tensorHom (𝟙 b) (scalarAt s z)) ≅
      scalarAt s (tensorObj a (tensorObj b z)) :=
  tensorIso (Iso.refl _) (scalarSlide s b z) ≪≫ scalarSlide s a (tensorObj b z)

/-- Two slides in three layers. -/
theorem scalarSlideTwice_eq (a b z : M) :
    scalarSlideTwice s a b z =
      (comp₃TensorLeft a _ _ _ ≪≫ tensorIso (Iso.refl _) (comp₃TensorLeft b _ _ _)).symm ≪≫
        threeLayers (unitPassTwice a b z) (coevPullSquare s a b z)
          (removedUnitPassTwice a b z) := by
  let F := SymmetricMonoidalHomomorphism.leftTensoring (M := M) a
  have hm := map₂Iso_threeLayers F (leftUnitorInvSwapHead b z) (coevPassSquare s b z)
    (swapHeadLeftUnitor b z).symm
  rw [← comp₃TensorLeft_eq_map₃Iso, ← comp₃TensorLeft_eq_map₃Iso] at hm
  have hmc : ∀ {p q r : M} (f : p ⟶ q) (g : q ⟶ r),
      F.mapComp f g = (compTensorLeft a f g).symm := fun f g =>
    (Iso.ext (congrArg Iso.inv (SymmetricMonoidalHomomorphism.compTensorLeft_eq a f g))).symm
  have hR : BicatSquare.tensor (BicatSquare.id (𝟙 a)) (coevPassSquare s b z) =
      (F.mapComp _ _).symm ≪≫ F.map₂Iso (coevPassSquare s b z) ≪≫ F.mapComp _ _ := by
    rw [← SymmetricMonoidalHomomorphism.compTensorLeft_eq, hmc]
    ext
    change (tensorComp _ _ _ _).hom ≫ tensorHom₂ _ _ ≫ (tensorComp _ _ _ _).inv =
      ((tensorComp _ _ _ _).hom ≫ tensorHom₂ _ _) ≫ tensorHom₂ _ _ ≫
        (tensorHom₂ _ _ ≫ (tensorComp _ _ _ _).inv)
    simp only [Category.assoc]
    erw [← reassoc_of% (HomFunctor.tensorHom₂_comp (B := M)),
      ← reassoc_of% (HomFunctor.tensorHom₂_comp (B := M))]
    simp [unitors_equal]
  simp only [hmc] at hm hR
  have hL : tensorIso (Iso.refl (𝟙 a)) (threeLayers (leftUnitorInvSwapHead b z)
        (coevPassSquare s b z) (swapHeadLeftUnitor b z).symm) =
      (comp₃TensorLeft a _ _ _).symm ≪≫
        threeLayers (compTensorLeft a _ _ ≪≫ tensorIso (Iso.refl _) (leftUnitorInvSwapHead b z))
          (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (coevPassSquare s b z))
          (tensorIso (Iso.refl (𝟙 a)) (swapHeadLeftUnitor b z).symm ≪≫
            (compTensorLeft a _ _).symm) ≪≫
        comp₃TensorLeft a _ _ _ := by
    rw [hR]
    exact (Iso.symm_self_id_assoc _ _).symm.trans
        (congrArg ((comp₃TensorLeft a _ _ _).symm ≪≫ ·) hm)
  have hT : tensorIso (Iso.refl (𝟙 a)) (scalarSlide s b z) =
      (tensorIso (Iso.refl (𝟙 a)) (comp₃TensorLeft b (leftUnitor z).inv (tensorHom s (𝟙 z))
        (leftUnitor z).hom)).symm ≪≫ tensorIso (Iso.refl (𝟙 a)) (threeLayers
          (leftUnitorInvSwapHead b z) (coevPassSquare s b z) (swapHeadLeftUnitor b z).symm) := by
    ext
    change tensorHom₂ _ _ = tensorHom₂ _ _ ≫ tensorHom₂ _ _
    rw [← HomFunctor.tensorHom₂_comp]
    simp [scalarSlide]
  rw [scalarSlideTwice, hT, hL, scalarSlide]
  generalize comp₃TensorLeft a (tensorHom (𝟙 b) (leftUnitor z).inv) _ _ = C,
    tensorIso (Iso.refl (𝟙 a)) (comp₃TensorLeft b (leftUnitor z).inv _ _) = D,
    comp₃TensorLeft a (leftUnitor (tensorObj b z)).inv _ _ = C'
  simp only [Iso.trans_assoc, Iso.self_symm_id_assoc, threeLayers_trans, coevPullSquare,
    unitPassTwice, removedUnitPassTwice, Iso.trans_symm]

/-- The layer of an inserted unit, moved through the associator. -/
theorem isCompatible_unitPass_pair (a b z : M) (hU : UnitPassSplits a b z) :
    IsCompatible
      (BicatSquare.paste (u := tensorHom (𝟙 (tensorObj a b)) (leftUnitor z).inv)
        (v := tensorHom (𝟙 a) (tensorHom (𝟙 b) (leftUnitor z).inv))
        (associatorNatThird a b (leftUnitor z).inv).symm (blockPull unit a b z))
      (leftUnitorNat (associator a b z).hom).mate
      (leftUnitorInvSwapHead (tensorObj a b) z) (unitPassTwice a b z) := by
  have hsq : unitPullSquare a b z = unitPassTwice a b z ≪≫ (λ_ _).symm := by
    have h := tensor_id_leftUnitor a (unitInsertSquare b z)
    ext
    simp only [unitInsertSquare] at h
    simp only [unitPullSquare, BicatSquare.changeEdge, unitPass, idTensorComp, unitInsertSquare]
    simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, whiskerLeftIso_hom,
      Category.assoc] at h ⊢
    have h' : (BicatSquare.tensor (BicatSquare.id (𝟙 a))
          (leftUnitorInvSwapHead b z ≪≫ (λ_ _).symm :
            BicatSquare (𝟙 (tensorObj b z)) (swapHead b unit z)
              (tensorHom (𝟙 b) (leftUnitor z).inv) (leftUnitor (tensorObj b z)).inv)).hom ≫
          (tensorId a (tensorObj b z)).hom ▷ tensorHom (𝟙 a) (leftUnitor (tensorObj b z)).inv ≫
            (λ_ (tensorHom (𝟙 a) (leftUnitor (tensorObj b z)).inv)).hom =
        (compTensorLeft a _ _ ≪≫
          tensorIso (Iso.refl _) (leftUnitorInvSwapHead b z)).hom := by
      simp only [Iso.trans_hom, Category.assoc, Iso.symm_hom] at h ⊢
      refine h.trans ?_
      simp
    clear h
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc] at h'
    rw [← h']
    generalize (tensorId a (tensorObj b z)).hom = t
    generalize (leftUnitorInvSwapHead a (tensorObj b z)).hom = W
    generalize (tensor.mapComp (Prod.mkHom (𝟙 a) (tensorHom (𝟙 b) (leftUnitor z).inv))
      (Prod.mkHom (𝟙 a) (swapHead b unit z))).inv = X₁
    generalize (tensorIso (BicatSquare.id (𝟙 a)) (leftUnitorInvSwapHead b z ≪≫
      (λ_ (leftUnitor (tensorObj b z)).inv).symm)).hom = X₂
    generalize
        (tensorComp (𝟙 a) (𝟙 (tensorObj b z)) (𝟙 a) (leftUnitor (tensorObj b z)).inv).inv = X₃
    calc
      _ = 𝟙 _ ⊗≫ (X₁ ≫ X₂ ≫ X₃) ▷ swapHead a unit (tensorObj b z) ⊗≫
            (tensorHom (𝟙 a) (𝟙 (tensorObj b z)) ◁ W ≫
              t ▷ (leftUnitor (tensorObj a (tensorObj b z))).inv) ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [whisker_exchange]; bicategory
  refine isCompatible_of_isNatural_id (associatorNatThird a b (leftUnitor z).inv) _ ?_
  rw [← hsq]
  exact hU

/-- The layer of the endomorphism, moved through the associator. -/
theorem isCompatible_coevPullSquare_pair (a b z : M) :
    IsCompatible
      (BicatSquare.paste (u := tensorHom (𝟙 (tensorObj a b)) (tensorHom s (𝟙 z)))
        (v := tensorHom (𝟙 a) (tensorHom (𝟙 b) (tensorHom s (𝟙 z))))
        (associatorNatThird a b (tensorHom s (𝟙 z))).symm (blockPull unit a b z))
      (BicatSquare.paste (blockPull unit a b z)
        (BicatSquare.tensor (BicatSquare.idSides s) (BicatSquare.id (associator a b z).hom)))
      (coevPassSquare s (tensorObj a b) z) (coevPullSquare s a b z) := by
  convert isCompatible_of_isNatural_comp (associatorNatThird a b (tensorHom s (𝟙 z)))
    (interchange s (associator a b z).hom) (blockPull_coevPull s a b z) using 2
  ext
  simp [BicatSquare.tensor, BicatSquare.idSides, BicatSquare.id]

/-- Tensoring on the left twice, on a composite of three. -/
theorem isCompatible_associatorNatThird₃ (a b : M) {p q r t : M} (f : p ⟶ q) (g : q ⟶ r)
    (h : r ⟶ t) :
    IsCompatible
      (BicatSquare.paste (u := tensorHom (𝟙 (tensorObj a b)) f)
        (v := tensorHom (𝟙 a) (tensorHom (𝟙 b) f)) (associatorNatThird a b f).symm
        (BicatSquare.paste (u := tensorHom (𝟙 (tensorObj a b)) g)
          (v := tensorHom (𝟙 a) (tensorHom (𝟙 b) g)) (associatorNatThird a b g).symm
          (associatorNatThird a b h).symm))
      (associatorNatThird a b (f ≫ g ≫ h)).symm (comp₃TensorLeft (tensorObj a b) f g h)
      (comp₃TensorLeft a _ _ _ ≪≫ tensorIso (Iso.refl _) (comp₃TensorLeft b f g h)) := by
  have k := ((isCompatible_associatorNatThird_paste a b g h).pasteLeft
    (associatorNatThird a b f).symm).trans (isCompatible_associatorNatThird_paste a b f (g ≫ h))
  convert k using 1
  have h' := HomFunctor.compTensorLeft_natural_right a (tensorHom (𝟙 b) f)
    (compTensorLeft b g h).hom
  simp only [comp₃TensorLeft, compTensorLeftTwice]
  generalize compTensorLeft b g h = A at h' ⊢
  generalize compTensorLeft b f (g ≫ h) = B
  generalize compTensorLeft a (tensorHom (𝟙 b) f)
    (tensorHom (𝟙 b) g ≫ tensorHom (𝟙 b) h) = K at h' ⊢
  generalize compTensorLeft a (tensorHom (𝟙 b) g) (tensorHom (𝟙 b) h) = L
  generalize compTensorLeft a (tensorHom (𝟙 b) f) (tensorHom (𝟙 b) (g ≫ h)) = J at h' ⊢
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Bicategory.whiskerLeft_comp, Category.assoc]
  have hs : (tensorIso (Iso.refl (𝟙 a)) (whiskerLeftIso (tensorHom (𝟙 b) f) A ≪≫ B)).hom =
      tensorHom₂ (𝟙 (𝟙 a)) (tensorHom (𝟙 b) f ◁ A.hom) ≫
        (tensorIso (Iso.refl (𝟙 a)) B).hom := by
    change tensorHom₂ _ _ = _ ≫ tensorHom₂ _ _
    rw [← HomFunctor.tensorHom₂_comp]; simp
  rw [hs, ← reassoc_of% h']
  rfl

/-- The associator square at an identity is trivial. -/
theorem isCompatible_associatorNatThird_id (a b z : M) :
    IsCompatible (BicatSquare.id (associator a b z).hom) (associatorNatThird a b (𝟙 z)).symm
      (tensorId (tensorObj a b) z).symm
      (tensorIso (Iso.refl _) (tensorId b z) ≪≫ tensorId a (tensorObj b z)).symm := by
  simp only [IsCompatible, Iso.symm_hom, Iso.trans_inv, Iso.trans_hom,
    isTransformation.associatorNat_id']
  simp
  erw [← Bicategory.whiskerLeft_comp_assoc _ (tensor.map₂ _) (tensor.map₂ _),
    ← tensor.map₂_comp, ← comp_whiskerRight (tensor.map₂ _) (tensor.map₂ _), ← tensor.map₂_comp]
  simp
  erw [tensor.map₂_id, tensor.map₂_id]
  simp

/-- The layer of a removed unit, moved through the associator. -/
theorem isCompatible_removedUnitPass_pair (a b z : M) (hU : UnitPassSplits a b z) :
    IsCompatible (u := tensorHom (𝟙 (tensorObj a b)) (leftUnitor z).hom)
      (v := tensorHom (𝟙 a) (tensorHom (𝟙 b) (leftUnitor z).hom))
      (associatorNatThird a b (leftUnitor z).hom).symm
      (BicatSquare.paste (blockPull unit a b z) (leftUnitorNat (associator a b z).hom))
      (swapHeadLeftUnitor (tensorObj a b) z).symm (removedUnitPassTwice a b z) := by
  have hmc : ∀ {p q r : M} (f : p ⟶ q) (g : q ⟶ r),
      (SymmetricMonoidalHomomorphism.leftTensoring a).mapComp f g = (compTensorLeft a f g).symm :=
    fun f g =>
    (Iso.ext (congrArg Iso.inv (SymmetricMonoidalHomomorphism.compTensorLeft_eq a f g))).symm
  have hb := (layersCancel_swapHeadLeftUnitor b z).map
    (SymmetricMonoidalHomomorphism.leftTensoring (M := M) a)
  simp only [hmc, leftTensoring_mapId] at hb
  have hab := LayersCancel.trans hb (layersCancel_swapHeadLeftUnitor a (tensorObj b z))
  refine LayersCancel.isCompatible (layersCancel_swapHeadLeftUnitor (tensorObj a b) z) hab
    (leftUnitor (tensorObj a (tensorObj b z))).counit (isCompatible_unitPass_pair a b z hU) ?_
    (isCompatible_leftUnitor_unit _)
  have hA := (isCompatible_associatorNatThird_id a b (tensorObj unit z)).trans
    ((isCompatible_associatorNatThird_symm a b (leftUnitor z).unit).trans
      (isCompatible_associatorNatThird_paste a b (leftUnitor z).hom (leftUnitor z).inv).symm)
  have e : ∀ {p q : M} {f : p ⟶ q} {g : q ⟶ p} (η : 𝟙 p ≅ f ≫ g),
      (tensorId a (tensorObj b p)).symm ≪≫ tensorIso (Iso.refl (𝟙 a))
          ((tensorId b p).symm ≪≫ tensorIso (Iso.refl _) η ≪≫ (compTensorLeft b f g).symm) ≪≫
        (compTensorLeft a (tensorHom (𝟙 b) f) (tensorHom (𝟙 b) g)).symm =
      (tensorIso (Iso.refl _) (tensorId b p) ≪≫ tensorId a (tensorObj b p)).symm ≪≫
        tensorIso (Iso.refl _) (tensorIso (Iso.refl _) η) ≪≫
          (compTensorLeftTwice a b f g).symm := by
    intro p q f g η
    ext
    simp only [compTensorLeftTwice, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
      PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
      Iso.refl_hom, Iso.refl_inv, Category.assoc]
    erw [← reassoc_of% (HomFunctor.tensorHom₂_comp (B := M)),
      ← reassoc_of% (HomFunctor.tensorHom₂_comp (B := M))]
    simp only [Category.comp_id]
    erw [← tensor.map₂_comp_assoc, ← tensor.map₂_comp_assoc, ← tensor.map₂_comp_assoc]
    simp
    erw [← tensor.map₂_comp_assoc]
    simp
  exact (congrArg (IsCompatible _ _ _) (e (leftUnitor z).unit)).mpr hA

/-- The slide of a product past the action is the two slides of its factors. -/
theorem isCompatible_scalarSlide_pair (a b z : M) (hU : UnitPassSplits a b z) :
    IsCompatible (u := tensorHom (𝟙 (tensorObj a b)) (scalarAt s z))
      (v := tensorHom (𝟙 a) (tensorHom (𝟙 b) (scalarAt s z)))
      (associatorNatThird a b (scalarAt s z)).symm (scalarNat s (associator a b z).hom)
      (scalarSlide s (tensorObj a b) z) (scalarSlideTwice s a b z) := by
  rw [scalarSlideTwice_eq]
  exact (isCompatible_associatorNatThird₃ a b _ _ _).symm.trans
    (isCompatible_threeLayers (isCompatible_unitPass_pair a b z hU)
      (isCompatible_coevPullSquare_pair s a b z) (isCompatible_removedUnitPass_pair a b z hU))

end Canon.SymmetricMonoidalBicategoryData
