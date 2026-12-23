import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.InsertLayers
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.TensorComposites

/-!
# The exchange of two inserted pairs over a composite

The two passages of inserted pairs in layers are natural in what the pairs are inserted before.

## Main results

* `pairStep_twice`: the two steps which insert two pairs last, rearranged.
* `isNatural_exchange_layers`: the exchange in layers over a composite is the two passages.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategory BicatSquare

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {P x y z w₀ : M}
  (c : unit ⟶ P)

/-- The tensor product with the 1-morphism of a pair absorbs one with its source. -/
abbrev tensorFoldLeft (g : x ⟶ y) (k : y ⟶ z) :
    tensorHom (𝟙 unit) g ≫ tensorHom c k ≅ tensorHom c (g ≫ k) :=
  tensorComp (𝟙 unit) g c k ≪≫ tensorIso (λ_ c) (Iso.refl _)

/-- Absorbing two 1-morphisms one by one is absorbing their composite. -/
theorem tensorFoldLeft_comp (h : x ⟶ y) (k : y ⟶ z) (l : z ⟶ w₀) :
    tensorHom (𝟙 unit) h ◁ (tensorFoldLeft c k l).hom ≫ (tensorFoldLeft c h (k ≫ l)).hom =
      (α_ _ _ _).inv ≫ (compTensorLeft unit h k).hom ▷ tensorHom c l ≫
        (tensorFoldLeft c (h ≫ k) l).hom ≫ tensorHom₂ (𝟙 c) (α_ h k l).hom := by
  have n₁ := HomFunctor.tensorComp_natural (𝟙 (𝟙 (unit : M))) (𝟙 h) (λ_ c).hom (𝟙 (k ≫ l))
  have n₂ := HomFunctor.tensorComp_natural (λ_ (𝟙 (unit : M))).hom (𝟙 (h ≫ k)) (𝟙 c) (𝟙 l)
  simp only [HomFunctor.tensorHom₂_id, id_whiskerRight, Category.id_comp,
    Bicategory.whiskerLeft_id, Category.comp_id] at n₁ n₂
  simp only [tensorFoldLeft, compTensorLeft, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom,
    Iso.prod_hom, Iso.refl_hom, Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  erw [reassoc_of% n₁, reassoc_of% n₂]
  rw [reassoc_of% tensorComp_assoc, Iso.inv_hom_id_assoc]
  erw [← HomFunctor.tensorHom₂_comp, ← HomFunctor.tensorHom₂_comp, ← HomFunctor.tensorHom₂_comp]
  rw [← HomFunctor.tensorHom₂_comp]
  exact congrArg _ (congrArg _ (congrArg₂ tensorHom₂ (by bicategory) (by simp)))

/-- The absorption is natural in the second 1-morphism. -/
theorem tensorFoldLeft_natural (h : x ⟶ y) {k k' : y ⟶ z} (η : k ⟶ k') :
    tensorHom (𝟙 unit) h ◁ tensorHom₂ (𝟙 c) η ≫ (tensorFoldLeft c h k').hom =
      (tensorFoldLeft c h k).hom ≫ tensorHom₂ (𝟙 c) (h ◁ η) := by
  have n := HomFunctor.tensorComp_natural (𝟙 (𝟙 (unit : M))) (𝟙 h) (𝟙 c) η
  simp only [HomFunctor.tensorHom₂_id, id_whiskerRight, Category.id_comp,
    Bicategory.whiskerLeft_id] at n
  simp only [tensorFoldLeft, Iso.trans_hom, Category.assoc, PrelaxFunctor.map₂Iso_hom,
    Iso.prod_hom, Iso.refl_hom]
  erw [reassoc_of% n, ← HomFunctor.tensorHom₂_comp, ← HomFunctor.tensorHom₂_comp]
  simp

/-- The tensor product with the second factor first, as an absorption of an identity. -/
theorem tensorSplit'_eq (h : x ⟶ y) :
    tensorSplit' c h = (tensorFoldLeft c h (𝟙 y) ≪≫ tensorIso (Iso.refl c) (ρ_ h)).symm := by
  ext
  simp
  erw [← tensor.map₂_comp_assoc]
  congr 2
  simp

/-- A composite beside the 1-morphism of a pair is split from the left. -/
theorem tensorFoldLeft_tensorSplit' (h : x ⟶ y) (k : y ⟶ z) :
    (tensorFoldLeft c h k).hom ≫ (tensorSplit' c (h ≫ k)).hom =
      tensorHom (𝟙 unit) h ◁ (tensorSplit' c k).hom ≫ (α_ _ _ _).inv ≫
        (compTensorLeft unit h k).hom ▷ tensorHom c (𝟙 z) := by
  have h₁ := tensorFoldLeft_comp c h k (𝟙 z)
  have h₂ := tensorFoldLeft_natural c h (ρ_ k).hom
  rw [tensorSplit'_eq, tensorSplit'_eq, Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq,
    ← cancel_epi (tensorHom (𝟙 (unit : M)) h ◁
      (tensorFoldLeft c k (𝟙 z) ≪≫ tensorIso (Iso.refl c) (ρ_ k)).hom)]
  simp only [Category.assoc, whiskerLeft_hom_inv_assoc]
  rw [Iso.trans_hom, Iso.trans_hom, Bicategory.whiskerLeft_comp, Category.assoc]
  erw [h₂, reassoc_of% h₁, ← HomFunctor.tensorHom₂_comp]
  simp

/-- A composite is moved to the front from the left. -/
theorem insertMove_comp_left (h : x ⟶ y) (k : y ⟶ z) :
    (leftUnitor x).inv ◁ (tensorFoldLeft c h k).hom ≫ (insertMove c (h ≫ k)).hom =
      𝟙 _ ⊗≫ (leftUnitorNat h).mate.inv ▷ tensorHom c k ⊗≫ h ◁ (insertMove c k).hom ⊗≫ 𝟙 _ := by
  have e : (leftUnitorNat (h ≫ k)).mate = BicatSquare.changeSides (Iso.refl _)
      (compTensorLeft unit h k)
      (BicatSquare.comp (leftUnitorNat h).mate (leftUnitorNat k).mate) := by
    rw [isTransformation.leftUnitorNat_comp', BicatSquare.mate_changeSides, BicatSquare.mate_comp]
  have hs := tensorFoldLeft_tensorSplit' c h k
  simp only [insertMove, e]
  generalize tensorFoldLeft c h k = F, tensorSplit' c (h ≫ k) = S, tensorSplit' c k = S',
    compTensorLeft (unit : M) h k = T, (leftUnitorNat h).mate = m,
    (leftUnitorNat k).mate = n at hs ⊢
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ (leftUnitor x).inv ◁ (F.hom ≫ S.hom) ⊗≫
          (leftUnitor x).inv ◁ T.inv ▷ tensorHom c (𝟙 z) ⊗≫
          m.inv ▷ (tensorHom (𝟙 unit) k ≫ tensorHom c (𝟙 z)) ⊗≫
          h ◁ n.inv ▷ tensorHom c (𝟙 z) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ ((leftUnitor x).inv ≫ tensorHom (𝟙 unit) h) ◁ S'.hom ⊗≫
          (leftUnitor x).inv ◁ (T.hom ≫ T.inv) ▷ tensorHom c (𝟙 z) ⊗≫
          m.inv ▷ (tensorHom (𝟙 unit) k ≫ tensorHom c (𝟙 z)) ⊗≫
          h ◁ n.inv ▷ tensorHom c (𝟙 z) ⊗≫ 𝟙 _ := by
      rw [hs]; bicategory
    _ = 𝟙 _ ⊗≫ (((leftUnitor x).inv ≫ tensorHom (𝟙 unit) h) ◁ S'.hom ≫
          m.inv ▷ (tensorHom (𝟙 unit) k ≫ tensorHom c (𝟙 z))) ⊗≫
          h ◁ n.inv ▷ tensorHom c (𝟙 z) ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- Moving to the front is natural. -/
theorem insertMove_natural {h h' : x ⟶ y} (η : h ⟶ h') :
    (leftUnitor x).inv ◁ tensorHom₂ (𝟙 c) η ≫ (insertMove c h').hom =
      (insertMove c h).hom ≫ η ▷ ((leftUnitor y).inv ≫ tensorHom c (𝟙 y)) := by
  have hs : tensorHom₂ (𝟙 c) η ≫ (tensorSplit' c h').hom =
      (tensorSplit' c h).hom ≫ tensorHom₂ (𝟙 (𝟙 (unit : M))) η ▷ tensorHom c (𝟙 y) := by
    have n := HomFunctor.tensorComp_natural (𝟙 (𝟙 (unit : M))) η (𝟙 c) (𝟙 (𝟙 y))
    simp only [HomFunctor.tensorHom₂_id, id_whiskerRight, Bicategory.whiskerLeft_id,
      Category.id_comp, Category.comp_id] at n
    rw [Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    simp only [Iso.trans_hom, Category.assoc, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]
    erw [reassoc_of% n, ← HomFunctor.tensorHom₂_comp, ← HomFunctor.tensorHom₂_comp]
    simp
  have hm : (leftUnitor x).inv ◁ tensorHom₂ (𝟙 (𝟙 (unit : M))) η ≫
      (leftUnitorNat h').mate.inv = (leftUnitorNat h).mate.inv ≫ η ▷ (leftUnitor y).inv := by
    have k := BicatSquare.mate_natural _ _ _ _ (isTransformation.leftUnitorNat_natural η)
    rw [Iso.comp_inv_eq, Category.assoc, k, Iso.inv_hom_id_assoc]
  simp only [insertMove, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc]
  rw [← Bicategory.whiskerLeft_comp_assoc]
  erw [hs]
  simp only [Bicategory.whiskerLeft_comp, Category.assoc, associator_inv_naturality_middle_assoc]
  rw [← comp_whiskerRight_assoc, hm]
  simp

/-- A composite is moved to the front from the right. -/
theorem insertFold_eq (n : x ⟶ y) (k : y ⟶ z) :
    (insertFold c n k).hom =
      𝟙 _ ⊗≫ (insertMove c n).hom ▷ tensorHom (𝟙 P) k ⊗≫
        (n ≫ (leftUnitor y).inv) ◁ (interchange c k).hom ⊗≫
        n ◁ (leftUnitorNat k).mate.inv ▷ tensorHom c (𝟙 z) ⊗≫ 𝟙 _ := by
  let X : BicatSquare n k n k := Iso.refl (n ≫ k)
  have h := isNatural_insertMove c X
  have a₁ := insertMove_comp_left c n k
  have hX : (BicatSquare.tensor (BicatSquare.id c) X).hom =
      (tensorFold c n k).hom ≫ (tensorFoldLeft c n k).inv := by
    simp [X]
    erw [← tensor.map₂_comp_assoc]
    congr 3
    simp
  simp only [BicatSquare.IsNatural] at h
  change (leftUnitor x).inv ◁ (tensorFold c n k).hom ≫ (insertMove c (n ≫ k)).hom = _
  rw [← Category.id_comp (insertMove c (n ≫ k)).hom,
    ← whiskerLeft_inv_hom (leftUnitor x).inv (tensorFoldLeft c n k), Category.assoc, a₁,
    ← Bicategory.whiskerLeft_comp_assoc, ← hX]
  calc
    _ = 𝟙 _ ⊗≫ ((BicatSquare.comp (leftUnitorNat n).mate.symm
          (BicatSquare.tensor (BicatSquare.id c) X)).hom ≫ n ◁ (insertMove c k).hom) ⊗≫ 𝟙 _ := by
      dsimp [whiskerLeftIso, whiskerRightIso]; bicategory
    _ = _ := by
      rw [← h]; simp only [X]; dsimp [whiskerLeftIso, whiskerRightIso]; bicategory

/-- Two inserted units are moved behind a 1-morphism. -/
abbrev unitsMove (h : x ⟶ y) :
    ((leftUnitor x).inv ≫ (leftUnitor (tensorObj unit x)).inv) ≫
        tensorHom (𝟙 unit) (tensorHom (𝟙 unit) h) ≅
      h ≫ (leftUnitor y).inv ≫ (leftUnitor (tensorObj unit y)).inv :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ (leftUnitorNat (tensorHom (𝟙 unit) h)).mate.symm ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (leftUnitorNat h).mate.symm _ ≪≫ α_ _ _ _

/-- The exchange of two inserted units is natural. -/
theorem isNatural_unitExchange (h : x ⟶ y) :
    BicatSquare.IsNatural
      (BicatSquare.comp (unitExchange x) (swapHeadNat (𝟙 unit) (𝟙 unit) h))
      (BicatSquare.comp (BicatSquare.id h) (unitExchange y))
      (unitsMove h).hom (unitsMove h).hom := by
  let η : tensorHom (𝟙 (unit : M)) (leftUnitor x).inv ≫ tensorHom (𝟙 unit) (tensorHom (𝟙 unit) h) ≅
      tensorHom (𝟙 unit) h ≫ tensorHom (𝟙 unit) (leftUnitor y).inv :=
    (BicatSquare.tensor (BicatSquare.id (𝟙 (unit : M))) (leftUnitorNat h).mate).symm
  have h₁ : BicatSquare.IsNatural
      (BicatSquare.comp (unitInsertSquare unit x) (swapHeadNat (𝟙 unit) (𝟙 unit) h))
      (BicatSquare.comp (BicatSquare.id (tensorHom (𝟙 unit) h)) (unitInsertSquare unit y))
      η.hom (leftUnitorNat (tensorHom (𝟙 unit) h)).mate.inv := by
    have k := ((leftUnitorInvSwapHead_natural (𝟙 (unit : M)) h).trans
      (BicatSquare.isCompatible_id_paste _).symm).rotate
    convert k using 1
    · rfl
    all_goals rfl
  let ch : ((leftUnitor x).inv ≫ tensorHom (𝟙 unit) (leftUnitor x).inv) ≫
      tensorHom (𝟙 unit) (tensorHom (𝟙 unit) h) ≅
      h ≫ (leftUnitor y).inv ≫ tensorHom (𝟙 unit) (leftUnitor y).inv :=
    α_ _ _ _ ≪≫ whiskerLeftIso _ η ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (leftUnitorNat h).mate.symm _ ≪≫ α_ _ _ _
  have h₂ : BicatSquare.IsNatural
      (BicatSquare.comp (BicatSquare.comp (BicatSquare.id (leftUnitor x).inv)
        (unitInsertSquare unit x)) (swapHeadNat (𝟙 unit) (𝟙 unit) h))
      (BicatSquare.comp (BicatSquare.id h)
        (BicatSquare.comp (BicatSquare.id (leftUnitor y).inv) (unitInsertSquare unit y)))
      ch.hom (unitsMove h).hom := by
    have k₁ := (BicatSquare.isNatural_comp_assoc (BicatSquare.id (leftUnitor x).inv)
      (unitInsertSquare unit x) (swapHeadNat (𝟙 unit) (𝟙 unit) h)).trans
      ((BicatSquare.isNatural_refl _).comp h₁)
    have k₂ := BicatSquare.IsNatural.inv_cells (p := α_ _ _ _) (q := α_ _ _ _)
      (BicatSquare.isNatural_comp_assoc (BicatSquare.id (leftUnitor x).inv)
        (BicatSquare.id (tensorHom (𝟙 unit) h)) (unitInsertSquare unit y))
    have k₃ := (BicatSquare.isNatural_id (leftUnitorNat h).mate.inv).comp
      (BicatSquare.isNatural_refl (unitInsertSquare unit y))
    have k₄ := BicatSquare.isNatural_comp_assoc (BicatSquare.id h)
      (BicatSquare.id (leftUnitor y).inv) (unitInsertSquare unit y)
    rw [BicatSquare.id_comp] at k₂
    rw [BicatSquare.id_comp] at k₄
    convert ((k₁.trans k₂).trans k₃).trans k₄ using 1
    all_goals simp [ch]
  simp only [unitExchange]
  rw [BicatSquare.comp_changeSides_left, BicatSquare.comp_changeSides_right]
  refine h₂.changeSides ?_ (by simp)
  have k := isCompatible_leftUnitorNat_mate_squares (leftUnitorNat h).mate
  simp only [BicatSquare.IsCompatible] at k
  simp only [ch, η, unitsMove]
  generalize (leftUnitorNat (leftUnitor x).inv).mate = Lx,
    (leftUnitorNat (leftUnitor y).inv).mate = Ly,
    (leftUnitorNat (tensorHom (𝟙 (unit : M)) h)).mate = m',
    (leftUnitorNat h).mate = m at k ⊢
  have k' : whiskerLeftIso h Ly ≪≫
      BicatSquare.paste m (BicatSquare.tensor (BicatSquare.id (𝟙 (unit : M))) m) =
      BicatSquare.paste m m' ≪≫ whiskerRightIso Lx _ := by
    ext; exact k
  have k'' := (congrArg Iso.inv k').symm
  simpa [unitors_equal] using k''

/-- The 1-morphism of a pair changes places with a composite. -/
abbrev coevSwap (n : x ⟶ y) (k : y ⟶ z) :
    tensorHom c n ≫ tensorHom (𝟙 P) k ≅ tensorHom (𝟙 unit) (n ≫ k) ≫ tensorHom c (𝟙 z) :=
  tensorFold c n k ≪≫ tensorSplit' c (n ≫ k)

/-- The 1-morphisms of two pairs change places with a composite. -/
abbrev coevSwapTwice (n : x ⟶ y) (k : y ⟶ z) :
    tensorHom c (tensorHom c n) ≫ tensorHom (𝟙 P) (tensorHom (𝟙 P) k) ≅
      tensorHom (𝟙 unit) (tensorHom (𝟙 unit) (n ≫ k)) ≫ tensorHom c (tensorHom c (𝟙 z)) :=
  tensorComp c _ (𝟙 P) _ ≪≫ tensorIso (ρ_ c ≪≫ (λ_ c).symm) (coevSwap c n k) ≪≫
    (tensorComp (𝟙 unit) _ c _).symm

/-- The exchange of the 1-morphisms of two pairs is natural. -/
theorem isNatural_coevSwapTwice (n : x ⟶ y) (k : y ⟶ z) :
    BicatSquare.IsNatural
      (BicatSquare.comp (swapHeadNat c c n) (swapHeadNat (𝟙 P) (𝟙 P) k))
      (BicatSquare.comp (swapHeadNat (𝟙 unit) (𝟙 unit) (n ≫ k)) (swapHeadNat c c (𝟙 z)))
      (coevSwapTwice c n k).hom (coevSwapTwice c n k).hom := by
  let A := tensorComp c (tensorHom c n) (𝟙 P) (tensorHom (𝟙 P) k) ≪≫
    tensorIso (Iso.refl _) (tensorComp c n (𝟙 P) k)
  let B := tensorComp (𝟙 unit) (tensorHom (𝟙 unit) (n ≫ k)) c (tensorHom c (𝟙 z)) ≪≫
    tensorIso (Iso.refl _) (tensorComp (𝟙 unit) (n ≫ k) c (𝟙 z))
  have h₁ : BicatSquare.IsNatural
      (BicatSquare.comp (swapHeadNat c c n) (swapHeadNat (𝟙 P) (𝟙 P) k))
      (swapHeadNat (c ≫ 𝟙 _) (c ≫ 𝟙 _) (n ≫ k)) A.hom A.hom := by
    rw [swapHeadNat_comp]
    exact BicatSquare.isNatural_changeSides _ A A
  have h₂ := swapHeadNat_natural ((ρ_ c).hom ≫ (λ_ c).inv) ((ρ_ c).hom ≫ (λ_ c).inv)
    (ρ_ (n ≫ k)).inv
  have h₃ : BicatSquare.IsNatural (swapHeadNat (𝟙 _ ≫ c) (𝟙 _ ≫ c) ((n ≫ k) ≫ 𝟙 z))
      (BicatSquare.comp (swapHeadNat (𝟙 unit) (𝟙 unit) (n ≫ k)) (swapHeadNat c c (𝟙 z)))
      B.inv B.inv := by
    rw [swapHeadNat_comp]
    exact (BicatSquare.isNatural_changeSides _ B B).inv_cells
  convert (h₁.trans h₂).trans h₃ using 1
  all_goals
    simp [A, B]
    erw [← tensor.map₂_comp_assoc, ← tensor.map₂_comp_assoc, ← tensor.map₂_comp_assoc]
    congr 3
    · simp
    · simp

/-- Absorptions beside both pairs pass the exchange of their 1-morphisms. -/
theorem tensorFold_coevSwapTwice {v : M} (n : x ⟶ y) (k : y ⟶ z) (l : tensorObj P z ⟶ v) :
    tensorHom c (tensorHom c n) ◁ (compTensorLeft P (tensorHom (𝟙 P) k) l).hom ≫
        (tensorFold c (tensorHom c n) (tensorHom (𝟙 P) k ≫ l)).hom ≫
        tensorHom₂ (𝟙 c)
          ((α_ _ _ _).inv ≫ (coevSwap c n k).hom ▷ l ≫ (α_ _ _ _).hom) =
      (α_ _ _ _).inv ≫ (coevSwapTwice c n k).hom ▷ tensorHom (𝟙 P) l ≫ (α_ _ _ _).hom ≫
        tensorHom (𝟙 unit) (tensorHom (𝟙 unit) (n ≫ k)) ◁
          (tensorFold c (tensorHom c (𝟙 z)) l).hom ≫
        (tensorFoldLeft c (tensorHom (𝟙 unit) (n ≫ k)) (tensorHom c (𝟙 z) ≫ l)).hom := by
  have e := exchange_tensorComp c (tensorHom c n) (𝟙 P) (tensorHom (𝟙 P) k) (𝟙 unit)
    (tensorHom (𝟙 unit) (n ≫ k)) c (tensorHom c (𝟙 z)) (𝟙 P) l (ρ_ c ≪≫ (λ_ c).symm)
    (coevSwap c n k)
  have n₁ := HomFunctor.tensorComp_natural (𝟙 (𝟙 (unit : M)))
    (𝟙 (tensorHom (𝟙 (unit : M)) (n ≫ k))) (ρ_ c).hom (𝟙 (tensorHom c (𝟙 z) ≫ l))
  have n₂ := HomFunctor.tensorComp_natural (𝟙 c) (𝟙 (tensorHom c n))
    (λ_ (𝟙 P)).hom (𝟙 (tensorHom (𝟙 P) k ≫ l))
  simp only [HomFunctor.tensorHom₂_id, id_whiskerRight, Category.id_comp,
    Bicategory.whiskerLeft_id, Category.comp_id] at n₁ n₂
  simp only [tensorFold, tensorFoldLeft, compTensorLeft, coevSwapTwice, Iso.trans_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Bicategory.whiskerLeft_comp,
    Category.assoc] at e ⊢
  erw [reassoc_of% n₁, reassoc_of% n₂, reassoc_of% e]
  rw [Iso.inv_hom_id_assoc]
  erw [← HomFunctor.tensorHom₂_comp, ← HomFunctor.tensorHom₂_comp, ← HomFunctor.tensorHom₂_comp]
  rw [← HomFunctor.tensorHom₂_comp]
  exact congrArg _ (congrArg _ (congrArg₂ tensorHom₂
    (by simp only [Iso.symm_hom]; bicategory) (by simp)))

/-- The layers of the second pair, as one step. -/
theorem layersSecond_eq {a b : M} (c : unit ⟶ tensorObj a b) (z : M) :
    layersSecond c z =
      pairStep c (leftUnitor z).inv (tensorHom c (𝟙 z)) (associator a b z).hom := by
  have e := insertFold_eq c (tensorHom c (𝟙 z)) (associator a b z).hom
  simp only [pairStep]
  generalize insertFold c (tensorHom c (𝟙 z)) (associator a b z).hom = F at e ⊢
  ext
  simp only [layersSecond, bicategoricalIsoComp, Iso.trans_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, e, insertMove]
  generalize tensorSplit' c (tensorHom c (𝟙 z)) = S,
    (leftUnitorNat (tensorHom c (𝟙 z))).mate = m, (leftUnitorNat (associator a b z).hom).mate = m',
    interchange c (associator a b z).hom = I
  dsimp [BicategoricalCoherence.iso, whiskerLeftIso, whiskerRightIso]
  bicategory

/-- A staircase of two insertions, abstractly: an absorption, the moves of both, and the exchange of
the inner move with the outer one. -/
theorem staircase_eq {B : Type u} [Bicategory.{w, v} B]
    {s₀ x₀ x₁ x₂ q q₂ q₃ p₁ p₂ p₃ p₄ z₀ z₁ z₂ : B}
    (U : s₀ ⟶ x₀) {lx : x₀ ⟶ x₁} {lx' : x₁ ⟶ x₂} {C : x₂ ⟶ p₁} {K : p₁ ⟶ p₂} {A : p₂ ⟶ p₃}
    (A' : p₃ ⟶ p₄) {K' : p₁ ⟶ p₃} {cn : x₁ ⟶ q} {k' : q ⟶ q₂} (a₀ : q₂ ⟶ q₃) {H : q₃ ⟶ p₃}
    {C₁ C₂ : x₂ ⟶ p₃} {h : x₁ ⟶ z₁} {h' : x₂ ⟶ z₂} {lz' : z₁ ⟶ z₂} {lz : z₀ ⟶ z₁} {nk : x₀ ⟶ z₀}
    {c₁ : z₁ ⟶ q₂} {C₀ : z₂ ⟶ p₂} {Ck : z₂ ⟶ p₃} (G : K ≫ A ≅ K') (f₁ : C ≫ K' ≅ C₁)
    (τ : C₁ ⟶ C₂) (L : h' ≫ Ck ≅ C₂) (Sg : C ≫ K ≅ h' ≫ C₀) (f₀ : C₀ ≫ A ≅ Ck)
    (m : lx' ≫ h' ⟶ h ≫ lz') (I : lz' ≫ Ck ⟶ (c₁ ≫ a₀) ≫ H) (S : cn ≫ k' ≅ h ≫ c₁)
    (m' : lx ≫ h ⟶ nk ≫ lz)
    (he : C ◁ G.hom ≫ f₁.hom ≫ τ =
      (α_ _ _ _).inv ≫ Sg.hom ▷ A ≫ (α_ _ _ _).hom ≫ h' ◁ f₀.hom ≫ L.hom) :
    𝟙 ((U ≫ lx ≫ lx') ≫ C ≫ K ≫ A ≫ A') ⊗≫
        (U ≫ lx ≫ lx') ◁ (C ◁ G.hom ≫ f₁.hom ≫ τ) ▷ A' ⊗≫
        (U ≫ lx ≫ lx') ◁ L.inv ▷ A' ⊗≫ (U ≫ lx) ◁ m ▷ (Ck ≫ A') ⊗≫
        (U ≫ lx ≫ h) ◁ I ▷ A' ⊗≫ (U ≫ lx) ◁ S.inv ▷ (a₀ ≫ H ≫ A') ⊗≫
        (U ≫ lx) ◁ S.hom ▷ (a₀ ≫ H ≫ A') ⊗≫ U ◁ m' ▷ (c₁ ≫ a₀ ≫ H ≫ A') ⊗≫
        𝟙 ((U ≫ nk) ≫ lz ≫ c₁ ≫ a₀ ≫ H ≫ A') =
      𝟙 ((U ≫ lx ≫ lx') ≫ C ≫ K ≫ A ≫ A') ⊗≫
        (U ≫ lx ≫ lx') ◁ Sg.hom ▷ (A ≫ A') ⊗≫ (U ≫ lx) ◁ m ▷ (C₀ ≫ A ≫ A') ⊗≫
        U ◁ m' ▷ (lz' ≫ C₀ ≫ A ≫ A') ⊗≫ (U ≫ nk ≫ lz) ◁ (lz' ◁ f₀.hom ≫ I) ▷ A' ⊗≫
        𝟙 ((U ≫ nk) ≫ lz ≫ c₁ ≫ a₀ ≫ H ≫ A') := by
  rw [he]
  calc
    _ = 𝟙 _ ⊗≫ (U ≫ lx ≫ lx') ◁ Sg.hom ▷ (A ≫ A') ⊗≫
          (U ≫ lx) ◁ (lx' ≫ h') ◁ f₀.hom ▷ A' ⊗≫ (U ≫ lx ≫ lx') ◁ (L.hom ≫ L.inv) ▷ A' ⊗≫
          (U ≫ lx) ◁ m ▷ (Ck ≫ A') ⊗≫ (U ≫ lx ≫ h) ◁ I ▷ A' ⊗≫
          (U ≫ lx) ◁ (S.inv ≫ S.hom) ▷ (a₀ ≫ H ≫ A') ⊗≫ U ◁ m' ▷ (c₁ ≫ a₀ ≫ H ≫ A') ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ (U ≫ lx ≫ lx') ◁ Sg.hom ▷ (A ≫ A') ⊗≫
          (U ≫ lx) ◁ ((lx' ≫ h') ◁ f₀.hom ≫ m ▷ Ck) ▷ A' ⊗≫ (U ≫ lx ≫ h) ◁ I ▷ A' ⊗≫
          U ◁ m' ▷ (c₁ ≫ a₀ ≫ H ≫ A') ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id, Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ (U ≫ lx ≫ lx') ◁ Sg.hom ▷ (A ≫ A') ⊗≫ (U ≫ lx) ◁ m ▷ (C₀ ≫ A ≫ A') ⊗≫
          U ◁ ((lx ≫ h) ◁ (lz' ◁ f₀.hom ≫ I) ≫ m' ▷ ((c₁ ≫ a₀) ≫ H)) ▷ A' ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- Two pairs inserted one after the other are inserted after what they precede. -/
theorem pairStep_twice {a b s : M} (c : unit ⟶ tensorObj a b) (U : s ⟶ x) (n : x ⟶ y)
    (k : y ⟶ z) :
    (whiskerRightIso (α_ U (leftUnitor x).inv (leftUnitor (tensorObj unit x)).inv).symm _ ≪≫
        whiskerLeftIso _ (whiskerLeftIso (tensorHom c (tensorHom c n))
          ((α_ _ _ _).symm ≪≫ whiskerRightIso (compTensorLeft (tensorObj a b)
            (tensorHom (𝟙 (tensorObj a b)) k) (associator a b z).hom)
              (associator a b (tensorObj a (tensorObj b z))).hom))).hom ≫
      (pairStep c (U ≫ (leftUnitor x).inv) (tensorHom c n)
          (tensorHom (𝟙 (tensorObj a b)) k ≫ (associator a b z).hom) ≪≫
        whiskerRightIso (pairStep c U n k) _ ≪≫ α_ _ _ _).hom =
      𝟙 _ ⊗≫ (U ≫ (leftUnitor x).inv ≫ (leftUnitor (tensorObj unit x)).inv) ◁
          (coevSwapTwice c n k).hom ▷
            (tensorHom (𝟙 (tensorObj a b)) (associator a b z).hom ≫
              (associator a b (tensorObj a (tensorObj b z))).hom) ⊗≫
        U ◁ (unitsMove (n ≫ k)).hom ▷ (tensorHom c (tensorHom c (𝟙 z)) ≫
          tensorHom (𝟙 (tensorObj a b)) (associator a b z).hom ≫
            (associator a b (tensorObj a (tensorObj b z))).hom) ⊗≫
        (U ≫ n ≫ k) ◁ (layersSecond c z).hom ⊗≫ 𝟙 _ := by
  let h := tensorHom (𝟙 (unit : M)) (n ≫ k)
  let k₀ := tensorHom c (𝟙 z) ≫ (associator a b z).hom
  let T : tensorHom c n ≫ tensorHom (𝟙 (tensorObj a b)) k ≫ (associator a b z).hom ≅ h ≫ k₀ :=
    (α_ _ _ _).symm ≪≫ whiskerRightIso (coevSwap c n k) _ ≪≫ α_ _ _ _
  have e₁ := insertMove_natural c T.hom
  have e₂ := insertMove_comp_left c h k₀
  have e₃ := tensorFold_coevSwapTwice c n k (associator a b z).hom
  have e₄ : (insertFold c n k).hom = (leftUnitor x).inv ◁ (coevSwap c n k).hom ≫
      (α_ _ _ _).inv ≫ (leftUnitorNat (n ≫ k)).mate.inv ▷ tensorHom c (𝟙 z) ≫ (α_ _ _ _).hom := by
    simp
  have hT : tensorHom₂ (𝟙 c) ((α_ _ _ _).inv ≫ (coevSwap c n k).hom ▷ (associator a b z).hom ≫
      (α_ _ _ _).hom) = tensorHom₂ (𝟙 c) T.hom := rfl
  have e₁' : (insertMove c
      (tensorHom c n ≫ tensorHom (𝟙 (tensorObj a b)) k ≫ (associator a b z).hom)).hom =
      ((leftUnitor (tensorObj unit x)).inv ◁ tensorHom₂ (𝟙 c) T.hom ≫
        (insertMove c (h ≫ k₀)).hom) ≫ T.inv ▷ _ := by
    rw [e₁, Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight,
      Category.comp_id]
  have e₂' : (insertMove c (h ≫ k₀)).hom =
      (leftUnitor (tensorObj unit x)).inv ◁ (tensorFoldLeft c h k₀).inv ≫
        (𝟙 _ ⊗≫ (leftUnitorNat h).mate.inv ▷ tensorHom c k₀ ⊗≫ h ◁ (insertMove c k₀).hom ⊗≫
          𝟙 _) := by
    rw [← e₂, whiskerLeft_inv_hom_assoc]
  rw [hT] at e₃
  rw [layersSecond_eq]
  simp only [pairStep, unitsMove]
  generalize hF₁ : insertFold c (tensorHom c n)
    (tensorHom (𝟙 (tensorObj a b)) k ≫ (associator a b z).hom) = F₁
  generalize hF₀ : insertFold c (tensorHom c (𝟙 z)) (associator a b z).hom = F₀
  generalize insertFold c n k = F at e₄ ⊢
  generalize compTensorLeft (tensorObj a b) (tensorHom (𝟙 (tensorObj a b)) k)
      (associator a b z).hom = G,
    coevSwapTwice c n k = Sg, (leftUnitorNat (tensorHom (𝟙 (unit : M)) (n ≫ k))).mate = m,
    (leftUnitorNat (n ≫ k)).mate = m' at e₂' e₃ e₄ ⊢
  have d₁ : F₁.hom = (leftUnitor (tensorObj unit x)).inv ◁ (tensorFold c (tensorHom c n)
      (tensorHom (𝟙 (tensorObj a b)) k ≫ (associator a b z).hom)).hom ≫
        (insertMove c (tensorHom c n ≫
          tensorHom (𝟙 (tensorObj a b)) k ≫ (associator a b z).hom)).hom := by
    rw [← hF₁]; rfl
  have d₀ : F₀.hom = (leftUnitor (tensorObj unit z)).inv ◁
      (tensorFold c (tensorHom c (𝟙 z)) (associator a b z).hom).hom ≫
        (insertMove c k₀).hom := by
    rw [← hF₀]; rfl
  simp only [bicategoricalIsoComp, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom]
  rw [d₁, d₀, e₁', e₂', e₄]
  generalize insertMove c k₀ = I₀,
    tensorFoldLeft c h k₀ = L,
    tensorFold c (tensorHom c (𝟙 z)) (associator a b z).hom = f₀,
    tensorFold c (tensorHom c n)
      (tensorHom (𝟙 (tensorObj a b)) k ≫ (associator a b z).hom) = f₁
    at e₃ ⊢
  have hT' : T.inv = (α_ _ _ _).inv ≫ (coevSwap c n k).inv ▷ _ ≫ (α_ _ _ _).hom := by simp [T]
  rw [hT']
  generalize coevSwap c n k = S, tensorHom₂ (𝟙 c) T.hom = τ at e₃ ⊢
  simp only [h, k₀] at *
  have key := staircase_eq U (associator a b (tensorObj a (tensorObj b z))).hom
    (associator a b z).hom G f₁ τ L Sg f₀ m.inv I₀.hom S m'.inv e₃
  dsimp [BicategoricalCoherence.iso, whiskerLeftIso, whiskerRightIso]
  refine Eq.trans ?_ (Eq.trans (congrArg (fun t => 𝟙 _ ⊗≫ t ⊗≫ 𝟙 _) key) ?_) <;> bicategory

/-- The exchange of two inserted pairs in layers, over a composite, is their two passages. -/
theorem isNatural_exchange_layers {a b s : M} (c : unit ⟶ tensorObj a b) (U : s ⟶ x) (n : x ⟶ y)
    (k : y ⟶ z) (hU : UnitPassSplits a b z) :
    BicatSquare.IsNatural
      (BicatSquare.comp
        (BicatSquare.changeSides (α_ _ _ _).symm (α_ _ _ _).symm
          (BicatSquare.comp (BicatSquare.id U) (unitExchange x)))
        (BicatSquare.comp (swapHeadNat c c n)
          (BicatSquare.changeSides
            ((α_ _ _ _).symm ≪≫ whiskerRightIso (compTensorLeft (tensorObj a b) _ _) _)
            ((α_ _ _ _).symm ≪≫ whiskerRightIso (compTensorLeft (tensorObj a b) _ _) _)
            (BicatSquare.comp
              (swapHeadNat (𝟙 (tensorObj a b)) (𝟙 (tensorObj a b)) k) (pairExchange a b z)))))
      (BicatSquare.comp (BicatSquare.id (U ≫ n ≫ k)) (twoPairsPass c z))
      (pairStep c (U ≫ (leftUnitor x).inv) (tensorHom c n)
          (tensorHom (𝟙 (tensorObj a b)) k ≫ (associator a b z).hom) ≪≫
        whiskerRightIso (pairStep c U n k) _ ≪≫ α_ _ _ _).hom
      (pairStep c (U ≫ (leftUnitor x).inv) (tensorHom c n)
          (tensorHom (𝟙 (tensorObj a b)) k ≫ (associator a b z).hom) ≪≫
        whiskerRightIso (pairStep c U n k) _ ≪≫ α_ _ _ _).hom := by
  let P := tensorObj a b
  let Y := BicatSquare.comp (unitExchange z)
    (BicatSquare.comp (swapHeadNat c c (𝟙 z)) (pairExchange a b z))
  let N₀ := swapHeadNat (𝟙 (unit : M)) (𝟙 unit) (n ≫ k)
  let N₁ := swapHeadNat c c (𝟙 z)
  let K := swapHeadNat (𝟙 P) (𝟙 P) k
  let E := pairExchange a b z
  have g₁ := (BicatSquare.IsNatural.inv_cells (p := α_ _ _ _) (q := α_ _ _ _)
      (BicatSquare.isNatural_comp_assoc (swapHeadNat c c n) K E)).trans
    (((isNatural_coevSwapTwice c n k).comp (BicatSquare.isNatural_refl E)).trans
      (BicatSquare.isNatural_comp_assoc N₀ N₁ E))
  have g₂ := ((BicatSquare.isNatural_refl (unitExchange x)).comp g₁).trans
    (BicatSquare.IsNatural.inv_cells (p := α_ _ _ _) (q := α_ _ _ _)
      (BicatSquare.isNatural_comp_assoc (unitExchange x) N₀ (BicatSquare.comp N₁ E)))
  have g₃ := (g₂.trans ((isNatural_unitExchange (n ≫ k)).comp
      (BicatSquare.isNatural_refl (BicatSquare.comp N₁ E)))).trans
    (BicatSquare.isNatural_comp_assoc (BicatSquare.id (n ≫ k)) (unitExchange z)
      (BicatSquare.comp N₁ E))
  have g₄ := (BicatSquare.isNatural_comp_assoc (BicatSquare.id U) (unitExchange x)
      (BicatSquare.comp (swapHeadNat c c n) (BicatSquare.comp K E))).trans
    (((BicatSquare.isNatural_refl (BicatSquare.id U)).comp g₃).trans
      (BicatSquare.IsNatural.inv_cells (p := α_ _ _ _) (q := α_ _ _ _)
        (BicatSquare.isNatural_comp_assoc (BicatSquare.id U) (BicatSquare.id (n ≫ k)) Y)))
  rw [BicatSquare.id_comp] at g₄
  have g₅ := (BicatSquare.isNatural_refl (BicatSquare.id (U ≫ n ≫ k))).comp
    (BicatSquare.isNatural_changeSides Y (layersSecond c z) (layersSecond c z))
  rw [← twoPairsPass_eq c z hU] at g₅
  have g₆ := g₄.trans g₅
  simp only [K, E] at g₆
  clear g₁ g₂ g₃ g₄ g₅
  generalize BicatSquare.comp (BicatSquare.id U) (unitExchange x) = A₀,
    BicatSquare.comp (swapHeadNat (𝟙 (tensorObj a b)) (𝟙 (tensorObj a b)) k)
      (pairExchange a b z) = C₀ at g₆ ⊢
  rw [BicatSquare.comp_changeSides_right, BicatSquare.comp_changeSides_left,
    BicatSquare.comp_changeSides_right, BicatSquare.changeSides_changeSides,
    ← BicatSquare.changeSides_refl (BicatSquare.comp (BicatSquare.id (U ≫ n ≫ k)) _)]
  refine g₆.changeSides ?_ ?_
  all_goals
    rw [Iso.refl_hom, Category.comp_id]
    refine (Eq.trans ?_ ((pairStep_twice c U n k).trans ?_))
    · generalize compTensorLeft (tensorObj a b) (tensorHom (𝟙 (tensorObj a b)) k)
        (associator a b z).hom = G,
        pairStep c (U ≫ (leftUnitor x).inv) (tensorHom c n)
          (tensorHom (𝟙 (tensorObj a b)) k ≫ (associator a b z).hom) = P₂,
        pairStep c U n k = P₁
      dsimp [whiskerLeftIso, whiskerRightIso]
      bicategory
    generalize coevSwapTwice c n k = Sg, unitsMove (n ≫ k) = m, layersSecond c z = Ls
    bicategory

end Canon.SymmetricMonoidalBicategoryData
