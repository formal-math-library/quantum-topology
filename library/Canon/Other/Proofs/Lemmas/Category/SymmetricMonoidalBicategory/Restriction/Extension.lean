import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.ArrowPairReflection
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Restriction.ExtensionSquares

/-!
# Extension of a transformation along evaluation in a model

When evaluation in a model is a biequivalence, the comparison cells of the extended components
are compatible: each is one factor in a naturality equation along the chosen 1-morphisms whose
other factors are compatible. So every transformation of restricted homomorphisms is isomorphic to
the restriction of one.

## Main results

* `SymmetricMonoidalPresentation.Free.exists_restrictTransformation_iso`: restriction along
  evaluation is essentially full on transformations.
-/

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod

universe u t v w t' v' w'

namespace SymmetricMonoidalPresentation.Free

open SymmetricMonoidalComputad SymmetricMonoidalBicategoryData SymmetricMonoidalTransformation
  ArrowPair

variable {P : SymmetricMonoidalPresentation.{u}} {M : Type t} [Bicategory.{w, v} M]
  [SymmetricMonoidalBicategory M] {I : P.Model M}
  (hI : IsBiequivalence (evalPseudofunctor I)) {C : Type t'} [Bicategory.{w', v'} C]
  [SymmetricMonoidalBicategory C] {Z Z' : SymmetricMonoidalHomomorphism M C}
  (θ : SymmetricMonoidalTransformation (restrict I Z) (restrict I Z'))

/-- The homomorphism data of the extension into pairs. -/
noncomputable abbrev extendPair : SymmetricMonoidalHomomorphismData M (ArrowPair C) :=
  (extendFamily hI θ).pairData

/-- The comparison of tensor products with the cell `Π` of the transformation. -/
noncomputable abbrev imageTensorPair (x y : P.Free) :
    tensorObj ((extendPair hI θ).obj (I.evalObj x.word))
        ((extendPair hI θ).obj (I.evalObj y.word)) ⟶
      (extendPair hI θ).obj (I.evalObj (tensorObj x y).word) :=
  Hom.mk (Z.tensorComparison (I.evalObj x.word) (I.evalObj y.word)).hom
    (Z'.tensorComparison (I.evalObj x.word) (I.evalObj y.word)).hom
    ((imageTransformation hI θ).tensorCell x y)

/-- An inverse of the image of a chosen 1-morphism among pairs. -/
noncomputable abbrev extendCounit (a : M) :
    basePairInverse hI θ a ≫ (extendPair hI θ).map (liftBase hI a) ≅ 𝟙 _ :=
  ArrowPair.isoMk (baseImage hI Z a).counit (baseImage hI Z' a).counit

/-- At the chosen words the cell `Π` gives a compatible pair, by definition. -/
theorem isCompatiblePair_baseTensor (a b : M) :
    IsCompatiblePair (ArrowPair.isoMk
      (f := tensorHom ((extendPair hI θ).map (liftBase hI a))
          ((extendPair hI θ).map (liftBase hI b)) ≫ ((extendPair hI θ).tensorComparison a b).hom)
      (g := imageTensorPair hI θ (liftObj hI a) (liftObj hI b) ≫
        (extendPair hI θ).map (tensorHom (liftBase hI a) (liftBase hI b)))
      (Z.tensorComparisonNat (liftBase hI a) (liftBase hI b))
      (Z'.tensorComparisonNat (liftBase hI a) (liftBase hI b))).hom := by
  let P' := ((Z.tensorComparisonNat (liftBase hI a) (liftBase hI b)).symm)
  let Q' := ((Z'.tensorComparisonNat (liftBase hI a) (liftBase hI b)).symm)
  have h : IsCompatiblePair (ArrowPair.isoMk
      (g := tensorHom ((extendPair hI θ).map (liftBase hI a))
          ((extendPair hI θ).map (liftBase hI b)) ≫ ((extendPair hI θ).tensorComparison a b).hom)
      (f := imageTensorPair hI θ (liftObj hI a) (liftObj hI b) ≫
        (extendPair hI θ).map (tensorHom (liftBase hI a) (liftBase hI b))) P' Q').hom :=
    ⟨BicatSquare.isCompatible_paste_solveLeft _ _ _ P' Q'⟩
  exact IsCompatiblePair.inv (e := ArrowPair.isoMk
    (f := imageTensorPair hI θ (liftObj hI a) (liftObj hI b) ≫
      (extendPair hI θ).map (tensorHom (liftBase hI a) (liftBase hI b)))
    (g := tensorHom ((extendPair hI θ).map (liftBase hI a))
      ((extendPair hI θ).map (liftBase hI b)) ≫ ((extendPair hI θ).tensorComparison a b).hom)
    P' Q') (he := h)

/-- At values of sentences the squares of `χ` are compatible with the cells of the
transformation. -/
theorem isCompatiblePair_imageTensor {x x' y y' : P.Free} (f : x ⟶ x') (g : y ⟶ y') :
    IsCompatiblePair (ArrowPair.isoMk
      (f := tensorHom ((extendPair hI θ).map (I.evalHom f))
          ((extendPair hI θ).map (I.evalHom g)) ≫ imageTensorPair hI θ x' y')
      (g := imageTensorPair hI θ x y ≫
        (extendPair hI θ).map (I.evalHom (tensorHom f g)))
      (Z.tensorComparisonNat (I.evalHom f) (I.evalHom g))
      (Z'.tensorComparisonNat (I.evalHom f) (I.evalHom g))).hom := by
  have h := ((imageTransformation hI θ).isCompatibleData_squareFamily.tensorComparisonNat
    f g).commutes
  constructor
  change _ ◁ _ ≫ (BicatSquare.paste _ (extendSquare hI θ (I.evalHom (tensorHom f g)))).hom =
    (BicatSquare.paste (BicatSquare.tensor (extendSquare hI θ (I.evalHom f))
      (extendSquare hI θ (I.evalHom g))) _).hom ≫ _ ▷ _
  rw [extendSquare_evalHom, extendSquare_evalHom, extendSquare_evalHom]
  exact h

/-- At values of words the cell `Π` is that of the transformation. -/
theorem extendTensorCell_evalObj (x y : P.Free) :
    extendTensorCell hI θ (I.evalObj x.word) (I.evalObj y.word) =
      (imageTransformation hI θ).tensorCell x y := by
  let F := extendPair hI θ
  let a := I.evalObj x.word
  let b := I.evalObj y.word
  have h₁ := isCompatiblePair_imageTensor hI θ (baseSentence hI x) (baseSentence hI y)
  have h₂ := isCompatiblePair_baseTensor hI θ a b
  let T := tensorHom (F.map (liftBase hI a)) (F.map (liftBase hI b))
  let i := baseSentenceIso hI x
  let j := baseSentenceIso hI y
  let A : tensorHom (F.map (liftBase hI a)) (F.map (liftBase hI b)) ≅
      tensorHom (F.map (I.evalHom (baseSentence hI x))) (F.map (I.evalHom (baseSentence hI y))) :=
    tensorIso (ArrowPair.isoMk (Z.map₂Iso i.symm) (Z'.map₂Iso i.symm))
      (ArrowPair.isoMk (Z.map₂Iso j.symm) (Z'.map₂Iso j.symm))
  let A' : F.map (I.evalHom (tensorHom (baseSentence hI x) (baseSentence hI y))) ≅
      F.map (tensorHom (liftBase hI a) (liftBase hI b)) :=
    ArrowPair.isoMk (Z.map₂Iso (tensorIso i j)) (Z'.map₂Iso (tensorIso i j))
  let r : T ≫ imageTensorPair hI θ x y ≅
      imageTensorPair hI θ (liftObj hI a) (liftObj hI b) ≫
        F.map (tensorHom (liftBase hI a) (liftBase hI b)) :=
    whiskerRightIso A (imageTensorPair hI θ x y) ≪≫
      ArrowPair.isoMk
        (f := tensorHom (F.map (I.evalHom (baseSentence hI x)))
          (F.map (I.evalHom (baseSentence hI y))) ≫ imageTensorPair hI θ x y)
        (g := imageTensorPair hI θ (liftObj hI a) (liftObj hI b) ≫
          F.map (I.evalHom (tensorHom (baseSentence hI x) (baseSentence hI y))))
        (Z.tensorComparisonNat (I.evalHom (baseSentence hI x)) (I.evalHom (baseSentence hI y)))
        (Z'.tensorComparisonNat (I.evalHom (baseSentence hI x)) (I.evalHom (baseSentence hI y))) ≪≫
      whiskerLeftIso (imageTensorPair hI θ (liftObj hI a) (liftObj hI b)) A'
  have hA : IsCompatiblePair A.hom :=
    IsCompatiblePair.tensor₂ _ _ (hη := isCompatiblePair_map₂ hI θ i.inv)
      (hθ := isCompatiblePair_map₂ hI θ j.inv)
  have hA' : IsCompatiblePair A'.hom := isCompatiblePair_map₂ hI θ (tensorIso i j).hom
  have hr : IsCompatiblePair r.hom := inferInstance
  let d : (F.tensorComparison a b).hom ⟶ imageTensorPair hI θ x y := Hom₂.mk (𝟙 _) (𝟙 _)
  have e : T ◁ d ≫ r.hom = (ArrowPair.isoMk
      (f := T ≫ (F.tensorComparison a b).hom)
      (g := imageTensorPair hI θ (liftObj hI a) (liftObj hI b) ≫
        F.map (tensorHom (liftBase hI a) (liftBase hI b)))
      (Z.tensorComparisonNat (liftBase hI a) (liftBase hI b))
      (Z'.tensorComparisonNat (liftBase hI a) (liftBase hI b))).hom := by
    have n₁ := Z.tensorComparisonNat_natural i.inv j.inv
    have n₂ := Z'.tensorComparisonNat_natural i.inv j.inv
    exact Hom₂.ext
      (by
        change _ ◁ 𝟙 _ ≫ tensorHom₂ (Z.map₂ i.inv) (Z.map₂ j.inv) ▷ _ ≫
          (Z.tensorComparisonNat _ _).hom ≫ _ ◁ Z.map₂ (tensorHom₂ i.hom j.hom) = _
        simp [reassoc_of% n₁, ← Bicategory.whiskerLeft_comp, ← PrelaxFunctor.map₂_comp]
        erw [tensor.map₂_id, PrelaxFunctor.map₂_id, Bicategory.whiskerLeft_id, Category.comp_id])
      (by
        change _ ◁ 𝟙 _ ≫ tensorHom₂ (Z'.map₂ i.inv) (Z'.map₂ j.inv) ▷ _ ≫
          (Z'.tensorComparisonNat _ _).hom ≫ _ ◁ Z'.map₂ (tensorHom₂ i.hom j.hom) = _
        simp [reassoc_of% n₂, ← Bicategory.whiskerLeft_comp, ← PrelaxFunctor.map₂_comp]
        erw [tensor.map₂_id, PrelaxFunctor.map₂_id, Bicategory.whiskerLeft_id, Category.comp_id])
  have h : IsCompatiblePair (T ◁ d ≫ r.hom) := e ▸ h₂
  exact square_eq_of_isCompatiblePair
    (((@IsCompatiblePair.comp_right_iff _ _ _ _ _ _ _ (T ◁ d) r.hom r.isIso_hom hr).1
      h).of_whiskerLeft
    (tensorPairCounit (extendCounit hI θ a) (extendCounit hI θ b)))

/-- The pairs of 2-cells of the extension are compatible. -/
instance isCompatiblePair_extendPair_map₂ {a b : M} {f g : a ⟶ b} (η : f ⟶ g) :
    IsCompatiblePair ((extendPair hI θ).map₂ η) :=
  isCompatiblePair_map₂ hI θ η

/-- The comparisons at composites of the extension are compatible. -/
instance isCompatiblePair_extendPair_mapComp {a b c : M} (f : a ⟶ b) (g : b ⟶ c) :
    IsCompatiblePair ((extendPair hI θ).mapComp f g).hom :=
  isCompatiblePair_mapComp hI θ f g

/-- The comparisons at identities of the extension are compatible. -/
instance isCompatiblePair_extendPair_mapId (a : M) :
    IsCompatiblePair ((extendPair hI θ).mapId a).hom :=
  isCompatiblePair_mapId hI θ a

/-- At values of sentences the squares of `χ` are compatible. -/
instance isCompatiblePair_imageNat {x x' y y' : P.Free} (f : x ⟶ x') (g : y ⟶ y') :
    IsCompatiblePair
      ((extendPair hI θ).tensorComparisonNat (I.evalHom f) (I.evalHom g)).hom := by
  have h := (isCompatiblePair_imageTensor hI θ f g).commutes
  constructor
  change _ ◁ _ ≫
    (BicatSquare.paste (extendTensorCell hI θ (I.evalObj x.word) (I.evalObj y.word)) _).hom =
    (BicatSquare.paste _ (extendTensorCell hI θ (I.evalObj x'.word) (I.evalObj y'.word))).hom ≫
      _ ▷ _
  rw [extendTensorCell_evalObj, extendTensorCell_evalObj]
  exact h

/-- At the chosen 1-morphisms the squares of `χ` are compatible. -/
instance isCompatiblePair_baseNat (a b : M) :
    IsCompatiblePair
      ((extendPair hI θ).tensorComparisonNat (liftBase hI a) (liftBase hI b)).hom := by
  have h := (isCompatiblePair_baseTensor hI θ a b).commutes
  constructor
  change _ ◁ _ ≫ (BicatSquare.paste
      (extendTensorCell hI θ (I.evalObj (liftObj hI a).word) (I.evalObj (liftObj hI b).word))
      _).hom = _
  rw [extendTensorCell_evalObj]
  exact h

/-- The cells `ω` at values of words are compatible. -/
instance isCompatiblePair_imageAssociativity (x y z : P.Free) :
    IsCompatiblePair ((extendPair hI θ).associativityCell (I.evalObj x.word) (I.evalObj y.word)
      (I.evalObj z.word)).hom := by
  have h := (imageTransformation hI θ).mbta1 x y z
  dsimp only [SymmetricMonoidalTransformationData.MBTA1] at h
  rw [← extendTensorCell_evalObj, ← extendTensorCell_evalObj, ← extendTensorCell_evalObj,
    ← extendTensorCell_evalObj] at h
  rw [show ((imageTransformation hI θ).naturality
      (SymmetricMonoidalBicategoryData.associator x y z).hom).symm =
        extendSquare hI θ (I.evalHom (SymmetricMonoidalBicategoryData.associator x y z).hom) from
      (extendSquare_evalHom hI θ _).symm] at h
  exact ⟨h⟩

/-- The cells `γ` at values of words are compatible. -/
instance isCompatiblePair_imageLeftUnit (x : P.Free) :
    IsCompatiblePair ((extendPair hI θ).leftUnitCell (I.evalObj x.word)).hom := by
  have h := (imageTransformation hI θ).mbta2 x
  dsimp only [SymmetricMonoidalTransformationData.MBTA2] at h
  rw [← extendTensorCell_evalObj] at h
  rw [show ((imageTransformation hI θ).naturality
      (SymmetricMonoidalBicategoryData.leftUnitor x).hom).symm =
        extendSquare hI θ (I.evalHom (SymmetricMonoidalBicategoryData.leftUnitor x).hom) from
      (extendSquare_evalHom hI θ _).symm] at h
  exact ⟨h⟩

/-- The cells `δ` at values of words are compatible. -/
instance isCompatiblePair_imageRightUnit (x : P.Free) :
    IsCompatiblePair ((extendPair hI θ).rightUnitCell (I.evalObj x.word)).hom := by
  have h := (imageTransformation hI θ).mbta3 x
  dsimp only [SymmetricMonoidalTransformationData.MBTA3] at h
  rw [← extendTensorCell_evalObj] at h
  rw [show ((imageTransformation hI θ).naturality
      (SymmetricMonoidalBicategoryData.rightUnitor x).hom).symm =
        extendSquare hI θ (I.evalHom (SymmetricMonoidalBicategoryData.rightUnitor x).hom) from
      (extendSquare_evalHom hI θ _).symm] at h
  exact ⟨h⟩

/-- The cells `u` at values of words are compatible. -/
instance isCompatiblePair_imageBraiding (x y : P.Free) :
    IsCompatiblePair
      ((extendPair hI θ).braidingCell (I.evalObj x.word) (I.evalObj y.word)).hom := by
  have h := (imageTransformation hI θ).bta1 x y
  dsimp only [SymmetricMonoidalTransformationData.BTA1] at h
  rw [← extendTensorCell_evalObj, ← extendTensorCell_evalObj] at h
  rw [show ((imageTransformation hI θ).naturality
      (SymmetricMonoidalBicategoryData.braiding x y)).symm =
        extendSquare hI θ (I.evalHom (SymmetricMonoidalBicategoryData.braiding x y)) from
      (extendSquare_evalHom hI θ _).symm] at h
  exact ⟨h⟩

/-- The squares of `χ` are compatible. -/
instance isCompatiblePair_tensorComparisonNat {a a' b b' : M} (f : a ⟶ a') (g : b ⟶ b') :
    IsCompatiblePair ((extendPair hI θ).tensorComparisonNat f g).hom :=
  tensorComparisonNat_of_factor (inverseSquare hI f) (inverseSquare hI g) (extendCounit hI θ a)
    (extendCounit hI θ b)

/-- The comparison cells of the extension are compatible. -/
instance isCompatibleData_extend : IsCompatibleData (extendFamily hI θ).pairData where
  mapId := isCompatiblePair_extendPair_mapId hI θ
  mapComp := isCompatiblePair_extendPair_mapComp hI θ
  tensorComparisonNat := isCompatiblePair_tensorComparisonNat hI θ
  associativityCell a b c :=
    associativityCell_of_factor (liftBase hI a) (liftBase hI b) (liftBase hI c)
      (extendCounit hI θ a) (extendCounit hI θ b) (extendCounit hI θ c)
  leftUnitCell a := leftUnitCell_of_factor (liftBase hI a) (extendCounit hI θ a)
  rightUnitCell a := rightUnitCell_of_factor (liftBase hI a) (extendCounit hI θ a)
  braidingCell a b :=
    braidingCell_of_factor (liftBase hI a) (liftBase hI b) (extendCounit hI θ a)
      (extendCounit hI θ b)

/-- The extended transformation. -/
noncomputable def extendTransformation : SymmetricMonoidalTransformation Z Z' :=
  (extendFamily hI θ).transformation fun η ↦ isCompatiblePair_map₂ hI θ η

/-- The extended transformation restricts to the given one, up to an isomorphism. -/
noncomputable def restrictExtendIso :
    restrictTransformation I (extendTransformation hI θ) ≅ θ :=
  SymmetricMonoidalModification.isoMk (θ := restrictTransformation I (extendTransformation hI θ))
      (θ' := imageTransformation hI θ) (fun _ ↦ Iso.refl _)
      (fun {x y} f ↦ by
        change _ ◁ 𝟙 _ ≫ ((imageTransformation hI θ).naturality f).hom =
          (extendSquare hI θ (I.evalHom f)).inv ≫ 𝟙 _ ▷ _
        simp [extendSquare_evalHom]
        exact (Category.comp_id _).symm)
      (fun x y ↦ by
        change (extendTensorCell hI θ (I.evalObj x.word) (I.evalObj y.word)).hom ≫ _ ◁ 𝟙 _ =
          tensorHom₂ (𝟙 _) (𝟙 _) ▷ _ ≫ ((imageTransformation hI θ).tensorCell x y).hom
        rw [extendTensorCell_evalObj, show tensorHom₂ (𝟙 _) (𝟙 _) = 𝟙 _ from tensor.map₂_id _]
        simp)
      (by
        change _ = _ ◁ 𝟙 _ ≫ _
        simp [extendTransformation, SquareFamily.transformation]
        exact (Category.id_comp _).symm) ≪≫
    (θ.copyIso (imageIso hI θ)).symm

include hI in
/-- Restriction along evaluation is essentially full on transformations. -/
theorem exists_restrictTransformation_iso :
    ∃ θ' : SymmetricMonoidalTransformation Z Z', Nonempty (restrictTransformation I θ' ≅ θ) :=
  ⟨extendTransformation hI θ, ⟨restrictExtendIso hI θ⟩⟩

end SymmetricMonoidalPresentation.Free

end Canon
