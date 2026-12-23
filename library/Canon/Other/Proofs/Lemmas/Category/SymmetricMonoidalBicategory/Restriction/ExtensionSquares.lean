import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EvaluationInverse.Comparison
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Restriction.ExtensionComponents
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.SquareFamily

/-!
# Squares extending a restricted transformation

The squares of the extended components are defined at every 1-morphism of `M` by its chosen
sentence, and the cells `Π` by those at the chosen words. At values of sentences they are the
squares of the transformation, and they commute with 2-cells, identities and composites.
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

/-- The square of the extended components at a 1-morphism. -/
noncomputable abbrev extendSquare {a b : M} (f : a ⟶ b) :
    BicatSquare (Z.map f) (Z'.map f) (extendApp hI θ a) (extendApp hI θ b) :=
  BicatSquare.solveLeft (baseImage hI Z a) (baseSquare hI θ a)
    (BicatSquare.changeEnds
      (BicatSquare.mapPseudofunctor Z.toPseudofunctor (inverseSquare hI f)).symm
      (BicatSquare.mapPseudofunctor Z'.toPseudofunctor (inverseSquare hI f)).symm
      (BicatSquare.paste ((imageTransformation hI θ).square (inverseMap hI f))
        (baseSquare hI θ b)))

/-- The cell `Π` of the extended components. -/
noncomputable abbrev extendTensorCell (a b : M) :
    BicatSquare (Z.tensorComparison a b).hom (Z'.tensorComparison a b).hom
      (tensorHom (extendApp hI θ a) (extendApp hI θ b)) (extendApp hI θ (tensorObj a b)) :=
  BicatSquare.solveLeft ((baseImage hI Z a).tensor (baseImage hI Z b))
    (BicatSquare.tensor (extendSquare hI θ (liftBase hI a)) (extendSquare hI θ (liftBase hI b)))
    (BicatSquare.changeEnds (Z.tensorComparisonNat (liftBase hI a) (liftBase hI b)).symm
      (Z'.tensorComparisonNat (liftBase hI a) (liftBase hI b)).symm
      (BicatSquare.paste ((imageTransformation hI θ).tensorCell (liftObj hI a) (liftObj hI b))
        (extendSquare hI θ (tensorHom (liftBase hI a) (liftBase hI b)))))

/-- The extended components with their squares and cells. -/
noncomputable abbrev extendFamily : SquareFamily Z Z' where
  app := extendApp hI θ
  square := extendSquare hI θ
  tensorCell := extendTensorCell hI θ
  unitCell := (imageTransformation hI θ).unitCell

/-- The pair of images of a sentence with the square of the transformation. -/
noncomputable abbrev sentencePair {x y : P.Free} (f : x ⟶ y) :
    (extendFamily hI θ).pairPseudofunctor.obj (I.evalObj x.word) ⟶
      (extendFamily hI θ).pairPseudofunctor.obj (I.evalObj y.word) :=
  Hom.mk (Z.map (I.evalHom f)) (Z'.map (I.evalHom f)) ((imageTransformation hI θ).square f)

/-- The pair of images of a chosen 1-morphism with its defining square. -/
noncomputable abbrev basePair (a : M) :
    (extendFamily hI θ).pairPseudofunctor.obj (I.evalObj (liftObj hI a).word) ⟶
      (extendFamily hI θ).pairPseudofunctor.obj a :=
  Hom.mk (Z.map (liftBase hI a)) (Z'.map (liftBase hI a)) (baseSquare hI θ a)

/-- An inverse of that pair. -/
noncomputable abbrev basePairInverse (a : M) :
    (extendFamily hI θ).pairPseudofunctor.obj a ⟶
      (extendFamily hI θ).pairPseudofunctor.obj (I.evalObj (liftObj hI a).word) :=
  Hom.mk (Z.map (liftEquivalence hI a).inv) (Z'.map (liftEquivalence hI a).inv)
    (BicatSquare.solveLeft (baseImage hI Z a) (baseSquare hI θ a)
      (BicatSquare.changeEnds (baseImage hI Z a).unit (baseImage hI Z' a).unit
        (BicatSquare.id _)))

/-- The pair of a chosen 1-morphism cancels with its inverse. -/
noncomputable abbrev basePairCounit (a : M) :
    basePairInverse hI θ a ≫ basePair hI θ a ≅ 𝟙 _ :=
  ArrowPair.isoMk (baseImage hI Z a).counit (baseImage hI Z' a).counit

/-- The pair of images of a square over a sentence. -/
noncomputable abbrev squarePair {a b : M} {h : liftObj hI a ⟶ liftObj hI b} {f : a ⟶ b}
    (s : BicatSquare (I.evalHom h) f (liftBase hI a) (liftBase hI b)) :
    basePair hI θ a ≫ (extendFamily hI θ).pairPseudofunctor.map f ≅
      sentencePair hI θ h ≫ basePair hI θ b :=
  ArrowPair.isoMk (BicatSquare.mapPseudofunctor Z.toPseudofunctor s)
    (BicatSquare.mapPseudofunctor Z'.toPseudofunctor s)

/-- The squares of a transformation commute with a lifted 2-cell. -/
instance isCompatiblePair_sentence {x y : P.Free} {f g : x ⟶ y} (p : f ⟶ g) :
    IsCompatiblePair (f := sentencePair hI θ f) (g := sentencePair hI θ g)
      (Hom₂.mk (Z.map₂ (evalCell I p)) (Z'.map₂ (evalCell I p))) :=
  ⟨((imageTransformation hI θ).isNaturalAt_squareFamily p).commutes⟩

/-- The chosen square of a 1-morphism gives a compatible pair, by definition. -/
instance isCompatiblePair_inverseSquare {a b : M} (f : a ⟶ b) :
    IsCompatiblePair (squarePair hI θ (inverseSquare hI f)).hom :=
  IsCompatiblePair.inv (e := (squarePair hI θ (inverseSquare hI f)).symm)
    (he := ⟨BicatSquare.isCompatible_paste_solveLeft (baseImage hI Z a) (baseSquare hI θ a)
      (BicatSquare.paste ((imageTransformation hI θ).square (inverseMap hI f))
        (baseSquare hI θ b))
      (BicatSquare.mapPseudofunctor Z.toPseudofunctor (inverseSquare hI f)).symm
      (BicatSquare.mapPseudofunctor Z'.toPseudofunctor (inverseSquare hI f)).symm⟩)

/-- Every square over a sentence along chosen 1-morphisms gives a compatible pair. -/
theorem isCompatiblePair_squarePair {a b : M} {h : liftObj hI a ⟶ liftObj hI b} {f : a ⟶ b}
    (s : BicatSquare (I.evalHom h) f (liftBase hI a) (liftBase hI b)) :
    IsCompatiblePair (squarePair hI θ s).hom := by
  obtain ⟨p, hp⟩ := exists_liesOver hI (liftBaseInverse hI b) (inverseSquare hI f) s (𝟙 f)
  have hs : s.hom = (inverseSquare hI f).hom ≫ evalCell I p ▷ liftBase hI b := by
    simpa [LiesOver] using hp
  have e : (squarePair hI θ s).hom = (squarePair hI θ (inverseSquare hI f)).hom ≫
      Hom₂.mk (f := sentencePair hI θ (inverseMap hI f)) (g := sentencePair hI θ h)
        (Z.map₂ (evalCell I p)) (Z'.map₂ (evalCell I p)) ▷ basePair hI θ b :=
    Hom₂.ext (by simp [hs]) (by simp [hs])
  rw [e]
  infer_instance

/-- The squares commute with every 2-cell. -/
instance isCompatiblePair_map₂ {a b : M} {f g : a ⟶ b} (η : f ⟶ g) :
    IsCompatiblePair ((extendFamily hI θ).pairPseudofunctor.map₂ η) := by
  obtain ⟨p, hp⟩ := exists_liesOver hI (liftBaseInverse hI b) (inverseSquare hI f)
    (inverseSquare hI g) η
  have e : basePair hI θ a ◁ (extendFamily hI θ).pairPseudofunctor.map₂ η ≫
      (squarePair hI θ (inverseSquare hI g)).hom =
      (squarePair hI θ (inverseSquare hI f)).hom ≫
        Hom₂.mk (f := sentencePair hI θ (inverseMap hI f))
          (g := sentencePair hI θ (inverseMap hI g))
          (Z.map₂ (evalCell I p)) (Z'.map₂ (evalCell I p)) ▷ basePair hI θ b := by
    have h₁ := congrArg Z.map₂ hp
    have h₂ := congrArg Z'.map₂ hp
    simp only [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left,
      Pseudofunctor.map₂_whisker_right, Category.assoc] at h₁ h₂
    exact Hom₂.ext (by simp [← cancel_epi (Z.mapComp (liftBase hI a) f).hom, reassoc_of% h₁])
      (by simp [← cancel_epi (Z'.mapComp (liftBase hI a) f).hom, reassoc_of% h₂])
  have h : IsCompatiblePair (basePair hI θ a ◁ (extendFamily hI θ).pairPseudofunctor.map₂ η ≫
      (squarePair hI θ (inverseSquare hI g)).hom) := by
    rw [e]; infer_instance
  have := (squarePair hI θ (inverseSquare hI g)).isIso_hom
  exact ((IsCompatiblePair.comp_right_iff _ _).1 h).of_whiskerLeft (basePairCounit hI θ a)

/-- The pair of a composite of sentences is the composite of the pairs. -/
noncomputable abbrev sentenceCompPair {x y z : P.Free} (f : x ⟶ y) (g : y ⟶ z) :
    sentencePair hI θ (f ≫ g) ≅ sentencePair hI θ f ≫ sentencePair hI θ g :=
  ArrowPair.isoMk (Z.mapComp (I.evalHom f) (I.evalHom g))
    (Z'.mapComp (I.evalHom f) (I.evalHom g))

/-- The squares of the transformation commute with composition of sentences. -/
instance isCompatiblePair_sentenceComp {x y z : P.Free} (f : x ⟶ y) (g : y ⟶ z) :
    IsCompatiblePair (sentenceCompPair hI θ f g).hom :=
  ⟨(imageTransformation hI θ).isCompatible_square_comp f g⟩

/-- The squares of the transformation commute with identity sentences. -/
instance isCompatiblePair_sentenceId (x : P.Free) :
    IsCompatiblePair (ArrowPair.isoMk (f := sentencePair hI θ (𝟙 x)) (g := 𝟙 _)
      (Z.mapId (I.evalObj x.word)) (Z'.mapId (I.evalObj x.word))).hom :=
  ⟨(imageTransformation hI θ).isCompatible_square_id x⟩

/-- The squares commute with composition. -/
instance isCompatiblePair_mapComp {a b c : M} (f : a ⟶ b) (g : b ⟶ c) :
    IsCompatiblePair ((extendFamily hI θ).pairPseudofunctor.mapComp f g).hom := by
  let F := (extendFamily hI θ).pairPseudofunctor
  let E (d : M) := basePair hI θ d
  have := isCompatiblePair_squarePair hI θ (pasteOver (inverseSquare hI f) (inverseSquare hI g))
  have e : E a ◁ (F.mapComp f g).hom ≫ (α_ (E a) (F.map f) (F.map g)).inv ≫
      (squarePair hI θ (inverseSquare hI f)).hom ▷ F.map g ≫
      (α_ (sentencePair hI θ (inverseMap hI f)) (E b) (F.map g)).hom ≫
      sentencePair hI θ (inverseMap hI f) ◁ (squarePair hI θ (inverseSquare hI g)).hom ≫
      (α_ (sentencePair hI θ (inverseMap hI f)) (sentencePair hI θ (inverseMap hI g)) (E c)).inv =
      (squarePair hI θ (pasteOver (inverseSquare hI f) (inverseSquare hI g))).hom ≫
        (ArrowPair.isoMk (f := sentencePair hI θ (inverseMap hI f ≫ inverseMap hI g))
          (g := sentencePair hI θ (inverseMap hI f) ≫ sentencePair hI θ (inverseMap hI g))
          (Z.mapComp (I.evalHom (inverseMap hI f)) (I.evalHom (inverseMap hI g)))
          (Z'.mapComp (I.evalHom (inverseMap hI f)) (I.evalHom (inverseMap hI g)))).hom ▷ E c :=
    Hom₂.ext
      (BicatSquare.isCompatible_mapPseudofunctor_paste Z.toPseudofunctor (inverseSquare hI f)
        (inverseSquare hI g))
      (BicatSquare.isCompatible_mapPseudofunctor_paste Z'.toPseudofunctor (inverseSquare hI f)
        (inverseSquare hI g))
  have h : IsCompatiblePair (E a ◁ (F.mapComp f g).hom ≫ (α_ (E a) (F.map f) (F.map g)).inv ≫
      (squarePair hI θ (inverseSquare hI f)).hom ▷ F.map g ≫
      (α_ (sentencePair hI θ (inverseMap hI f)) (E b) (F.map g)).hom ≫
      sentencePair hI θ (inverseMap hI f) ◁ (squarePair hI θ (inverseSquare hI g)).hom ≫
      (α_ (sentencePair hI θ (inverseMap hI f)) (sentencePair hI θ (inverseMap hI g))
        (E c)).inv) := by
    rw [e]; infer_instance
  have := (squarePair hI θ (inverseSquare hI f)).isIso_hom
  have := (squarePair hI θ (inverseSquare hI g)).isIso_hom
  exact ((IsCompatiblePair.comp_right_iff _ _).1 h).of_whiskerLeft (basePairCounit hI θ a)

/-- The squares commute with identities. -/
instance isCompatiblePair_mapId (a : M) :
    IsCompatiblePair ((extendFamily hI θ).pairPseudofunctor.mapId a).hom := by
  let F := (extendFamily hI θ).pairPseudofunctor
  let E := basePair hI θ a
  have := isCompatiblePair_squarePair hI θ (idOver (liftBase hI a))
  have e : E ◁ (F.mapId a).hom ≫ ((ρ_ E).hom ≫ (λ_ E).inv) =
      (squarePair hI θ (idOver (liftBase hI a))).hom ≫
        (ArrowPair.isoMk (f := sentencePair hI θ (𝟙 (liftObj hI a))) (g := 𝟙 _)
          (Z.mapId (I.evalObj (liftObj hI a).word))
          (Z'.mapId (I.evalObj (liftObj hI a).word))).hom ▷ E :=
    Hom₂.ext (BicatSquare.isCompatible_mapPseudofunctor_id Z.toPseudofunctor (liftBase hI a))
      (BicatSquare.isCompatible_mapPseudofunctor_id Z'.toPseudofunctor (liftBase hI a))
  have h : IsCompatiblePair (E ◁ (F.mapId a).hom ≫ ((ρ_ E).hom ≫ (λ_ E).inv)) := by
    rw [e]; infer_instance
  exact ((IsCompatiblePair.comp_right_iff _ _).1 h).of_whiskerLeft (basePairCounit hI θ a)

/-- The pair at a sentence over a chosen 1-morphism is the pair at that 1-morphism. -/
noncomputable abbrev baseSentencePair (x : P.Free) :
    sentencePair hI θ (baseSentence hI x) ≅ basePair hI θ (I.evalObj x.word) :=
  ArrowPair.isoMk (Z.map₂Iso (baseSentenceIso hI x)) (Z'.map₂Iso (baseSentenceIso hI x))

/-- At a sentence over a chosen 1-morphism the pairs agree. -/
instance isCompatiblePair_baseSentence (x : P.Free) :
    IsCompatiblePair (baseSentencePair hI θ x).hom :=
  ⟨isCompatible_baseSquare hI θ x⟩

/-- At values of sentences the squares are those of the transformation. -/
theorem extendSquare_evalHom {x y : P.Free} (g : x ⟶ y) :
    extendSquare hI θ (I.evalHom g) = (imageTransformation hI θ).square g := by
  let F := (extendFamily hI θ).pairPseudofunctor
  let E := basePair hI θ (I.evalObj x.word)
  let h := inverseMap hI (I.evalHom g)
  have := hI.isEquivalence_mapFunctor (liftObj hI (I.evalObj x.word)) y
  let t : I.evalHom (baseSentence hI x ≫ g) ≅ I.evalHom (h ≫ baseSentence hI y) :=
    whiskerRightIso (baseSentenceIso hI x) (I.evalHom g) ≪≫ inverseSquare hI (I.evalHom g) ≪≫
      whiskerLeftIso (I.evalHom h) (baseSentenceIso hI y).symm
  let q : baseSentence hI x ≫ g ≅ h ≫ baseSentence hI y :=
    ((evalPseudofunctor I).mapFunctor _ _).preimageIso t
  have hq : evalCell I q.hom = t.hom :=
    ((evalPseudofunctor I).mapFunctor _ y).map_preimage (X := baseSentence hI x ≫ g)
      (Y := h ≫ baseSentence hI y) t.hom
  let qp : sentencePair hI θ (baseSentence hI x ≫ g) ≅
      sentencePair hI θ (h ≫ baseSentence hI y) :=
    ArrowPair.isoMk (Z.map₂Iso (evalCellIso I q)) (Z'.map₂Iso (evalCellIso I q))
  have hqp : IsCompatiblePair qp.hom := isCompatiblePair_sentence hI θ q.hom
  let r := whiskerRightIso (baseSentencePair hI θ x).symm (sentencePair hI θ g) ≪≫
    (sentenceCompPair hI θ (baseSentence hI x) g).symm ≪≫ qp ≪≫
      sentenceCompPair hI θ h (baseSentence hI y) ≪≫
        whiskerLeftIso (sentencePair hI θ h) (baseSentencePair hI θ y)
  have : IsCompatiblePair r.hom := inferInstance
  have e : E ◁ Hom₂.mk (f := F.map (I.evalHom g)) (g := sentencePair hI θ g) (𝟙 _) (𝟙 _) ≫
      r.hom = (squarePair hI θ (inverseSquare hI (I.evalHom g))).hom :=
    Hom₂.ext
      (by
        simp [r, qp, t, h, E, F, hq]
        simp [← comp_whiskerRight_assoc, ← Bicategory.whiskerLeft_comp,
          ← PrelaxFunctor.map₂_comp]
        exact Category.id_comp _)
      (by
        simp [r, qp, t, h, E, F, hq]
        simp [← comp_whiskerRight_assoc, ← Bicategory.whiskerLeft_comp,
          ← PrelaxFunctor.map₂_comp]
        exact Category.id_comp _)
  have h' : IsCompatiblePair
      (E ◁ Hom₂.mk (f := F.map (I.evalHom g)) (g := sentencePair hI θ g) (𝟙 _) (𝟙 _) ≫
        r.hom) := by
    rw [e]; infer_instance
  exact square_eq_of_isCompatiblePair
    (((IsCompatiblePair.comp_right_iff _ _).1 h').of_whiskerLeft
      (basePairCounit hI θ (I.evalObj x.word)))

end SymmetricMonoidalPresentation.Free

end Canon
