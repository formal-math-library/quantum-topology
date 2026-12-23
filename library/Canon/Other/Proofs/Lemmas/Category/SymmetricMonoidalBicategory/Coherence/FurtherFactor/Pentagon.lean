import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.FurtherFactor.OneVariable

/-!
# The pentagonator past a fifth factor

The chart of four factors tensored with a fifth is compared with the chart in which the last two
are taken together. The equation (SM1) says that the pentagonator commutes with these comparisons.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory HomFunctor

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- The bracketing of five factors nested to the right, from the first four bracketed. -/
abbrev furtherChart (a b c d e : M) :
    tensorObj (tensorObj a (tensorObj b (tensorObj c d))) e ⟶
      tensorObj a (tensorObj b (tensorObj c (tensorObj d e))) :=
  (associator a (tensorObj b (tensorObj c d)) e).hom ≫
    tensorHom (𝟙 a) (chartTriple b c d e)

/-- The bracketing of five factors with the first four moved first. -/
abbrev furtherChartHead (a b c d e : M) :
    tensorObj (tensorObj a (tensorObj b (tensorObj c d))) e ⟶
      tensorObj a (tensorObj b (tensorObj c (tensorObj d e))) :=
  chartTriple a b (tensorObj c d) e ≫ tensorHom (𝟙 a) (tensorHom (𝟙 b) (associator c d e).hom)

/-- The two bracketings of five factors agree. -/
abbrev furtherChartIso (a b c d e : M) :
    furtherChartHead a b c d e ≅ furtherChart a b c d e :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ (compTensorLeft a _ _)

/-- The second square of the comparison of the two charts. -/
abbrev furtherFaceTail (a b c d e : M) :
    BicatSquare (tensorHom (tensorHom (𝟙 a) (associator b c d).hom) (𝟙 e))
      (tensorHom (𝟙 a) (associator b c (tensorObj d e)).hom)
      ((associator a (tensorObj (tensorObj b c) d) e).hom ≫
        tensorHom (𝟙 a) (associator (tensorObj b c) d e).hom)
      (furtherChart a b c d e) :=
  BicatSquare.comp (v := tensorHom (𝟙 a) (tensorHom (associator b c d).hom (𝟙 e)))
    (associatorNatSecond a (associator b c d).hom e).symm
    (BicatSquare.tensor (u := 𝟙 a) (v := 𝟙 a) (f := 𝟙 a) (g := 𝟙 a)
      (u' := tensorHom (associator b c d).hom (𝟙 e)) (v' := (associator b c (tensorObj d e)).hom)
      (f' := (associator (tensorObj b c) d e).hom) (g' := chartTriple b c d e)
      (BicatSquare.id (𝟙 a)) (pentagonator b c d e).symm)

/-- The square between the chart of four factors tensored with a fifth and the chart in which the
last two factors are taken together. -/
abbrev furtherFace (a b c d e : M) :
    BicatSquare (tensorHom (chartTriple a b c d) (𝟙 e)) (chartTriple a b c (tensorObj d e))
      (associator (tensorObj a (tensorObj b c)) d e).hom (furtherChart a b c d e) :=
  BicatSquare.changeEdge
    (BicatSquare.paste (u := tensorHom (associator a (tensorObj b c) d).hom (𝟙 e))
      (v := (associator a (tensorObj b c) (tensorObj d e)).hom)
      (g := (associator a (tensorObj (tensorObj b c) d) e).hom ≫
        tensorHom (𝟙 a) (associator (tensorObj b c) d e).hom)
      (pentagonator a (tensorObj b c) d e).symm (furtherFaceTail a b c d e))
    (compTensorRight _ _ e)

/-- The same square at the pair of the first two factors. -/
abbrev furtherFacePair (a b c d e : M) :
    BicatSquare (tensorHom (associator a b (tensorObj c d)).hom (𝟙 e))
      (associator a b (tensorObj c (tensorObj d e))).hom
      ((associator (tensorObj a b) (tensorObj c d) e).hom ≫
        tensorHom (𝟙 (tensorObj a b)) (associator c d e).hom)
      (furtherChart a b c d e) :=
  BicatSquare.changeSides (Iso.refl _) (furtherChartIso a b c d e)
    (BicatSquare.comp (v := (associator a b (tensorObj (tensorObj c d) e)).hom)
      (pentagonator a b (tensorObj c d) e).symm (associatorNatThird a b (associator c d e).hom))

/-- The pentagonator commutes with the squares to a fifth factor. -/
theorem isCompatible_pentagonator_further (a b c d e : M) :
    BicatSquare.IsCompatible
      (BicatSquare.paste
        (u := tensorHom (tensorHom (associator a b c).hom (𝟙 d)) (𝟙 e))
        (v := tensorHom (associator a b c).hom (𝟙 (tensorObj d e)))
        (associatorNatFirst (associator a b c).hom d e).symm (furtherFace a b c d e))
      (BicatSquare.paste
        (u := tensorHom (associator (tensorObj a b) c d).hom (𝟙 e))
        (v := (associator (tensorObj a b) c (tensorObj d e)).hom)
        (pentagonator (tensorObj a b) c d e).symm (furtherFacePair a b c d e))
      (BicatSquare.tensor (u := (associator (tensorObj a b) c d).hom)
        (v := chartTriple a b c d) (f := tensorHom (associator a b c).hom (𝟙 d))
        (g := (associator a b (tensorObj c d)).hom) (pentagonator a b c d)
        (BicatSquare.id (𝟙 e)))
      (pentagonator a b c (tensorObj d e)) := by
  have h := SymmetricMonoidalBicategory.sm1 a b c d e
  simp only [SM1] at h
  have eT : (tensorIso (BicatSquare.id (𝟙 a)) (pentagonator b c d e).symm).inv =
      (tensorIso (λ_ (𝟙 a)) (Iso.refl _)).hom ≫
        tensorHom₂ (𝟙 _) (pentagonator b c d e).hom ≫
        (tensorIso (λ_ (𝟙 a)) (Iso.refl _)).inv := by
    simp
    erw [← tensorHom₂_comp, ← tensorHom₂_comp]
    simp
  have eS : (BicatSquare.tensor (u := (associator (tensorObj a b) c d).hom)
        (v := chartTriple a b c d) (f := tensorHom (associator a b c).hom (𝟙 d))
        (g := (associator a b (tensorObj c d)).hom) (pentagonator a b c d)
        (BicatSquare.id (𝟙 e))).hom =
      (compTensorRight (tensorHom (associator a b c).hom (𝟙 d)) (chartTriple a b c d) e).hom ≫
        tensorHom₂ (pentagonator a b c d).hom (𝟙 _) ≫
        (compTensorRight (associator (tensorObj a b) c d).hom
          (associator a b (tensorObj c d)).hom e).inv := by
    rw [tensor_id_eq_map, BicatSquare.mapPseudofunctor_hom]
    rfl
  simp only [BicatSquare.IsCompatible]
  rw [← cancel_epi (BicatSquare.paste
      (u := tensorHom (tensorHom (associator a b c).hom (𝟙 d)) (𝟙 e))
      (v := tensorHom (associator a b c).hom (𝟙 (tensorObj d e)))
      (associatorNatFirst (associator a b c).hom d e).symm (furtherFace a b c d e)).inv,
    Iso.inv_hom_id_assoc, ← cancel_mono (BicatSquare.paste
      (u := tensorHom (associator (tensorObj a b) c d).hom (𝟙 e))
      (v := (associator (tensorObj a b) c (tensorObj d e)).hom)
      (pentagonator (tensorObj a b) c d e).symm (furtherFacePair a b c d e)).inv,
    Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id, eS]
  simp only [furtherFace, furtherFaceTail, furtherFacePair, furtherChartIso, BicatSquare.paste,
    BicatSquare.changeEdge, BicatSquare.changeSides, BicatSquare.comp, Iso.trans_inv, Iso.symm_inv,
    whiskerLeftIso_inv, whiskerRightIso_inv, whiskerLeftIso_hom,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom]
  simp only [comp₃TensorLeft, comp₃TensorRight, compTensorLeft, compTensorRight, tensorComp,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom] at h
  rw [eT]
  have key := congrArg (fun η =>
    𝟙 ((tensorHom (tensorHom (associator a b c).hom (𝟙 d)) (𝟙 e) ≫
        tensorHom (chartTriple a b c d) (𝟙 e)) ≫ furtherChart a b c d e) ⊗≫
      tensorHom (tensorHom (associator a b c).hom (𝟙 d)) (𝟙 e) ◁
          ((tensorIso (Iso.refl _) (λ_ (𝟙 e))).inv ≫ (tensor.mapComp
            (Prod.mkHom (associator a (tensorObj b c) d).hom (𝟙 e))
            (Prod.mkHom (tensorHom (𝟙 a) (associator b c d).hom) (𝟙 e))).hom) ▷
            furtherChart a b c d e ⊗≫
        (tensorHom (tensorHom (associator a b c).hom (𝟙 d)) (𝟙 e) ≫
            tensorHom (associator a (tensorObj b c) d).hom (𝟙 e) ≫
            tensorHom (tensorHom (𝟙 a) (associator b c d).hom) (𝟙 e) ≫
            (associator a (tensorObj b (tensorObj c d)) e).hom) ◁
          ((tensorIso (λ_ (𝟙 a)) (Iso.refl _)).inv ≫ (tensor.mapComp
            (Prod.mkHom (𝟙 a) (associator b (tensorObj c d) e).hom)
            (Prod.mkHom (𝟙 a) (tensorHom (𝟙 b) (associator c d e).hom))).hom) ⊗≫
        η ⊗≫ 𝟙 ((associator (tensorObj (tensorObj a b) c) d e).hom ≫
          (associator (tensorObj a b) c (tensorObj d e)).hom ≫
          (associator a b (tensorObj c (tensorObj d e))).hom)) h
  dsimp only at key
  let u₁ := tensorHom (tensorHom (associator a b c).hom (𝟙 d)) (𝟙 e)
  let u₂ := tensorHom (associator a (tensorObj b c) d).hom (𝟙 e)
  let u₃ := tensorHom (tensorHom (𝟙 a) (associator b c d).hom) (𝟙 e)
  let u₄ := (associator a (tensorObj b (tensorObj c d)) e).hom
  let u₅ := tensorHom (𝟙 a) (associator b (tensorObj c d) e).hom
  let u₆ := tensorHom (𝟙 a) (tensorHom (𝟙 b) (associator c d e).hom)
  let X := compTensorLeft a (associator b (tensorObj c d) e).hom
    (tensorHom (𝟙 b) (associator c d e).hom)
  let N := (associatorNatSecond a (associator b c d).hom e).hom
  let k := (associator a (tensorObj (tensorObj b c) d) e).hom
  let m := tensorHom (𝟙 a) (tensorHom (associator b c d).hom (𝟙 e))
  let Z := (compTensorLeft a (tensorHom (associator b c d).hom (𝟙 e)) (chartTriple b c d e)).hom ≫
    tensorHom₂ (𝟙 _) (pentagonator b c d e).hom ≫
    (compTensorLeft a (associator (tensorObj b c) d e).hom
      (associator b c (tensorObj d e)).hom).inv
  let W := u₁ ◁ (compTensorRight (associator a (tensorObj b c) d).hom
    (tensorHom (𝟙 a) (associator b c d).hom) e).inv ▷ furtherChart a b c d e
  let R₁ := u₁ ◁ (pentagonator a (tensorObj b c) d e).hom ▷
    tensorHom (𝟙 a) (associator b c (tensorObj d e)).hom
  let R₂ := (associatorNatFirst (associator a b c).hom d e).hom ▷
    chartTriple a b c (tensorObj d e)
  let R₃ := (associator (tensorObj (tensorObj a b) c) d e).hom ◁
    (pentagonator a b c (tensorObj d e)).hom
  refine Eq.trans ?_ (key.trans ?_)
  · symm
    calc
      _ = 𝟙 _ ⊗≫ W ⊗≫ u₁ ◁ u₂ ◁ ((u₃ ≫ u₄) ◁ X.inv ≫ N ▷ (u₅ ≫ u₆)) ⊗≫
            u₁ ◁ u₂ ◁ k ◁ (m ◁ X.hom ≫ Z) ⊗≫ R₁ ⊗≫ R₂ ⊗≫ R₃ ⊗≫ 𝟙 _ := by
        simp only [u₁, u₂, u₃, u₄, u₅, u₆, X, N, k, m, Z, W, R₁, R₂, R₃, compTensorLeft,
          compTensorRight, tensorComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
          whiskerLeftIso_hom]
        bicategory
      _ = 𝟙 _ ⊗≫ W ⊗≫ u₁ ◁ u₂ ◁ N ▷ (tensorHom (𝟙 a) (chartTriple b c d e)) ⊗≫
            u₁ ◁ u₂ ◁ k ◁ (m ◁ (X.inv ≫ X.hom) ≫ Z) ⊗≫ R₁ ⊗≫ R₂ ⊗≫ R₃ ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        simp only [u₁, u₂, u₃, u₄, u₅, u₆, X, N, k, m, Z, W, R₁, R₂, R₃, compTensorLeft,
          compTensorRight, tensorComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
          whiskerLeftIso_hom]
        bicategory
      _ = _ := by
        rw [Iso.inv_hom_id]
        simp only [u₁, u₂, N, k, m, Z, W, R₁, R₂, R₃, compTensorLeft,
          compTensorRight, tensorComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
          whiskerLeftIso_hom]
        bicategory
  · let T := compTensorRight (associator a (tensorObj b c) d).hom
      (tensorHom (𝟙 a) (associator b c d).hom) e
    let Y :=
      (compTensorRight (tensorHom (associator a b c).hom (𝟙 d)) (chartTriple a b c d) e).hom ≫
      tensorHom₂ (pentagonator a b c d).hom (𝟙 _) ≫
      (compTensorRight (associator (tensorObj a b) c d).hom
        (associator a b (tensorObj c d)).hom e).inv
    let v₁ := tensorHom (associator (tensorObj a b) c d).hom (𝟙 e)
    let v₂ := tensorHom (associator a b (tensorObj c d)).hom (𝟙 e)
    let S₁ := v₁ ◁ (pentagonator a b (tensorObj c d) e).hom ▷ u₆
    let S₂ := v₁ ◁ (associator (tensorObj a b) (tensorObj c d) e).hom ◁
      (associatorNatThird a b (associator c d e).hom).inv
    let S₃ := (pentagonator (tensorObj a b) c d e).hom ▷
      (associator a b (tensorObj c (tensorObj d e))).hom
    calc
      _ = 𝟙 _ ⊗≫ u₁ ◁ T.inv ▷ furtherChart a b c d e ⊗≫
            (((u₁ ≫ u₂ ≫ u₃) ≫ u₄) ◁ X.inv ≫ ((u₁ ◁ T.hom ≫ Y) ▷ u₄) ▷ (u₅ ≫ u₆)) ⊗≫
            S₁ ⊗≫ S₂ ⊗≫ S₃ ⊗≫ 𝟙 _ := by
        simp only [u₁, u₂, u₃, u₄, u₅, u₆, v₁, X, T, Y, S₁, S₂, S₃, compTensorLeft,
          compTensorRight, tensorComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
          whiskerRightIso_inv, associatorNatThird]
        bicategory
      _ = 𝟙 _ ⊗≫ (u₁ ◁ (T.inv ≫ T.hom) ≫ Y) ▷ furtherChart a b c d e ⊗≫
            v₁ ◁ v₂ ◁ u₄ ◁ X.inv ⊗≫ S₁ ⊗≫ S₂ ⊗≫ S₃ ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        simp only [u₁, u₂, u₃, u₄, u₅, u₆, v₁, v₂, X, T, Y, S₁, S₂, S₃, compTensorLeft,
          compTensorRight, tensorComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
          whiskerRightIso_inv, associatorNatThird]
        bicategory
      _ = _ := by
        rw [Iso.inv_hom_id]
        simp only [u₁, u₄, u₆, v₁, v₂, X, Y, S₁, S₂, S₃, compTensorLeft,
          compTensorRight, tensorComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
          whiskerRightIso_inv, associatorNatThird]
        bicategory

end Canon.SymmetricMonoidalBicategoryData
