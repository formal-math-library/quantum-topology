import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EvaluationInverse.Lift

/-!
# The inverse pseudofunctor of evaluation in a model

When evaluation in a model is a biequivalence, conjugating by the chosen equivalences and lifting
gives a pseudofunctor from the model to the presented bicategory; every value of it has a square
over its argument, and it is determined on 2-morphisms by these squares.
-/

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod

universe u t v w

namespace SymmetricMonoidalPresentation.Free

open SymmetricMonoidalComputad SymmetricMonoidalBicategoryData

variable {P : SymmetricMonoidalPresentation.{u}} {M : Type t} [Bicategory.{w, v} M]
  [SymmetricMonoidalBicategory M] {I : P.Model M}
  (hI : IsBiequivalence (evalPseudofunctor I))

include hI

/-- The 1-morphism from the value of the chosen word to the object. -/
noncomputable abbrev liftBase (a : M) : I.evalObj (liftObj hI a).word ⟶ a :=
  (liftEquivalence hI a).hom

/-- The inverse of the 1-morphism from the value of the chosen word to the object. -/
noncomputable abbrev liftBaseInverse (a : M) :
    WeakInverse (liftBase hI a) (liftEquivalence hI a).inv :=
  .ofEquivalence (liftEquivalence hI a)

/-- The chosen sentence over a 1-morphism. -/
noncomputable abbrev inverseMap {a b : M} (f : a ⟶ b) : liftObj hI a ⟶ liftObj hI b :=
  liftHom hI (liftBaseInverse hI b) (liftBase hI a) f

/-- The square of the chosen sentence over a 1-morphism. -/
noncomputable abbrev inverseSquare {a b : M} (f : a ⟶ b) :
    BicatSquare (I.evalHom (inverseMap hI f)) f (liftBase hI a) (liftBase hI b) :=
  liftSquare hI (liftBaseInverse hI b) (liftBase hI a) f

/-- The value of the inverse on a 2-morphism. -/
noncomputable abbrev inverseMap₂ {a b : M} {f g : a ⟶ b} (η : f ⟶ g) :
    inverseMap hI f ⟶ inverseMap hI g :=
  liftCell hI (liftBaseInverse hI b) (inverseSquare hI f) (inverseSquare hI g) η

/-- The value of the inverse on a 2-morphism lies over it. -/
theorem liesOver_inverseMap₂ {a b : M} {f g : a ⟶ b} (η : f ⟶ g) :
    LiesOver (inverseSquare hI f) (inverseSquare hI g) (inverseMap₂ hI η) η :=
  liesOver_liftCell hI _ _ _ η

/-- The comparison of the inverse at an identity. -/
noncomputable abbrev inverseMapId (a : M) : inverseMap hI (𝟙 a) ≅ 𝟙 (liftObj hI a) :=
  liftIso hI (liftBaseInverse hI a) (inverseSquare hI (𝟙 a)) (idOver (liftBase hI a))
    (Iso.refl (𝟙 a))

/-- The comparison of the inverse at a composite. -/
noncomputable abbrev inverseMapComp {a b c : M} (f : a ⟶ b) (g : b ⟶ c) :
    inverseMap hI (f ≫ g) ≅ inverseMap hI f ≫ inverseMap hI g :=
  liftIso hI (liftBaseInverse hI c) (inverseSquare hI (f ≫ g))
    (pasteOver (inverseSquare hI f) (inverseSquare hI g)) (Iso.refl (f ≫ g))

set_option maxHeartbeats 2000000 in
-- Each law is checked through the evaluation of its cells.
/-- The pseudofunctor inverse to evaluation. -/
noncomputable abbrev inversePseudofunctor : M ⥤ᵖ P.Free where
  obj := liftObj hI
  map := inverseMap hI
  map₂ := inverseMap₂ hI
  map₂_id f := (liesOver_inverseMap₂ hI (𝟙 f)).eq_of hI (liftBaseInverse hI _) (LiesOver.id _) rfl
  map₂_comp η θ := (liesOver_inverseMap₂ hI (η ≫ θ)).eq_of hI (liftBaseInverse hI _)
    ((liesOver_inverseMap₂ hI η).comp (liesOver_inverseMap₂ hI θ)) rfl
  mapId := inverseMapId hI
  mapComp := inverseMapComp hI
  map₂_whisker_left {a b c} f {g h} η :=
    (liesOver_inverseMap₂ hI (f ◁ η)).eq_of hI (liftBaseInverse hI c)
      ((liesOver_liftIso_hom hI _ _ _ _).comp
        (((liesOver_inverseMap₂ hI η).whiskerLeft (inverseSquare hI f)).comp
          (liesOver_liftIso_inv hI _ _ _ _))) (by simp)
  map₂_whisker_right {a b c f g} η h :=
    (liesOver_inverseMap₂ hI (η ▷ h)).eq_of hI (liftBaseInverse hI c)
      ((liesOver_liftIso_hom hI _ _ _ _).comp
        (((liesOver_inverseMap₂ hI η).whiskerRight (inverseSquare hI h)).comp
          (liesOver_liftIso_inv hI _ _ _ _))) (by simp)
  map₂_associator {a b c d} f g h :=
    (liesOver_inverseMap₂ hI (α_ f g h).hom).eq_of hI (liftBaseInverse hI d)
      ((liesOver_liftIso_hom hI _ _ _ _).comp
        (((liesOver_liftIso_hom hI _ _ _ _).whiskerRight (inverseSquare hI h)).comp
          ((liesOver_compAssoc _ _ _).comp
            (((liesOver_liftIso_inv hI _ _ _ _).whiskerLeft (inverseSquare hI f)).comp
              (liesOver_liftIso_inv hI _ _ _ _))))) (by simp)
  map₂_left_unitor {a b} f :=
    (liesOver_inverseMap₂ hI (λ_ f).hom).eq_of hI (liftBaseInverse hI b)
      ((liesOver_liftIso_hom hI _ _ _ _).comp
        (((liesOver_liftIso_hom hI _ _ _ _).whiskerRight (inverseSquare hI f)).comp
          (liesOver_idComp _))) (by simp)
  map₂_right_unitor {a b} f :=
    (liesOver_inverseMap₂ hI (ρ_ f).hom).eq_of hI (liftBaseInverse hI b)
      ((liesOver_liftIso_hom hI _ _ _ _).comp
        (((liesOver_liftIso_hom hI _ _ _ _).whiskerLeft (inverseSquare hI f)).comp
          (liesOver_compId _))) (by simp)

end SymmetricMonoidalPresentation.Free

end Canon
