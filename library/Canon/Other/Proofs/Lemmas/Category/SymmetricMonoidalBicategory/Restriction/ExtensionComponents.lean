import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EvaluationInverse.Pseudofunctor
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EvaluationPrecomposition
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.TransformationCopy

/-!
# Components extending a restricted transformation

Evaluation in a model `I` of `P` in `M` is assumed a biequivalence. A transformation between
homomorphisms out of `M` restricted to `P.Free` gets components at all objects of `M` by
conjugating with the chosen 1-morphisms from values of words. Changed along invertible 2-cells,
its own components are the ones at values of words, and its squares at the chosen sentences over
these 1-morphisms agree with the defining squares.
-/

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod

universe u t v w t' v' w'

namespace SymmetricMonoidalPresentation.Free

open SymmetricMonoidalComputad SymmetricMonoidalBicategoryData SymmetricMonoidalTransformation

variable {P : SymmetricMonoidalPresentation.{u}} {M : Type t} [Bicategory.{w, v} M]
  [SymmetricMonoidalBicategory M] {I : P.Model M}
  (hI : IsBiequivalence (evalPseudofunctor I)) {C : Type t'} [Bicategory.{w', v'} C]
  [SymmetricMonoidalBicategory C] {Z Z' : SymmetricMonoidalHomomorphism M C}
  (θ : SymmetricMonoidalTransformation (restrict I Z) (restrict I Z'))

/-- The image of the chosen 1-morphism from the value of a word, with an inverse. -/
noncomputable abbrev baseImage (H : SymmetricMonoidalHomomorphism M C) (a : M) :
    WeakInverse (H.map (liftBase hI a)) (H.map (liftEquivalence hI a).inv) :=
  (liftBaseInverse hI a).map H.toPseudofunctor

/-- A sentence over the chosen 1-morphism at the value of a word. -/
noncomputable def baseSentence (x : P.Free) : liftObj hI (I.evalObj x.word) ⟶ x :=
  haveI := hI.isEquivalence_mapFunctor (liftObj hI (I.evalObj x.word)) x
  ((evalPseudofunctor I).mapFunctor _ x).objPreimage (liftBase hI (I.evalObj x.word))

/-- The value of that sentence is the chosen 1-morphism, up to a 2-cell. -/
noncomputable def baseSentenceIso (x : P.Free) :
    I.evalHom (baseSentence hI x) ≅ liftBase hI (I.evalObj x.word) :=
  haveI := hI.isEquivalence_mapFunctor (liftObj hI (I.evalObj x.word)) x
  ((evalPseudofunctor I).mapFunctor _ x).objObjPreimageIso (liftBase hI (I.evalObj x.word))

/-- The extended components. -/
noncomputable abbrev extendApp (a : M) : Z.obj a ⟶ Z'.obj a :=
  Z.map (liftEquivalence hI a).inv ≫ θ.app (liftObj hI a) ≫ Z'.map (liftBase hI a)

/-- The square from a component of the transformation to the extended component. -/
noncomputable abbrev extendBaseSquare (a : M) :
    BicatSquare (Z.map (liftBase hI a)) (Z'.map (liftBase hI a)) (θ.app (liftObj hI a))
      (extendApp hI θ a) :=
  (λ_ _).symm ≪≫ whiskerRightIso (baseImage hI Z a).unit _ ≪≫ α_ _ _ _

/-- The components at values of words agree with those of the transformation. -/
noncomputable def imageIso (x : P.Free) : θ.app x ≅ extendApp hI θ (I.evalObj x.word) :=
  BicatSquare.transport (baseImage hI Z (I.evalObj x.word))
    (BicatSquare.changeEnds (Z.map₂Iso (baseSentenceIso hI x))
      (Z'.map₂Iso (baseSentenceIso hI x)) (θ.square (baseSentence hI x)))
    (extendBaseSquare hI θ (I.evalObj x.word)) (Iso.refl _)

/-- The transformation with the extended components at the values of words. -/
noncomputable abbrev imageTransformation :
    SymmetricMonoidalTransformation (restrict I Z) (restrict I Z') :=
  θ.copy (φ := fun x ↦ extendApp hI θ (I.evalObj x.word)) (imageIso hI θ)

/-- The square of the extended components at a chosen 1-morphism. -/
noncomputable abbrev baseSquare (a : M) :
    BicatSquare (Z.map (liftBase hI a)) (Z'.map (liftBase hI a))
      (extendApp hI θ (I.evalObj (liftObj hI a).word)) (extendApp hI θ a) :=
  BicatSquare.changeSides (imageIso hI θ (liftObj hI a)) (Iso.refl _) (extendBaseSquare hI θ a)

/-- At a sentence over a chosen 1-morphism the two squares agree. -/
theorem isCompatible_baseSquare (x : P.Free) :
    BicatSquare.IsCompatible ((imageTransformation hI θ).square (baseSentence hI x))
      (baseSquare hI θ (I.evalObj x.word)) (Z.map₂Iso (baseSentenceIso hI x))
      (Z'.map₂Iso (baseSentenceIso hI x)) := by
  have h₁ := BicatSquare.isNatural_transport (baseImage hI Z (I.evalObj x.word))
    (BicatSquare.changeEnds (Z.map₂Iso (baseSentenceIso hI x))
      (Z'.map₂Iso (baseSentenceIso hI x)) (θ.square (baseSentence hI x)))
    (extendBaseSquare hI θ (I.evalObj x.word)) (Iso.refl _)
  have h₂ := h₁.trans (BicatSquare.isNatural_changeSides
    (extendBaseSquare hI θ (I.evalObj x.word))
    (imageIso hI θ (liftObj hI (I.evalObj x.word))) (Iso.refl _))
  simp only [Iso.refl_hom, Category.id_comp, Category.comp_id] at h₂
  exact BicatSquare.IsCompatible.of_isNatural (BicatSquare.isCompatible_changeEnds _ _ _)
    (θ.isNatural_square_copyNaturality (imageIso hI θ) (baseSentence hI x)) h₂

end SymmetricMonoidalPresentation.Free

end Canon
