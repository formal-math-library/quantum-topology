import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EvaluationInverse.Homomorphism
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EvaluationPostcomposition.Transformation
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EvaluationPrecomposition
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Generators.PulledModel
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Restriction.Lift

/-!
# Restriction along evaluation is essentially surjective

When evaluation in a model is a biequivalence, its inverse followed by evaluation is compared with
the identity of the model by the chosen 1-morphisms from values of words; this lifts to the
inverse restricted to the presented bicategory. So every homomorphism out of that bicategory,
being equivalent to evaluation in a model, is equivalent to the restriction of one.

## Main results

* `SymmetricMonoidalPresentation.Free.exists_restrict_areEquivalentObjects`: every homomorphism
  out of the presented bicategory is equivalent to a restricted one.
-/

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod

universe u t v w t' v' w' t₀ v₀ w₀

namespace SymmetricMonoidalPresentation.Free

open SymmetricMonoidalComputad SymmetricMonoidalBicategoryData

variable {P : SymmetricMonoidalPresentation.{u}} {M : Type t} [Bicategory.{w, v} M]
  [SymmetricMonoidalBicategory M] {I : P.Model M}
  (hI : IsBiequivalence (evalPseudofunctor I))

set_option maxHeartbeats 2000000 in
/-- The chosen 1-morphisms form a transformation from the inverse followed by evaluation to the
identity. -/
noncomputable def evaluateInverseTransformation :
    SymmetricMonoidalTransformation (evaluate I (inverseHomomorphism hI))
      (SymmetricMonoidalHomomorphism.id M) where
  app a := liftBase hI a
  naturality f := (inverseSquare hI f).symm
  naturality_naturality {a b f g} η := by
    have h : LiesOver _ _ _ _ := liesOver_inverseMap₂ hI η
    dsimp only [LiesOver] at h
    change _ ▷ _ ≫ (inverseSquare hI g).inv = (inverseSquare hI f).inv ≫ _ ◁ η
    rw [Iso.eq_inv_comp, ← reassoc_of% h, Iso.hom_inv_id, Category.comp_id]
  naturality_id a := by
    have h : LiesOver _ _ _ _ := liesOver_inverseMapId_hom hI a
    dsimp only [LiesOver, idOver, BicatSquare.id] at h
    have h' := (Iso.inv_comp_eq _).2 (((Iso.eq_comp_inv _).2 h).trans (Category.assoc _ _ _))
    simp only [Iso.trans_inv, Iso.symm_inv] at h'
    exact h'
  naturality_comp {a b c} f g := by
    have h : LiesOver _ _ _ _ := liesOver_inverseMapComp_hom hI f g
    dsimp only [LiesOver, pasteOver] at h
    have h' := (Iso.inv_comp_eq _).2 (((Iso.eq_comp_inv _).2 h).trans (Category.assoc _ _ _))
    simp only [Iso.trans_inv, Iso.symm_inv, Category.assoc, whiskerLeftIso_inv,
      whiskerRightIso_inv] at h'
    exact h'
  tensorCell a b := comparisonSquare hI a b
  unitCell := ((λ_ _).symm ≪≫ unitComparisonOver hI).symm
  tensorCell_natural f g := by
    have h : BicatSquare.IsCompatible
        (BicatSquare.paste (BicatSquare.tensor (inverseSquare hI f) (inverseSquare hI g))
          (comparisonSquare hI _ _))
        (BicatSquare.paste (comparisonSquare hI _ _) (inverseSquare hI (tensorHom f g)))
        ((evalPseudofunctor I).map₂Iso (inverseTensorComparisonNat hI f g))
        (BicatSquare.id (tensorHom f g)) :=
      liesOver_inverseTensorComparisonNat_hom hI f g
    have r := BicatSquare.IsNatural.isCompatible_paste
      (T := (BicatSquare.tensor (inverseSquare hI f) (inverseSquare hI g)).symm)
      (T' := (inverseSquare hI (tensorHom f g)).symm) (BicatSquare.IsCompatible.rotate h)
    rw [BicatSquare.tensor_symm] at r
    exact r
  mbta1 a b c := liesOver_inverseAssociativityCell_hom hI a b c
  mbta2 a := by
    have h := liesOver_inverseLeftUnitCell_hom hI a
    have e : (λ_ _ ≪≫ ((λ_ _).symm ≪≫ unitComparisonOver hI).symm.symm :
        BicatSquare _ _ _ _) = unitComparisonOver hI := Iso.ext (Iso.hom_inv_id_assoc _ _)
    rw [← e] at h
    exact h
  mbta3 a := by
    have h := liesOver_inverseRightUnitCell_hom hI a
    have e : (λ_ _ ≪≫ ((λ_ _).symm ≪≫ unitComparisonOver hI).symm.symm :
        BicatSquare _ _ _ _) = unitComparisonOver hI := Iso.ext (Iso.hom_inv_id_assoc _ _)
    rw [← e] at h
    exact h
  bta1 a b := liesOver_inverseBraidingCell_hom hI a b

/-- An equivalence from the chosen word over the value of a word to the word itself. -/
noncomputable abbrev wordEquivalence (x : P.Free) : liftObj hI (I.evalObj x.word) ≌ x :=
  liftIdentity hI (liftBaseInverse hI (I.evalObj x.word))
    (E' := 𝟙 (I.evalObj x.word)) (WeakInverse.id (I.evalObj x.word))

/-- Its value is the chosen 1-morphism. -/
noncomputable abbrev wordEquivalenceIso (x : P.Free) :
    liftBase hI (I.evalObj x.word) ≅ I.evalHom (wordEquivalence hI x).hom :=
  (ρ_ _).symm ≪≫ liftIdentitySquare hI (liftBaseInverse hI (I.evalObj x.word))
    (E' := 𝟙 (I.evalObj x.word)) (WeakInverse.id (I.evalObj x.word)) ≪≫ ρ_ _

set_option maxHeartbeats 4000000 in
/-- The inverse restricted along evaluation is compared with the identity of `P.Free`. -/
noncomputable def restrictInverseTransformation :
    SymmetricMonoidalTransformation (restrict I (inverseHomomorphism hI))
      (SymmetricMonoidalHomomorphism.id P.Free) :=
  liftTransformation hI (H := restrict I (inverseHomomorphism hI))
    (K := SymmetricMonoidalHomomorphism.id P.Free)
    (restrictTransformation I (evaluateInverseTransformation hI))
    (fun x => (wordEquivalence hI x).hom) (fun x => wordEquivalenceIso hI x)

variable {C : Type t'} [Bicategory.{w', v'} C] [SymmetricMonoidalBicategory C]

set_option maxHeartbeats 4000000 in
include hI in
/-- Every homomorphism out of `P.Free` is equivalent to a restricted one. -/
theorem exists_restrict_areEquivalentObjects (W : SymmetricMonoidalHomomorphism P.Free C) :
    ∃ Z : SymmetricMonoidalHomomorphism M C, AreEquivalentObjects (restrict I Z) W := by
  obtain ⟨J, φ, hφ⟩ := exists_model_areEquivalentObjects W
  obtain ⟨ψ, h₁, h₂⟩ := hφ
  let θ : SymmetricMonoidalTransformation (restrict I (evaluate J (inverseHomomorphism hI)))
      (evalHomomorphism J) :=
    evaluateTransformation J (restrictInverseTransformation hI)
  have hθ : IsInternalEquivalence (B := SymmetricMonoidalHomomorphism P.Free C) θ :=
    θ.isInternalEquivalence_of_components fun x =>
      ⟨(evalEquivalence J (wordEquivalence hI x)).inv,
        ⟨(evalEquivalence J (wordEquivalence hI x)).unit⟩,
        ⟨(evalEquivalence J (wordEquivalence hI x)).counit⟩⟩
  obtain ⟨θ₀, ⟨u₀⟩, ⟨c₀⟩⟩ := hθ
  exact ⟨evaluate J (inverseHomomorphism hI), θ ≫ ψ, φ ≫ θ₀,
    ⟨((WeakInverse.mk u₀ c₀).comp (WeakInverse.mk h₂.some.symm h₁.some.symm)).unit⟩,
    ⟨((WeakInverse.mk u₀ c₀).comp (WeakInverse.mk h₂.some.symm h₁.some.symm)).counit⟩⟩

end SymmetricMonoidalPresentation.Free

end Canon
