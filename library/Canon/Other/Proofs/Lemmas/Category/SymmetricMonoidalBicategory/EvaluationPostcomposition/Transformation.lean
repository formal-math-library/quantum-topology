import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EvaluationPostcomposition

/-!
# Transformations followed by evaluation in a model

A transformation between homomorphisms into `P.Free`, followed by evaluation in a model, is a
transformation between the evaluated homomorphisms.
-/

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod

universe u t v w t' v' w'

namespace SymmetricMonoidalPresentation.Free

open SymmetricMonoidalComputad SymmetricMonoidalBicategoryData

variable {P : SymmetricMonoidalPresentation.{u}} {C : Type t'} [Bicategory.{w', v'} C]
  [SymmetricMonoidalBicategory C] (J : P.Model C) {B : Type t} [Bicategory.{w, v} B]
  [SymmetricMonoidalBicategory B]

variable {H K : SymmetricMonoidalHomomorphism B P.Free}

set_option maxHeartbeats 4000000 in
/-- A transformation of homomorphisms into `P.Free`, followed by evaluation. -/
abbrev evaluateTransformation (θ : SymmetricMonoidalTransformation H K) :
    SymmetricMonoidalTransformation (evaluate J H) (evaluate J K) where
  app a := J.evalHom (θ.app a)
  naturality f := (evalPseudofunctor J).map₂Iso (θ.naturality f)
  tensorCell a b := (evalPseudofunctor J).map₂Iso (θ.tensorCell a b)
  unitCell := (evalPseudofunctor J).map₂Iso θ.unitCell
  naturality_naturality η := by
    have h := congrArg (evalCell J) (θ.naturality_naturality η)
    simp only [evalCell_comp, evalCell_whiskerLeft, evalCell_whiskerRight] at h
    exact h
  naturality_id a := by
    have h := congrArg (evalCell J) (θ.naturality_id a)
    simp only [evalCell_comp, evalCell_whiskerLeft, evalCell_whiskerRight] at h
    exact h
  naturality_comp f g := by
    have h := congrArg (evalCell J) (θ.naturality_comp f g)
    simp only [evalCell_comp, evalCell_whiskerLeft, evalCell_whiskerRight] at h
    exact h
  tensorCell_natural f g := by
    have h := congrArg (evalCell J) (θ.tensorCell_natural f g)
    simp only [evalCell_comp, evalCell_whiskerLeft, evalCell_whiskerRight, evalCell_tensorIso_hom,
      Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom] at h
    exact h
  mbta1 a b c := by
    have h := congrArg (evalCell J) (θ.mbta1 a b c)
    simp only [evalCell_comp, evalCell_whiskerLeft, evalCell_whiskerRight, evalCell_tensorIso_hom,
      Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom] at h
    exact h
  mbta2 a := by
    have h := congrArg (evalCell J) (θ.mbta2 a)
    simp only [evalCell_comp, evalCell_whiskerLeft, evalCell_whiskerRight, evalCell_tensorIso_hom,
      Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom] at h
    exact h
  mbta3 a := by
    have h := congrArg (evalCell J) (θ.mbta3 a)
    simp only [evalCell_comp, evalCell_whiskerLeft, evalCell_whiskerRight, evalCell_tensorIso_hom,
      Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom] at h
    exact h
  bta1 a b := by
    have h := congrArg (evalCell J) (θ.bta1 a b)
    simp only [evalCell_comp, evalCell_whiskerLeft, evalCell_whiskerRight, Iso.trans_hom,
      Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at h
    exact h

end SymmetricMonoidalPresentation.Free

end Canon
