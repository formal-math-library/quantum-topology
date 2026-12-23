import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.FunctorBicategory
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.FreeEvaluation

/-!
# Postcomposition with evaluation in a model

For a model `J` of a presentation `P` in `C`, evaluation `P.Free → C` respects the whole structure
strictly. So a symmetric monoidal homomorphism into `P.Free`, and every transformation between
such homomorphisms, followed by evaluation in `J` is given by evaluating its values.
-/

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod

universe u t v w t' v' w'

namespace SymmetricMonoidalPresentation.Free

open SymmetricMonoidalComputad SymmetricMonoidalBicategoryData

variable {P : SymmetricMonoidalPresentation.{u}} {C : Type t'} [Bicategory.{w', v'} C]
  [SymmetricMonoidalBicategory C] (J : P.Model C)

section Values

variable {a b c a' b' : P.Free}

/-- The value of an identity is an identity. -/
theorem evalCell_id (f : a ⟶ b) : evalCell J (𝟙 f) = 𝟙 (J.evalHom f) :=
  rfl

/-- The value of a composite is the composite of the values. -/
theorem evalCell_comp {f g h : a ⟶ b} (p : f ⟶ g) (q : g ⟶ h) :
    evalCell J (p ≫ q) = evalCell J p ≫ evalCell J q :=
  Quotient.inductionOn₂ p q fun _ _ ↦ rfl

/-- The value of a 2-morphism whiskered on the left. -/
theorem evalCell_whiskerLeft (f : a ⟶ b) {g h : b ⟶ c} (p : g ⟶ h) :
    evalCell J (f ◁ p) = J.evalHom f ◁ evalCell J p :=
  Quotient.inductionOn p fun _ ↦ rfl

/-- The value of a 2-morphism whiskered on the right. -/
theorem evalCell_whiskerRight {f g : a ⟶ b} (p : f ⟶ g) (h : b ⟶ c) :
    evalCell J (p ▷ h) = evalCell J p ▷ J.evalHom h :=
  Quotient.inductionOn p fun _ ↦ rfl

/-- The value of a tensor product of 2-morphisms. -/
theorem evalCell_tensorHom₂ {f g : a ⟶ b} {f' g' : a' ⟶ b'} (p : f ⟶ g) (q : f' ⟶ g') :
    evalCell J (tensorHom₂ p q) = tensorHom₂ (evalCell J p) (evalCell J q) :=
  Quotient.inductionOn₂ p q fun _ _ ↦ rfl

/-- The value of a tensor product of invertible 2-morphisms. -/
theorem evalCell_tensorIso_hom {f g : a ⟶ b} {f' g' : a' ⟶ b'} (p : f ≅ g) (q : f' ≅ g') :
    evalCell J (tensorIso p q).hom = tensorHom₂ (evalCell J p.hom) (evalCell J q.hom) :=
  evalCell_tensorHom₂ J p.hom q.hom

/-- The inverse of the value of a tensor product of invertible 2-morphisms. -/
theorem evalCell_tensorIso_inv {f g : a ⟶ b} {f' g' : a' ⟶ b'} (p : f ≅ g) (q : f' ≅ g') :
    evalCell J (tensorIso p q).inv = tensorHom₂ (evalCell J p.inv) (evalCell J q.inv) :=
  evalCell_tensorHom₂ J p.inv q.inv

end Values

/-- The value of an equivalence of words. -/
abbrev evalEquivalence {a b : P.Free} (e : a ≌ b) : J.evalObj a.word ≌ J.evalObj b.word where
  hom := J.evalHom e.hom
  inv := J.evalHom e.inv
  unit := (evalPseudofunctor J).map₂Iso e.unit
  counit := (evalPseudofunctor J).map₂Iso e.counit
  left_triangle := Iso.ext (by
    have h := congrArg (evalCell J) (congrArg Iso.hom e.left_triangle)
    simp only [leftZigzagIso, bicategoricalIsoComp, BicategoricalCoherence.iso, evalCell_comp,
      evalCell_whiskerLeft, evalCell_whiskerRight, Iso.trans_hom, Iso.symm_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom] at h
    exact h)

variable {B : Type t} [Bicategory.{w, v} B]

/-- A pseudofunctor into `P.Free`, followed by evaluation. -/
abbrev evaluatePseudofunctor (G : B ⥤ᵖ P.Free) : B ⥤ᵖ C where
  obj a := J.evalObj (G.obj a).word
  map f := J.evalHom (G.map f)
  map₂ η := evalCell J (G.map₂ η)
  map₂_id f := congrArg (evalCell J) (G.map₂_id f)
  map₂_comp η θ := (congrArg (evalCell J) (G.map₂_comp η θ)).trans (evalCell_comp J _ _)
  mapId a := (evalPseudofunctor J).map₂Iso (G.mapId a)
  mapComp f g := (evalPseudofunctor J).map₂Iso (G.mapComp f g)
  map₂_whisker_left f _ _ η := (congrArg (evalCell J) (G.map₂_whisker_left f η)).trans
    (by simp [evalCell_comp, evalCell_whiskerLeft])
  map₂_whisker_right η h := (congrArg (evalCell J) (G.map₂_whisker_right η h)).trans
    (by simp [evalCell_comp, evalCell_whiskerRight])
  map₂_associator f g h := (congrArg (evalCell J) (G.map₂_associator f g h)).trans
    (by simp [evalCell_comp, evalCell_whiskerLeft, evalCell_whiskerRight]; rfl)
  map₂_left_unitor f := (congrArg (evalCell J) (G.map₂_left_unitor f)).trans
    (by simp [evalCell_comp, evalCell_whiskerRight]; rfl)
  map₂_right_unitor f := (congrArg (evalCell J) (G.map₂_right_unitor f)).trans
    (by simp [evalCell_comp, evalCell_whiskerLeft]; rfl)

variable [SymmetricMonoidalBicategory B]

set_option maxHeartbeats 4000000 in
/-- Homomorphism data into `P.Free`, followed by evaluation. -/
abbrev evaluateData (G : SymmetricMonoidalHomomorphismData B P.Free) :
    SymmetricMonoidalHomomorphismData B C where
  toPseudofunctor := evaluatePseudofunctor J G.toPseudofunctor
  tensorComparison a b := evalEquivalence J (G.tensorComparison a b)
  tensorComparisonNat f g := (evalPseudofunctor J).map₂Iso (G.tensorComparisonNat f g)
  unitComparison := evalEquivalence J G.unitComparison
  associativityCell a b c := (evalPseudofunctor J).map₂Iso (G.associativityCell a b c)
  leftUnitCell a := (evalPseudofunctor J).map₂Iso (G.leftUnitCell a)
  rightUnitCell a := (evalPseudofunctor J).map₂Iso (G.rightUnitCell a)
  braidingCell a b := (evalPseudofunctor J).map₂Iso (G.braidingCell a b)
  tensorComparisonNat_natural η θ := by
    have h := congrArg (evalCell J) (G.tensorComparisonNat_natural η θ)
    simp only [evalCell_comp, evalCell_whiskerLeft, evalCell_whiskerRight, evalCell_tensorHom₂] at h
    exact h
  tensorComparisonNat_id a b := Iso.ext (by
    have h := congrArg (evalCell J) (congrArg Iso.hom (G.tensorComparisonNat_id a b))
    simp only [evalCell_comp, evalCell_whiskerLeft, evalCell_whiskerRight, evalCell_tensorIso_hom,
      Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at h
    exact h)
  tensorComparisonNat_comp f f' g g' := Iso.ext (by
    have h := congrArg (evalCell J) (congrArg Iso.hom (G.tensorComparisonNat_comp f f' g g'))
    simp only [evalCell_comp, evalCell_whiskerLeft, evalCell_whiskerRight, evalCell_tensorIso_hom,
      Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at h
    exact h)
  associativityCell_natural f g h := by
    have e := congrArg (evalCell J) (G.associativityCell_natural f g h)
    simp only [evalCell_comp, evalCell_whiskerLeft, evalCell_whiskerRight, evalCell_tensorIso_hom,
      Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom] at e
    exact e
  leftUnitCell_natural f := by
    have e := congrArg (evalCell J) (G.leftUnitCell_natural f)
    simp only [evalCell_comp, evalCell_whiskerLeft, evalCell_whiskerRight, evalCell_tensorIso_hom,
      Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom] at e
    exact e
  rightUnitCell_natural f := by
    have e := congrArg (evalCell J) (G.rightUnitCell_natural f)
    simp only [evalCell_comp, evalCell_whiskerLeft, evalCell_whiskerRight, evalCell_tensorIso_hom,
      Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom] at e
    exact e
  braidingCell_natural f g := by
    have e := congrArg (evalCell J) (G.braidingCell_natural f g)
    simp only [evalCell_comp, evalCell_whiskerLeft, evalCell_whiskerRight, Iso.trans_hom,
      Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at e
    exact e

set_option maxHeartbeats 4000000 in
/-- A homomorphism into `P.Free`, followed by evaluation. -/
abbrev evaluate (G : SymmetricMonoidalHomomorphism B P.Free) :
    SymmetricMonoidalHomomorphism B C where
  toSymmetricMonoidalHomomorphismData := evaluateData J G.toSymmetricMonoidalHomomorphismData
  hta1 a b c d := by
    have h := G.hta1 a b c d
    dsimp only [SymmetricMonoidalHomomorphismData.HTA1,
      SymmetricMonoidalHomomorphismData.tensorComparisonNatFirst,
      SymmetricMonoidalHomomorphismData.tensorComparisonNatSecond,
      SymmetricMonoidalHomomorphismData.mapComp₃, bicategoricalComp, bicategoricalIsoComp,
      BicategoricalCoherence.iso] at h ⊢
    replace h := congrArg (evalCell J) h
    simp only [evalCell_comp, evalCell_whiskerLeft, evalCell_whiskerRight, evalCell_tensorHom₂,
      evalCell_tensorIso_hom, evalCell_tensorIso_inv, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
      Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
      whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, evalCell_id] at h
    exact h
  hta2 a b := by
    have h := G.hta2 a b
    dsimp only [SymmetricMonoidalHomomorphismData.HTA2,
      SymmetricMonoidalHomomorphismData.tensorComparisonNatFirst,
      SymmetricMonoidalHomomorphismData.tensorComparisonNatSecond,
      SymmetricMonoidalHomomorphismData.mapComp₃, bicategoricalComp, bicategoricalIsoComp,
      BicategoricalCoherence.iso] at h ⊢
    replace h := congrArg (evalCell J) h
    simp only [evalCell_comp, evalCell_whiskerLeft, evalCell_whiskerRight, evalCell_tensorHom₂,
      evalCell_tensorIso_hom, evalCell_tensorIso_inv, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
      Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, Iso.refl_hom,
      Iso.refl_inv, evalCell_id] at h
    exact h
  bha1 a b c := by
    have h := G.bha1 a b c
    dsimp only [SymmetricMonoidalHomomorphismData.BHA1,
      SymmetricMonoidalHomomorphismData.tensorComparisonNatFirst,
      SymmetricMonoidalHomomorphismData.tensorComparisonNatSecond,
      SymmetricMonoidalHomomorphismData.mapComp₃, bicategoricalComp, bicategoricalIsoComp,
      BicategoricalCoherence.iso] at h ⊢
    replace h := congrArg (evalCell J) h
    simp only [evalCell_comp, evalCell_whiskerLeft, evalCell_whiskerRight, evalCell_tensorHom₂,
      evalCell_tensorIso_hom, evalCell_tensorIso_inv, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
      Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, Iso.refl_hom,
      Iso.refl_inv, evalCell_id] at h
    exact h
  bha2 a b c := by
    have h := G.bha2 a b c
    dsimp only [SymmetricMonoidalHomomorphismData.BHA2,
      SymmetricMonoidalHomomorphismData.associativityCellInv,
      SymmetricMonoidalHomomorphismData.tensorComparisonNatFirst,
      SymmetricMonoidalHomomorphismData.tensorComparisonNatSecond,
      SymmetricMonoidalHomomorphismData.mapComp₃, bicategoricalComp, bicategoricalIsoComp,
      BicategoricalCoherence.iso] at h ⊢
    replace h := congrArg (evalCell J) h
    simp only [evalCell_comp, evalCell_whiskerLeft, evalCell_whiskerRight, evalCell_tensorHom₂,
      evalCell_tensorIso_hom, evalCell_tensorIso_inv, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
      Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, Iso.refl_hom,
      Iso.refl_inv, evalCell_id] at h
    exact h
  sha1 a b := by
    have h := G.sha1 a b
    dsimp only [SymmetricMonoidalHomomorphismData.SHA1,
      bicategoricalComp, bicategoricalIsoComp,
      BicategoricalCoherence.iso] at h ⊢
    replace h := congrArg (evalCell J) h
    simp only [evalCell_comp, evalCell_whiskerLeft, evalCell_whiskerRight, Iso.trans_hom,
      Iso.symm_hom, whiskerRightIso_hom, Iso.refl_hom, evalCell_id] at h
    exact h

end SymmetricMonoidalPresentation.Free

end Canon
