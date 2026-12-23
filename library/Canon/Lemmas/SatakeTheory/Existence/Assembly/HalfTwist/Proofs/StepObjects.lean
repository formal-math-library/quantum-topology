import Canon.Lemmas.SatakeTheory.Existence.Haar.Proofs.StepRetracts
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Proofs.JoinRetract

/-!
# Sheaves as objects over one step

A sheaf on `W` gives an object of the family of sheaves on the spectral space over the tuple of one
step, by its inverse image at the only label.  This keeps small colimits, and the sheaves of the
representations of a group with classifying stack `W` give the objects given at the label.

## Main results

* `SatakeTheory.classAtLabel_eq_pullbackClass`: the class at a label.
* `SatakeTheory.exists_stepObjects`: the objects.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Simplicial MonoidalCategory InfinityCat SSet
  DerivedGeometry DerivedGeometry.Prestack LanglandsStatement ClassicalLanglands
  CartesianMonoidalCategory LanglandsSpectral LanglandsTheory
open Limits (pullback pullback.fst pullback.snd pullback.lift pullback.hom_ext pullback.lift_fst
  pullback.lift_snd pullback.lift_snd_assoc)
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}

/-- **The class at a label** is the inverse image along the values there. -/
theorem classAtLabel_eq_pullbackClass {ρ : FactorisationOperation.{u + 1}}
    (j : labelPresheaf.{u}.obj (op ρ)) (R : SheafClasses W) :
    classAtLabel (leftFibrations_lift_spectralSpace X W) j.down.2 j.down.1 R =
      pullbackClass (spectralValue X W j) R := by
  let P := operationPoints (spectralSpace.toOperation X W) ρ
  let t : P ⟶ (operationTuples X).left := pullback.snd _ _ ≫ (spectralSpace X W).hom
  have ht : constLabel P j ≫ nerveMap (PresheafElements.proj labelPresheaf) =
      t ≫ (operationTuples X).hom ≫ fst _ _ :=
    (constLabel_proj P j).trans (snd_toOperation.symm.trans (Category.assoc _ _ _).symm)
  let c : P ⟶ (labelsOver X).left := (isPullback_labelsOver X).lift (constLabel P j) t ht
  have hc : IsLabelAt ρ j.down.1 c := by
    refine ⟨((isPullback_labelsOver X).lift_snd _ _ _).symm, fun x => ?_⟩
    exact congrArg (fun e : (nerve (PresheafElements labelPresheaf)) _⦋0⦌ =>
      (nerveEquiv e).elt.down.1.val) ((ConcreteCategory.congr_hom (NatTrans.congr_app
        ((isPullback_labelsOver X).lift_fst (constLabel P j) t ht) (op ⦋0⦌)) x).trans
          (const_app_zero _ _))
  rw [classAtLabel_eq _ _ hc]
  refine congrArg (fun f => pullbackClass f R) (ObjectProperty.hom_ext _
    (Over.OverMorphism.ext ?_))
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ spectralSpace.value X W)
    (pullback.hom_ext ?_ ?_))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((pullback.lift_snd_assoc _ _ _ _).trans (pullback.lift_snd _ _ _).symm))

variable [InnerFibration (sheafFamily.proj (spectralSpace.toOperation X W)
  (spectralSpace.toAlgebras X W))]

variable (X W) in
/-- **Sheaves on `W` as objects over one step**, by their inverse images at the label.  This keeps
small colimits. -/
theorem exists_stepObjects : ∃ T : (QCoh W : SSet.{u + 1}) ⟶
      (fibre (sheafFamily.proj (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W))
        (nerveEquiv.symm (steps.{u + 1} 1)) : SSet.{u + 1}),
    SSet.PreservesSmallColimits.{u} T ∧ ∀ E : (QCoh W : SSet.{u + 1}) _⦋0⦌,
      colourClass (leftFibrations_lift_spectralSpace X W) (T.app _ E) (0 : Fin 1) =
        stepClass (leftFibrations_lift_spectralSpace X W) (0 : Fin 1) (sheafClass E) := by
  have hV := leftFibrations_lift_spectralSpace X W
  let Y := steps.{u + 1} 1
  have := fun P : Prestack k => quasicategory_qcoh P
  have hF := isEquivalence_toFibre_sheafFamily (spectralSpace.toOperation X W)
    (spectralSpace.toAlgebras X W) Y
  have := hF.1
  have := hF.2.1
  obtain ⟨G, hG⟩ := exists_hom_positionSheaf (π := FactorisationOperad.toFinPtd) hV
    (σ₀ := ComposableArrows.mk₀ Y) fun a : Fin Y.index.card =>
      underlyingPullback (spectralValue X W (stepLabel (U := Y) (a := a) rfl))
  refine ⟨G ≫ toFibre _ _ _ _, PresentableObj.preservesSmallColimits_comp
    ((preservesSmallColimits_iff G).2 fun K hK D d hd => ?_) hF.preservesSmallColimits, fun E => ?_⟩
  · refine IsColimitCocone.of_isLimit_fan (isLimitPositionSheaf hV (ComposableArrows.mk₀ Y))
      (ι₁_comp_comp_eq_const G hd.1) fun a => ?_
    have h := (preservesSmallColimits_iff.{u} _).1 (preservesSmallColimits_underlyingPullback_field
      (spectralValue X W (stepLabel (U := Y) (a := a) rfl))) K hK D d hd
    rw [← hG a, ← Category.assoc] at h
    exact h
  · have h₁ : (positionSheaf hV (ComposableArrows.mk₀ Y) (0 : Fin 1)).app _ (G.app _ E) =
        (underlyingPullback (spectralValue X W (stepLabel (U := Y) (a := (0 : Fin 1)) rfl))).app _
          E := ConcreteCategory.congr_hom (NatTrans.congr_app (hG (0 : Fin 1)) (op ⦋0⦌)) E
    have h₂ : stepClass hV (0 : Fin 1) (sheafClass E) =
        pullbackClass (spectralValue X W (stepLabel (U := Y) (a := (0 : Fin 1)) rfl))
          (sheafClass E) :=
      classAtLabel_eq_pullbackClass (stepLabel (U := Y) (a := (0 : Fin 1)) rfl) (sheafClass E)
    rw [h₂, pullbackClass_sheafClass, ← h₁]
    exact colourClass_toFibre hV (G.app _ E) (0 : Fin 1)

end SatakeTheory
