import Canon.DerivedGeometry.DeRham
import Canon.DerivedGeometry.ExteriorProduct
import Canon.Lemmas.DerivedGeometry.DeRhamLine.ConstantFamilyPullback

/-!
# Constant D-modules from the sheaves on the point

Complexes over the ground field are sheaves on the final prestack.  Their pullback to the de Rham
prestack of the spectrum of the ground field are the complexes as D-modules on it, as both have the
same value at the identity point.  So their pullback to the de Rham prestack of any prestack over
that spectrum are the constant D-modules.

## Main results

* `SatakeTheory.DeRhamLine.comp_toPoint`;
* `SatakeTheory.DeRhamLine.pullback_toPoint_evaluation`;
* `SatakeTheory.DeRhamLine.areNaturallyEquivalentOver_toPoint`;
* `SatakeTheory.DeRhamLine.exists_complexesOnPoint`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace SatakeTheory.DeRhamLine

open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.DeRhamLine

variable {k : Type u}

/-- The map to the point is natural. -/
theorem comp_toPoint [CommRing k] {X Y : Prestack k} (f : X ⟶ Y) : f ≫ toPoint Y = toPoint X :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Over.w f.hom))

/-- The identity point of the spectrum of the ground ring lies over the ground ring. -/
theorem dgPointsMap_toPoint_identity [CommRing k] :
    (dgPointsMap (toPoint (Spec ((toAnimated k).app _ (algebraVertex (groundSemifree k)))))).app _
      (Spec.dgIdentityPoint (algebraVertex (groundSemifree k))) = groundPoint k :=
  Subtype.ext (Prod.ext (Spec.proj_identityPoint _) rfl)

/-- The value of a sheaf on the point at the identity of the spectrum of the ground ring is its
value at the ground ring. -/
theorem pullback_toPoint_evaluation [CommRing k] [Algebra ℚ k] :
    pullback (toPoint (Spec ((toAnimated k).app _ (algebraVertex (groundSemifree k))))) ≫
        evaluation _ (Spec.dgIdentityPoint (algebraVertex (groundSemifree k))) =
      evaluation (point k) (groundPoint k) := by
  refine (cancel_mono (Mod (algebraVertex (groundSemifree k))).ι).1 ((Category.assoc _ _ _).trans
    ((congrArg (pullback (toPoint _) ≫ ·) (Subcomplex.lift_ι _ _)).trans
      ((coCartesianSectionsRestrict_comp_eval (moduleFamilyProj k)
        (dgPoints.algebra (point k) ▷ InfinityCat.NFin.{u + 1}) (dgPointsMap (toPoint _))
          (Spec.dgIdentityPoint (algebraVertex (groundSemifree k)))).trans ?_)))
  exact (congrArg (coCartesianSectionsEval (moduleFamilyProj k)
    (dgPoints.algebra (point k) ▷ InfinityCat.NFin.{u + 1})) dgPointsMap_toPoint_identity).trans
      (Subcomplex.lift_ι _ _).symm

variable [Field k] [CharZero k]

/-- **Constant D-modules are pulled back from the point.**  Let `V` be the complexes as D-modules
on the spectrum of the ground field and `V'` the complexes as sheaves on the point.  For every
prestack over that spectrum the pullbacks to its de Rham prestack agree. -/
theorem areNaturallyEquivalentOver_toPoint
    {q₀ : Spec ((toAnimated k).app _ (algebraVertex (groundSemifree k))) ⟶
      deRham (Spec ((toAnimated k).app _ (algebraVertex (groundSemifree k))))}
    (hq₀ : InfinityCat.IsEquivalence (pullback q₀ ≫
      evaluation (Spec ((toAnimated k).app _ (algebraVertex (groundSemifree k))))
        (Spec.dgIdentityPoint (algebraVertex (groundSemifree k)))))
    {V : nerve (SemifreeOperators (groundAlgebra k)) ⟶
      DModTensor (Spec ((toAnimated k).app _ (algebraVertex (groundSemifree k))))}
    (hV : AreNaturallyEquivalentOver (modProj _)
      (V ≫ pullback q₀ ≫ evaluation (Spec ((toAnimated k).app _ (algebraVertex (groundSemifree k))))
        (Spec.dgIdentityPoint (algebraVertex (groundSemifree k))))
      (constantForms (groundSemifree k)))
    {V' : nerve (SemifreeOperators (groundAlgebra k)) ⟶ QCohTensor (point k)}
    (hV' : AreNaturallyEquivalentOver (modProj _) (V' ≫ evaluation (point k) (groundPoint k))
      (constantForms (groundSemifree k))) {Y : Prestack k}
    (π : Y ⟶ Spec ((toAnimated k).app _ (algebraVertex (groundSemifree k)))) :
    AreNaturallyEquivalentOver (qcohProj (deRham Y)) (V' ≫ pullback (toPoint (deRham Y)))
      (V ≫ dmodPullback π) := by
  let S₀ := Spec ((toAnimated k).app _ (algebraVertex (groundSemifree k)))
  have := quasicategory_dgAlgebra k
  have := innerFibration_fst (DGAlgebra k) InfinityCat.NFin.{u + 1}
  have : Quasicategory (DGAlgebra k ⊗ InfinityCat.NFin.{u + 1} : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (fst (DGAlgebra k) InfinityCat.NFin.{u + 1})
  have hq := isCoCartesianFibration_moduleFamilyProj k
  have hp : IsCoCartesianFibration (qcohProj (deRham S₀)) := hq.isCoCartesianFibration_familiesProj
  have hY : IsCoCartesianFibration (qcohProj (deRham Y)) := hq.isCoCartesianFibration_familiesProj
  have hm := isCoCartesianFibration_modProj (k := k) (algebraVertex (groundSemifree k))
  have := hm.1
  have hproj : (pullback q₀ ≫ evaluation S₀
      (Spec.dgIdentityPoint (algebraVertex (groundSemifree k)))) ≫ modProj _ =
        qcohProj (deRham S₀) :=
    (Category.assoc _ _ _).trans ((congrArg (pullback q₀ ≫ ·) (evaluation_proj _ _)).trans
      (pullback_proj q₀))
  have hvalue : (V' ≫ pullback (toPoint (deRham S₀))) ≫ pullback q₀ ≫ evaluation S₀
      (Spec.dgIdentityPoint (algebraVertex (groundSemifree k))) =
        V' ≫ evaluation (point k) (groundPoint k) :=
    (Category.assoc _ _ _).trans (congrArg (V' ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ evaluation S₀ _) ((pullback_comp q₀ (toPoint (deRham S₀))).symm.trans
        (congrArg pullback (comp_toPoint q₀)))).trans pullback_toPoint_evaluation)))
  have h : AreNaturallyEquivalentOver (qcohProj (deRham S₀))
      (V' ≫ pullback (toPoint (deRham S₀))) V := by
    refine CatTransfer.areNaturallyEquivalentOver_of_comp hp hm (hq₀.isEquivalenceOver hp hm hproj)
      ?_
    change AreNaturallyEquivalentOver (modProj (algebraVertex (groundSemifree k)))
      ((V' ≫ pullback (toPoint (deRham S₀))) ≫ pullback q₀ ≫ evaluation S₀
        (Spec.dgIdentityPoint (algebraVertex (groundSemifree k)))) _
    exact hvalue ▸ CatTransfer.areNaturallyEquivalentOver_trans hm hV'
        (CatTransfer.areNaturallyEquivalentOver_symm hm hV)
  have := hY.1
  have h' := CatTransfer.areNaturallyEquivalentOver_comp_right (dmodPullback π)
    (dmodPullback_proj π) h
  have e : (V' ≫ pullback (toPoint (deRham S₀))) ≫ dmodPullback π =
      V' ≫ pullback (toPoint (deRham Y)) :=
    (Category.assoc _ _ _).trans (congrArg (V' ≫ ·)
      ((pullback_comp (deRhamMap π) (toPoint (deRham S₀))).symm.trans
        (congrArg pullback (comp_toPoint _))))
  rwa [e] at h'

/-- Complexes over the ground field are sheaves on the point. -/
theorem exists_complexesOnPoint :
    ∃ V : nerve (SemifreeOperators (groundAlgebra k)) ⟶ QCohTensor (point k),
      V ≫ qcohProj (point k) = SemifreeOperators.toNFin (groundAlgebra k) ∧
      AreNaturallyEquivalentOver (modProj _) (V ≫ evaluation (point k) (groundPoint k))
        (constantForms (groundSemifree k)) := by
  have := quasicategory_dgAlgebra k
  have := innerFibration_fst (DGAlgebra k) InfinityCat.NFin.{u + 1}
  have : Quasicategory (DGAlgebra k ⊗ InfinityCat.NFin.{u + 1} : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (fst (DGAlgebra k) InfinityCat.NFin.{u + 1})
  have hq := isCoCartesianFibration_moduleFamilyProj k
  obtain ⟨-, g, hg, -, hgE⟩ := (isVectAtGround hq).isEquivalenceOver
    (hq.isCoCartesianFibration_familiesProj : IsCoCartesianFibration (qcohProj (point k)))
    (isCoCartesianFibration_modProj (algebraVertex (groundSemifree k))) (evaluation_proj _ _)
  have h := CatTransfer.areNaturallyEquivalentOver_comp_left (constantForms (groundSemifree k)) hgE
  refine ⟨constantForms (groundSemifree k) ≫ g, ?_, ?_⟩
  · refine (Category.assoc _ _ _).trans
      ((congrArg (constantForms (groundSemifree k) ≫ ·) hg).trans ?_)
    rw [← constantSections_constantEval, Category.assoc, constantEval_proj, constantSections_proj]
  · have e₁ : constantForms (groundSemifree k) ≫ g ≫ evaluation (point k) (groundPoint k) =
        (constantForms (groundSemifree k) ≫ g) ≫ evaluation (point k) (groundPoint k) :=
      (Category.assoc _ _ _).symm
    have e₂ : constantForms (groundSemifree k) ≫ 𝟙 _ = constantForms (groundSemifree k) :=
      Category.comp_id _
    exact e₂ ▸ e₁ ▸ h

end SatakeTheory.DeRhamLine

end
