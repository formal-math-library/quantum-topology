import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.QCohComparison.Proofs.Localization

/-!
# Quasi-coherent sheaves on stacks from modules at the affine points, through lifted points

The dg points of the stack of a scheme and its affine points are compared through the lifted
points.  So symmetric monoidal functors into the coCartesian sections of the family of modules
over the affine points give such functors into the sheaves on the stacks, naturally in the scheme,
and over the lifted points the two agree.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, Chapter 3.

## Main results

* `DerivedGeometry.exists_qcoh_of_pointModules`: the functors, with naturality.
-/

universe u v

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  InfinityCat SSet

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}
  (D : DiscreteHomotopy k) (F : P.FullSubcategory ⥤ Prestack k)
  (η : P.ι ⋙ schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _)

/-- The resolved algebras at the affine points of a scheme, in the base of the modules. -/
abbrev pointModulesBase (X : P.FullSubcategory) :
    (nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements : SSet.{u + 1}) ⊗
      NFin.{u + 1} ⟶ DGAlgebra k ⊗ NFin.{u + 1} :=
  (nerveMap (elementAlgebras X) ≫ resolvedPoints k) ▷ NFin.{u + 1}

/-- Composition with a map of schemes keeps the resolved algebras of the affine points. -/
theorem affinePointsDiagram_map_pointModulesBase {X Y : P.FullSubcategory} (f : Y ⟶ X) :
    (affinePointsDiagram P).map f ▷ NFin.{u + 1} ≫ pointModulesBase X = pointModulesBase Y :=
  (comp_whiskerRight _ _ _).symm

/-- **Functors into modules at the affine points give functors into the sheaves on the stacks**,
naturally, agreeing with them over the lifted points. -/
theorem exists_qcoh_of_pointModules (hη : ∀ X, IsUniversalMapTo IsDerivedStack (η.app X))
    (C : P.FullSubcategory → SSet.{u + 1}) (r : ∀ X, C X ⟶ NFin.{u + 1})
    (A : ∀ X, C X ⟶ (coCartesianSections (moduleFamilyProj k) (pointModulesBase X) :
      SSet.{u + 1}))
    (hA : ∀ X, IsSymMonFunctor (r X) (coCartesianSectionsProj (moduleFamilyProj k)
      (pointModulesBase X)) (A X)) :
    ∃ Φ : ∀ X, C X ⟶ (Prestack.QCohTensor (F.obj X) : SSet.{u + 1}),
      (∀ X, IsSymMonFunctor (r X) (Prestack.qcohProj (F.obj X)) (Φ X)) ∧
      (∀ X, InfinityCat.IsEquivalence (A X) → InfinityCat.IsEquivalence (Φ X)) ∧
      (∀ X, AreNaturallyEquivalentOver
        (coCartesianSectionsProj (moduleFamilyProj k)
          (liftedPoints.algebra D F η X ▷ NFin.{u + 1}))
        (Φ X ≫ coCartesianSectionsRestrictTo (moduleFamilyProj k)
          (liftedPoints.toDgPointsAt D F η X)
          (liftedPoints.toDgPointsAt_algebra_whiskerRight D F η X))
        (A X ≫ coCartesianSectionsRestrictTo (moduleFamilyProj k)
          (liftedPoints.sourceAt D F η X) (liftedPoints.sourceAt_algebra D F η X))) ∧
      ∀ {X Y} (f : Y ⟶ X) (ρ : C X ⟶ C Y),
        AreNaturallyEquivalentOver
          (coCartesianSectionsProj (moduleFamilyProj k) (pointModulesBase Y))
          (ρ ≫ A Y) (A X ≫ coCartesianSectionsRestrictTo (moduleFamilyProj k)
            ((affinePointsDiagram P).map f) (affinePointsDiagram_map_pointModulesBase f)) →
        AreNaturallyEquivalentOver (Prestack.qcohProj (F.obj Y)) (ρ ≫ Φ Y)
          (Φ X ≫ Prestack.pullback (F.map f)) := by
  have hT := isEquivalence_toAnimated k
  have hM : IsCoCartesianFibration (moduleFamilyProj k) := isCoCartesianFibration_moduleFamilyProj k
  obtain ⟨XM, qM, j, hqM, hj, hw⟩ :=
    IsCoCartesianFamily.exists_replacement (isCoCartesianFamily_moduleFamilyProj k) hT
  have hdesc := isEquivalence_restrict_descentCone hT (fun R S φ hφ X hX hR =>
    (((modules_satisfy_flatDescent_proved k).2 R S φ hφ).2 X hX hR).2.2.2.1) hqM.1 hj hw
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) := quasicategory_tensor_NFin _
  have := hM.1
  have hΓ : ∀ {K : SSet.{u + 1}} (g : K ⊗ NFin.{u + 1} ⟶ DGAlgebra k ⊗ NFin.{u + 1}),
      IsCoCartesianFibration (coCartesianSectionsProj (moduleFamilyProj k) g) := fun _ =>
    hM.isCoCartesianFibration_familiesProj
  have hRd : ∀ X, IsEquivalenceOver (Prestack.qcohProj (F.obj X)) _
      (coCartesianSectionsRestrictTo (moduleFamilyProj k) (liftedPoints.toDgPointsAt D F η X)
        (liftedPoints.toDgPointsAt_algebra_whiskerRight D F η X)) := fun X =>
    have h : InfinityCat.IsEquivalence (coCartesianSectionsRestrictTo (moduleFamilyProj k)
        (liftedPoints.toDgPointsAt D F η X)
        (liftedPoints.toDgPointsAt_algebra_whiskerRight D F η X)) :=
      (liftedPoints.isEquivalence_restrict_toDgPointsAt D F η X hT hM hqM.1 hj hw hdesc
        (hη X)).comp (isEquivalence_homOfLE_of_eq
          (liftedPoints.toDgPointsAt_algebra_whiskerRight D F η X) _)
    h.isEquivalenceOver (hΓ _) (hΓ _) (coCartesianSectionsRestrictTo_proj _ _)
  have hRs := fun X => (liftedPoints.isEquivalence_restrictTo_sourceAt D F η X).isEquivalenceOver
    (hΓ _) (hΓ _) (coCartesianSectionsRestrictTo_proj (liftedPoints.sourceAt D F η X)
      (liftedPoints.sourceAt_algebra D F η X))
  have hRsc := fun X => (CatTransfer.exists_inverse_preserving (hΓ _) (hΓ _) (hRs X)).2.1
  choose Φ hΦp hΦc hΦ using fun X => CatTransfer.exists_factor (hΓ _) (hΓ _) (hRd X)
    (A X ≫ coCartesianSectionsRestrictTo (moduleFamilyProj k)
      (liftedPoints.sourceAt D F η X) (liftedPoints.sourceAt_algebra D F η X))
    (by rw [Category.assoc, (hRs X).1, (hA X).1])
    fun a ha => hRsc X _ ((hA X).2 a ha)
  refine ⟨Φ, fun X => ⟨hΦp X, hΦc X⟩, fun X hX => ?_, hΦ, fun {X Y} f ρ hρ => ?_⟩
  · have : Quasicategory (Prestack.QCohTensor (F.obj X) : SSet.{u + 1}) :=
      quasicategory_coCartesianSections_of_innerFibration _ _
    have := quasicategory_coCartesianSections_of_innerFibration (moduleFamilyProj k)
      (pointModulesBase X)
    have := quasicategory_coCartesianSections_of_innerFibration (moduleFamilyProj k)
      (liftedPoints.algebra D F η X ▷ NFin.{u + 1})
    exact IsEquivalence.of_comp_right (hRd X).isEquivalence
      ((hX.comp (hRs X).isEquivalence).of_areNaturallyEquivalent
        (hΦ X).areNaturallyEquivalent.symm)
  · let β := coCartesianSectionsRestrictTo (moduleFamilyProj k) (liftsMap D F η f)
      (g := liftedPoints.algebra D F η X ▷ NFin.{u + 1})
      (g₁ := liftedPoints.algebra D F η Y ▷ NFin.{u + 1})
      (by
        rw [← comp_whiskerRight, liftedPoints.algebra, liftedPoints.algebra,
          reassoc_of% (liftsMap_source D F η f)]
        rfl)
    have hm : (affinePointsDiagram P).map f ▷ NFin.{u + 1} ≫ pointModulesBase X =
        pointModulesBase Y := affinePointsDiagram_map_pointModulesBase f
    have hsrc : coCartesianSectionsRestrictTo (moduleFamilyProj k)
          (liftedPoints.sourceAt D F η X) (liftedPoints.sourceAt_algebra D F η X) ≫ β =
        coCartesianSectionsRestrictTo (moduleFamilyProj k) ((affinePointsDiagram P).map f) hm ≫
          coCartesianSectionsRestrictTo (moduleFamilyProj k)
            (liftedPoints.sourceAt D F η Y) (liftedPoints.sourceAt_algebra D F η Y) :=
      coCartesianSectionsRestrictTo_square (liftsMap_source D F η f) _ _ _ _
    refine CatTransfer.areNaturallyEquivalentOver_factor_square (hΓ _) (hΓ _) (hRd Y)
      (α := Prestack.pullback (F.map f)) (β := β)
      (coCartesianSectionsRestrictTo_proj _ _)
      (coCartesianSectionsRestrictTo_square (liftedPoints.liftsMap_toDgPointsAt D F η f)
        (liftedPoints.toDgPointsAt_algebra_whiskerRight D F η X) _
        (by rw [← comp_whiskerRight, Prestack.dgPointsMap_algebra]) _) ?_ (hΦ X) (hΦ Y)
    have := (hΓ (liftedPoints.algebra D F η Y ▷ NFin.{u + 1})).1
    refine (congrArg₂ (AreNaturallyEquivalentOver _) ?_ ?_).mp
      (CatTransfer.areNaturallyEquivalentOver_comp_right _ (hRs Y).1 hρ)
    · exact Category.assoc _ _ _
    · exact ((Category.assoc _ _ _).trans (congrArg (A X ≫ ·) hsrc.symm)).trans
        (Category.assoc _ _ _).symm

end SatakeTheory.RankOne.DerivedGeometry

end
