import Canon.Lemmas.InfinityCat.Proofs.RightCofinalSections
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Forgetful.Proofs.FiniteTypePoints
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.QCohComparison.LiftedPoints

/-!
# Quasi-coherent sheaves are determined at lifted points of finite type

Lifted points project to the affine points of a scheme by a trivial fibration.  A section of it
over the points of finite type, which are right cofinal, gives lifted points along which
restriction of quasi-coherent sheaves is an equivalence as soon as it is one along all.

## Main results

* `DerivedGeometry.liftedPoints.exists_finiteTypeLifts`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  InfinityCat SSet

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.liftedPoints

open _root_.DerivedGeometry
open SatakeTheory.RankOne.DerivedGeometry.DeRhamLine (finiteTypeAlgebras)

variable {k : Type u} [Field k] [CharZero k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}
  (D : DiscreteHomotopy k) (F : P.FullSubcategory ⥤ Prestack k)
  (η : P.ι ⋙ schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _) (X : P.FullSubcategory)

/-- **Lifts of the points of finite type along which restriction is an equivalence.** -/
theorem exists_finiteTypeLifts [LocallyOfFinitePresentation X.obj.hom]
    (hr : InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k)
      (Prestack.dgPoints.algebra (F.obj X) ▷ NFin.{u + 1}) (toDgPointsAt D F η X))) :
    ∃ j : nerve ((finiteTypeAlgebras k).ι ⋙
          (Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements ⟶
        (liftsAt D F η X : SSet.{u + 1}),
      j ≫ pointwiseLifts.source = nerveMap (elementsBaseMap (finiteTypeAlgebras k).ι
          ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj)) ∧
        InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k)
          (Prestack.dgPoints.algebra (F.obj X) ▷ NFin.{u + 1}) (j ≫ toDgPointsAt D F η X)) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) := quasicategory_tensorObj _ _
  have hq := isCoCartesianFibration_moduleFamilyProj (k := k)
  have := hq.1
  let N : SSet.{u + 1} := nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements
  have : Quasicategory N := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory ((affinePointsDiagram P).obj X) := inferInstanceAs (Quasicategory N)
  have hs : trivialFibrations
      (pointwiseLifts.source : (liftsAt D F η X : SSet.{u + 1}) ⟶ _) :=
    trivialFibrations_source D F η X
  have : Quasicategory (liftsAt D F η X : SSet.{u + 1}) := quasicategory_of_trivialFibrations hs
  have hlift : ∀ n : ℕ, HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u + 1}).Subcomplex).ι
      (pointwiseLifts.source : (liftsAt D F η X : SSet.{u + 1}) ⟶ _) := fun n =>
    hs _ (MorphismProperty.monomorphisms.infer_property _)
  obtain ⟨σ, hσ, -⟩ : ∃ σ : N ⟶ (liftsAt D F η X : SSet.{u + 1}),
      σ ≫ pointwiseLifts.source = 𝟙 N ∧ True :=
    let ⟨σ, h, _⟩ := exists_section_of_hasLiftingProperty_boundary _ hlift
    ⟨σ, h, trivial⟩
  have hσ' : InfinityCat.IsEquivalence σ :=
    IsEquivalence.of_comp_right (isEquivalence_of_trivialFibration _ hlift)
      (hσ.symm ▸ ⟨inferInstance, inferInstance, 𝟙 _,
        (Category.comp_id (𝟙 N)).symm ▸ areNaturallyEquivalent_refl _,
        (Category.comp_id (𝟙 N)).symm ▸ areNaturallyEquivalent_refl _⟩)
  let i : nerve ((finiteTypeAlgebras k).ι ⋙
      (Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements ⟶ N :=
    nerveMap (elementsBaseMap (finiteTypeAlgebras k).ι
    ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj))
  refine ⟨i ≫ σ, (Category.assoc i σ _).trans ((congrArg (i ≫ ·) hσ).trans (Category.comp_id i)),
    ?_⟩
  let g := toDgPointsAt D F η X ▷ NFin.{u + 1} ≫
    Prestack.dgPoints.algebra (F.obj X) ▷ NFin.{u + 1}
  have := quasicategory_coCartesianSections_of_innerFibration (moduleFamilyProj k) g
  have := quasicategory_coCartesianSections_of_innerFibration (moduleFamilyProj k)
    (σ ▷ NFin.{u + 1} ≫ g)
  have h₁ : InfinityCat.IsEquivalence
      (coCartesianSectionsRestrict (moduleFamilyProj k) g σ ≫
        coCartesianSectionsRestrict (moduleFamilyProj k) (σ ▷ NFin.{u + 1} ≫ g) i) :=
    (isEquivalenceOver_coCartesianSectionsRestrict_of_isEquivalence hq g hσ').isEquivalence.comp
      ((isRightCofinal_finiteTypePoints X.obj).isEquivalence_coCartesianSectionsRestrict hq _)
  have h₂ : InfinityCat.IsEquivalence
      (coCartesianSectionsRestrict (moduleFamilyProj k) g (i ≫ σ)) := by
    rw [coCartesianSectionsRestrict_comp] at h₁
    exact IsEquivalence.of_comp_right (isEquivalence_homOfLE_of_eq
      (by rw [comp_whiskerRight, Category.assoc]) _) h₁
  have h₃ := hr.comp h₂
  rw [coCartesianSectionsRestrict_comp] at h₃
  exact IsEquivalence.of_comp_right (isEquivalence_homOfLE_of_eq
    (by rw [comp_whiskerRight, Category.assoc]) _) h₃

end SatakeTheory.RankOne.DerivedGeometry.liftedPoints

end
