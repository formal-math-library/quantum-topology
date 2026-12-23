import Canon.Lemmas.LanglandsTheory.ModuleLabels.LabelPoints
import Canon.Lemmas.LanglandsSpectral.CF.SectionsPullback
import Canon.Lemmas.MainEquivalence.Isogeny.RepresentationPoints
import Canon.Lemmas.SatakeTheory.Existence.Middle.Transport

/-!
# Spectral points over the module are natural in the target

The spectral points over the identity of the module, with or without labels, are points of the
prestack of local systems, with or without a tuple of points of the curve.  Composition with a map
`W ⟶ W'` commutes with this, so the sections of sheaves in the fibres of the spectral family over
the module are natural in the target.

## Main results

* `MainEquivalence.spectralPointsMap_identityPoints`, `spectralPointsMap_labelPoints`: the points.
* `MainEquivalence.sectionsToFibre_spectralRestriction`: the sections in the fibres.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits CartesianMonoidalCategory InfinityCat DerivedGeometry
  LanglandsStatement LanglandsTheory.ModuleLabels
open SatakeTheory (operationPointsMap operationPointsMap_snd_assoc)

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) {W W' : Prestack k}
  (r : W ⟶ W')

/-- Maps of targets do not change the operation. -/
theorem localSystemPointsMapDG_toOperation :
    localSystemPointsMapDG X r ≫ pullback.fst _ _ ≫ localSystemPoints.toOperation X W' =
      pullback.fst _ _ ≫ localSystemPoints.toOperation X W :=
  (pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Over.w (localSystemPointsMap X r))))))

/-- The map of the spectral points over an operation. -/
abbrev spectralPointsMap (ρ : HeckeOperation.{u}) :=
  operationPointsMap (localSystemPointsMapDG_toOperation X r) ρ

theorem spectralPointsMap_fst (ρ : HeckeOperation.{u}) :
    spectralPointsMap X r ρ ≫ pullback.snd _ _ ≫ pullback.fst _ _ =
      (pullback.snd _ _ ≫ pullback.fst _ _) ≫ (localSystemPointsMap X r).left := by
  refine (operationPointsMap_snd_assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)

theorem spectralPointsMap_snd (ρ : HeckeOperation.{u}) :
    spectralPointsMap X r ρ ≫ pullback.snd _ _ ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ pullback.snd _ _ :=
  (operationPointsMap_snd_assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))

/-! ### The module without labels -/

/-- The local system of a spectral point over the module is natural in the target. -/
theorem spectralPointsMap_identityPointsToLocalSystems :
    spectralPointsMap X r _ ≫ identityPointsToLocalSystems X W' =
      identityPointsToLocalSystems X W ≫ (localSystemsMap X r).hom.left := by
  have h₁ := congrArg CommaMorphism.left (mappingFibration.postcomp_comap
    (schemeDeRhamToSupport X) ((Over.pullback (heckeTuples.toAlgebras X)).map r.hom))
  have h₂ : spectralPointsMap X r _ ≫ pullback.lift (identityPoints.toPoints X W')
        (identityPoints.toPoints X W' ≫ localSystemPoints.toAlgebras X W')
        (identityPoints.toPoints_hom X W') =
      pullback.lift (identityPoints.toPoints X W)
        (identityPoints.toPoints X W ≫ localSystemPoints.toAlgebras X W)
        (identityPoints.toPoints_hom X W) ≫
          ((Over.pullback (moduleTuples X)).map (localSystemPointsMap X r)).left := by
    refine pullback.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
      refine (spectralPointsMap_fst X r _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))).symm)
      exact (pullback.lift_fst_assoc _ _ _ _).symm
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))).symm
      refine Eq.trans ?_ (pullback.lift_snd _ _ _).symm
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (spectralPointsMap_fst X r _)).trans ((Category.assoc _ _ _).trans ?_))
      exact congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (Over.w (localSystemPointsMap X r))))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans
    ((Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)))
  refine congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
    ((Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm))))
  refine congrArg (_ ≫ ·) (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
    congrArg (MappingSimplex.mk _) (Over.OverMorphism.ext ?_))
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (_ ≫ ·) ((pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans (Category.assoc _ _ _).symm)))

/-- **Spectral points over the module without labels are natural in the target.** -/
theorem spectralPointsMap_identityPoints :
    spectralPointsMap X r _ ≫ identityPointsToDgPoints X W' =
      identityPointsToDgPoints X W ≫ Prestack.dgPointsMap (localSystemsMap X r) := by
  refine (cancel_mono (Prestack.dgPoints _).ι).1 ?_
  refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (SSet.Subcomplex.lift_ι _ _))).trans ?_
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (SSet.Subcomplex.lift_ι _ _))).symm
  refine Eq.trans ?_ (SSet.Subcomplex.lift_ι_assoc _ _ _).symm
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp only [Category.assoc, lift_fst, whiskerRight_fst, lift_fst_assoc]
    exact spectralPointsMap_identityPointsToLocalSystems X r
  · simp only [Category.assoc, lift_snd, whiskerRight_snd]
    exact spectralPointsMap_snd X r _

/-! ### The module with labels -/

variable {X} in
/-- The local system of a spectral point is natural in the target. -/
theorem restrictToCurve_comp {K : SSet.{u + 1}} {σ : K ⟶ (heckeTuples X).left}
    (hσ : HasModuleOutput σ) (f : Over.mk σ ⟶ localSystemPoints X W) :
    restrictToCurve hσ (f ≫ localSystemPointsMap X r) =
      restrictToCurve hσ f ≫ (localSystemsMap X r).hom := by
  have h₁ := congrArg CommaMorphism.left (mappingFibration.adjunct_postcomp f
    ((Over.pullback (heckeTuples.toAlgebras X)).map r.hom))
  have h₂ := congrArg CommaMorphism.left
    (mappingFibration.adjunct_postcomp (restrictToCurve hσ f) r.hom)
  refine mappingFibration.hom_ext_adjunctMap ((adjunctMap_restrictToCurve _ _).trans ?_)
  refine Eq.trans ?_ (h₂.trans (congrArg (· ≫ _) (adjunctMap_restrictToCurve hσ f))).symm
  refine (congrArg (fun g => toTriples hσ ≫ g ≫ pullback.fst _ _) h₁).trans
    (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (toTriples hσ ≫ ·) ((Category.assoc _ _ _).trans
    (Eq.trans ?_ (Category.assoc _ _ _).symm))
  exact congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)

variable (n : ℕ)

/-- Maps of targets do not change the tuple. -/
theorem spectralPointsMap_hom :
    spectralPointsMap X r _ ≫ labelPoints.toPoints X W' n ≫ (localSystemPoints X W').hom =
      labelPoints.toPoints X W n ≫ (localSystemPoints X W).hom := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (spectralPointsMap_fst X r _)).trans ((Category.assoc _ _ _).trans ?_))
  exact congrArg (_ ≫ ·) (Over.w (localSystemPointsMap X r))

theorem spectralPointsMap_toTuples :
    spectralPointsMap X r _ ≫ labelPoints.toTuples X W' n = labelPoints.toTuples X W n := by
  rw [← cancel_mono (labelTuples X n), Category.assoc, labelPoints.toTuples_labelTuples,
    labelPoints.toTuples_labelTuples, spectralPointsMap_hom]

theorem spectralPointsMap_toLocalSystem :
    spectralPointsMap X r _ ≫ (labelPoints.toLocalSystem X W' n).left =
      (labelPoints.toLocalSystem X W n).left ≫ (localSystemsMap X r).hom.left := by
  refine (congrArg CommaMorphism.left (restrictToCurve_natural
    (labelPoints.hasModuleOutput X W' n) (spectralPointsMap X r _) _)).symm.trans ?_
  refine Eq.trans ?_ (congrArg CommaMorphism.left (restrictToCurve_comp r
    (labelPoints.hasModuleOutput X W n) _))
  exact restrictToCurve_left_congr (spectralPointsMap_hom X r n)
    ((labelPoints.hasModuleOutput X W' n).comp _) _ _ _ (spectralPointsMap_fst X r _)

/-- **Spectral points over the module with labels are natural in the target.** -/
theorem spectralPointsMap_labelPoints :
    spectralPointsMap X r _ ≫ labelPointsToDgPoints X W' n =
      labelPointsToDgPoints X W n ≫
        Prestack.dgPointsMap (localSystemsWithTuplesMap X r (ULift.{u} (Fin n))) := by
  refine (cancel_mono (Prestack.dgPoints _).ι).1 ?_
  refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (SSet.Subcomplex.lift_ι _ _))).trans ?_
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (SSet.Subcomplex.lift_ι _ _))).symm
  refine Eq.trans ?_ (SSet.Subcomplex.lift_ι_assoc _ _ _).symm
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp only [Category.assoc, lift_fst, whiskerRight_fst, lift_fst_assoc]
    refine pullback.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
      refine (spectralPointsMap_toLocalSystem X r n).trans (Eq.trans ?_
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))).symm)
      exact (pullback.lift_fst_assoc _ _ _ _).symm
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
      refine (spectralPointsMap_toTuples X r n).trans (Eq.trans ?_
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))).symm)
      exact (pullback.lift_snd _ _ _).symm
  · simp only [Category.assoc, lift_snd, whiskerRight_snd]
    exact spectralPointsMap_snd X r _

/-! ### Sections in fibres -/

variable [CharZero k] {O : HeckeActionOperad.{u + 1}}
  {s : Fin (HeckeActionOperad.toFinPtd.obj O).card} (hs : ∀ t, t = s) {Y Y' : Prestack k}

/-- **Sections in a fibre of the spectral family are natural in the target.** -/
theorem sectionsToFibre_spectralRestriction (f : Y ⟶ Y') (j : _ ⟶ (Prestack.dgPoints Y : SSet))
    (hj : j ≫ Prestack.dgPoints.algebra Y = pullback.snd _ _ ≫ pullback.snd _ _)
    (j' : _ ⟶ (Prestack.dgPoints Y' : SSet))
    (hj' : j' ≫ Prestack.dgPoints.algebra Y' = pullback.snd _ _ ≫ pullback.snd _ _)
    (h : spectralPointsMap X r (Operation.identity O s) ≫ j' = j ≫ Prestack.dgPointsMap f) :
    correspondenceFamily.sectionsToFibre hs
        (pullback.fst (localSystemPoints.toAlgebras X W') (toAnimated k) ≫
          localSystemPoints.toOperation X W')
        (pullback.snd _ _) (moduleFamilyProj k) (Prestack.dgPoints.algebra Y') j' hj' ≫
      (fibre (spectralFamily.proj X W') _).ι ≫ spectralRestriction X r =
    Prestack.underlyingPullback f ≫ correspondenceFamily.sectionsToFibre hs
        (pullback.fst (localSystemPoints.toAlgebras X W) (toAnimated k) ≫
          localSystemPoints.toOperation X W)
        (pullback.snd _ _) (moduleFamilyProj k) (Prestack.dgPoints.algebra Y) j hj ≫
      (fibre (spectralFamily.proj X W) _).ι :=
  LanglandsSpectral.ofSections_pullback hs (moduleFamilyProj k) (localSystemPointsMapDG X r)
    (localSystemPointsMapDG_toOperation X r) (pullback.lift_snd _ _ _)
    (Prestack.underlyingPullback f) rfl j' hj' j hj h

end MainEquivalence

end
