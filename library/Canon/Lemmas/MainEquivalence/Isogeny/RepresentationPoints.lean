import Canon.LanglandsStatement.LocalSystemPoints.Restriction
import Canon.Lemmas.MainEquivalence.DegreeParts.SpreadMap
import Canon.Lemmas.MainEquivalence.Isogeny.KeptPullback
import Canon.MainEquivalence.RepresentationRestriction
import Canon.MainEquivalence.SpectralRestriction

/-!
# Points of representations as spectral points are natural in the target

The points of the spaces of maps from formal neighbourhoods to `W` over colours of the factorisation
operad are spectral points, and composition with a map `W ⟶ W'` commutes with this.

## Main results

* `InfinityCat.mappingFibration.postcomp_comap`: restriction of mapping objects along a map of bases
  is natural in the target.
* `MainEquivalence.representationPointsToLocalSystemPoints_map`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits CartesianMonoidalCategory InfinityCat DerivedGeometry
  LanglandsStatement LanglandsStatement.HeckeActionOperad

noncomputable section

/-- Restricting mapping objects along a map of bases commutes with maps of targets. -/
theorem InfinityCat.mappingFibration.postcomp_comap {S S' : SSet.{u}} {s : S' ⟶ S} {N W V : Over S}
    {N' : Over S'} (g : (Over.map s).obj N' ⟶ N) (f : W ⟶ V) :
    (Over.pullback s).map (postcomp N f) ≫ comap s g V =
      comap s g W ≫ postcomp N' ((Over.pullback s).map f) := by
  refine Over.OverMorphism.ext (NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _
    fun p => ?_))
  have h₁ : ((Over.pullback s).map (postcomp N f)).left ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ (postcomp N f).left := pullback.lift_fst _ _ _
  have h₂ : ((Over.pullback s).map (postcomp N f)).left ≫ pullback.snd _ _ =
      pullback.snd _ _ := pullback.lift_snd _ _ _
  refine (comapSimplex_congr s g
    (σ' := SSet.yonedaEquiv.symm ((pullback.snd (mappingFibration N W).hom s).app n p))
    (y := (postcomp N f).left.app n ((pullback.fst (mappingFibration N W).hom s).app n p))
    (h' := pairBase_comp s p)
    (congrArg SSet.yonedaEquiv.symm (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ n) p))
    (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ n) p)).trans ?_
  refine congrArg (MappingSimplex.mk _) (Over.OverMorphism.ext (pullback.hom_ext ?_ ?_))
  · refine (pullback.lift_fst _ _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))).symm)
    exact ((pullback.lift_fst_assoc _ _ _ _).trans (Category.assoc _ _ _)).symm
  · refine (pullback.lift_snd _ _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))).symm)
    exact (pullback.lift_snd _ _ _).symm

namespace MainEquivalence

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) {W W' : Prestack k}
  (r : W ⟶ W')

/-- The map of the points over operations with kept output. -/
abbrev keptRepresentationMap :=
  keptPointsMap algebraEmbedding.{u + 1} (ω₁' := representationPoints.toOperation X W)
    (ω₂' := representationPoints.toOperation X W') (g' := (representationMap X r).left)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Over.w (representationMap X r))))

/-- Maps of targets do not change the tuple at the colours. -/
theorem keptRepresentationMap_keptPointTuple :
    keptRepresentationMap X r ≫ keptPointTuple X W' = keptPointTuple X W := by
  have h₁ : keptRepresentationMap X r ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ (representationMap X r).left := pullback.lift_snd _ _ _
  have h₂ : keptRepresentationMap X r ≫ lift (pullback.fst _ _)
      (pullback.snd _ _ ≫ representationPoints.toAlgebras X W') =
        lift (pullback.fst _ _) (pullback.snd _ _ ≫ representationPoints.toAlgebras X W) := by
    refine (comp_lift _ _ _).trans (congrArg₂ lift (pullback.lift_fst _ _ _) ?_)
    rw [reassoc_of% h₁]
    exact congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (Over.w (representationMap X r))))
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
    exact h₂.trans (pullback.lift_fst _ _ _).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
    refine Eq.trans ?_ (pullback.lift_snd _ _ _).symm
    refine (isPullback_nerveMap_elements_of_iso colourToFactorisation (operationTupleFunctor X)
      (colourTupleIso X)).hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (IsPullback.lift_fst _ _ _ _)).trans
        (Eq.trans ?_ (IsPullback.lift_fst _ _ _ _).symm))
      refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
      have h₃ : (representationMap X r).left ≫ (representationPoints X W').hom =
        (representationPoints X W).hom := Over.w (representationMap X r)
      rw [reassoc_of% h₁, h₃]
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (IsPullback.lift_snd _ _ _ _)).trans
        (Eq.trans ?_ (IsPullback.lift_snd _ _ _ _).symm))
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₂)

/-- Maps of targets on tuples over colours. -/
theorem colourTarget_map :
    ((Over.pullback (colourTuples.toOperationTuples X)).map
        ((Over.pullback (operationTuples.toAlgebras X)).map r.hom)).left ≫
          (colourTarget X W').left =
      (colourTarget X W).left ≫ ((Over.pullback (heckeTuples.toAlgebras X)).map r.hom).left := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (pullback.lift_fst _ _ _))).symm
    refine Eq.trans ?_ (pullback.lift_fst_assoc _ _ _ _).symm
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (pullback.lift_snd _ _ _))).symm
    refine Eq.trans ?_ (pullback.lift_snd _ _ _).symm
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (pullback.lift_snd _ _ _))

/-- **Points of representations as spectral points are natural in the target.** -/
theorem representationPointsToLocalSystemPoints_map :
    keptRepresentationMap X r ≫ representationPointsToLocalSystemPoints X W' =
      representationPointsToLocalSystemPoints X W ≫ (localSystemPointsMap X r).left := by
  let φ := (Over.pullback (operationTuples.toAlgebras X)).map r.hom
  have h₁ := congrArg CommaMorphism.left
    (mappingFibration.postcomp_comap (colourSupportToOperationIncidence X) φ)
  have h₂ := mappingFibration.postcomp_pushBase (colourTuples.isDiscreteLeftFibration_toHecke X)
    (heckeSupportToColourSupport X) (colourTarget X W) (colourTarget X W')
    ((Over.pullback (heckeTuples.toAlgebras X)).map r.hom)
    ((Over.pullback (colourTuples.toOperationTuples X)).map φ) (colourTarget_map X r)
  have h₃ : keptRepresentationMap X r ≫ pullback.lift (pullback.snd _ _) (keptPointTuple X W')
        (keptPointTuple_toOperationTuples X W').symm =
      pullback.lift (pullback.snd _ _) (keptPointTuple X W)
        (keptPointTuple_toOperationTuples X W).symm ≫
        ((Over.pullback (colourTuples.toOperationTuples X)).map (representationMap X r)).left := by
    refine pullback.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
      refine (pullback.lift_snd _ _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))).symm)
      exact (pullback.lift_fst_assoc _ _ _ _).symm
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
      refine (keptRepresentationMap_keptPointTuple X r).trans (Eq.trans ?_
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))).symm)
      exact (pullback.lift_snd _ _ _).symm
  simp only [representationPointsToLocalSystemPoints_eq]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₃).trans
    ((Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)))
  refine congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_))
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm)

end MainEquivalence

end
