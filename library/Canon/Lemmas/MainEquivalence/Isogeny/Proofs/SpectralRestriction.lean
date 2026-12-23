import Canon.Lemmas.LanglandsTheory.ModuleLabels.FromSheaves
import Canon.Lemmas.LanglandsTheory.Sections.PointPullback
import Canon.Lemmas.MainEquivalence.Isogeny.SpectralPoints

/-!
# Restriction of sheaves on local systems along a map of targets

For a map `r : W ⟶ W'` of prestacks, restriction of the spectral family of `W'` to that of `W` keeps
coCartesian edges, is restriction of representations on the colours of the factorisation operad, and
is pullback along the map of local systems in the fibres over the module.

## Main results

* `SatakeTheory.CoarseFunctor.spectralRestriction_keepColours`
* `SatakeTheory.CoarseFunctor.isCoCartesianEdge_spectralRestriction`
* `SatakeTheory.CoarseFunctor.fromSheaves_spectralRestriction`, `fromTupleSheaves_spectralRestriction`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial InfinityCat DerivedGeometry
  LanglandsStatement MainEquivalence LanglandsTheory LanglandsTheory.SpectralFibration
open DerivedGeometry.Prestack (underlyingPullback)
open LanglandsTheory.ModuleLabels (fromTupleSheaves)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k)))
  {W W' : Prestack k} (r : W ⟶ W')

omit [CharZero k] in
/-- **On the colours of the factorisation operad** restriction is restriction of representations. -/
theorem spectralRestriction_keepColours :
    spectralRestriction X r ≫ spectralFamily.keepColours X W =
      spectralFamily.keepColours X W' ≫ representationRestriction X r := by
  refine (keep_comp_pullback _ _ _ _ _ _ _ _ _ (pullback.lift_snd _ _ _) ?_).symm
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (pullback.lift_fst _ _ _))).symm
    refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (pullback.lift_fst _ _ _))).symm
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (representationPointsToLocalSystemPoints_map X r).symm)).symm
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    refine congrArg (· ≫ _) (pullback.hom_ext ?_ ?_)
    · simp only [Category.assoc, pullback.lift_fst, keptPointsMap, keptRepresentationMap]
    · simp only [Category.assoc, pullback.lift_snd, keptPointsMap, keptRepresentationMap,
        pullback.lift_snd_assoc, pullback.lift_fst]
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (pullback.lift_snd _ _ _))).symm
    refine Eq.trans ?_ (pullback.lift_snd _ _ _).symm
    refine (pullback.lift_snd_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans ?_)
    exact congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)

/-- **Restriction keeps coCartesian edges.** -/
theorem isCoCartesianEdge_spectralRestriction {e : (spectralFamily X W') _⦋1⦌}
    (he : IsCoCartesianEdge (spectralFamily.proj X W') e) :
    IsCoCartesianEdge (spectralFamily.proj X W) ((spectralRestriction X r).app _ e) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  exact Sections.isCoCartesianEdge_pullback (leftFibrations_dgPointsOver X W')
    (liftsAlongOutputs_localSystemPoints X W') (leftFibrations_dgPointsOver X W)
    (liftsAlongOutputs_localSystemPoints X W) hm.1
    (LanglandsSpectral.hasPartitionExtensions_of_isCoCartesianFamily hm) _ _ _ he

/-- **In the fibres over the module with labels** restriction is pullback of sheaves along the map
of local systems with a tuple of points. -/
theorem fromTupleSheaves_spectralRestriction (n : ℕ) :
    fromTupleSheaves X W' n ≫ (fibre _ _).ι ≫ spectralRestriction X r =
      underlyingPullback (localSystemsWithTuplesMap X r (ULift.{u} (Fin n))) ≫
        fromTupleSheaves X W n ≫ (fibre _ _).ι :=
  sectionsToFibre_spectralRestriction X r _ _ _ _ _ _ (spectralPointsMap_labelPoints X r n)

/-- **In the fibre over the module without labels** restriction is pullback of sheaves along the map
of local systems. -/
theorem fromSheaves_spectralRestriction :
    spectralFamily.fromSheaves X W' ≫ (fibre _ _).ι ≫ spectralRestriction X r =
      underlyingPullback (localSystemsMap X r) ≫ spectralFamily.fromSheaves X W ≫ (fibre _ _).ι :=
  sectionsToFibre_spectralRestriction X r _ _ _ _ _ _ (spectralPointsMap_identityPoints X r)

end SatakeTheory.CoarseFunctor

end
