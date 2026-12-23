import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.FamilyEvaluation
import Canon.Lemmas.MainEquivalence.HorizontalSections.Proofs.LocalSystemsFunctions

/-!
# Evaluation of local systems and maps of targets

A map `f : W ⟶ W'` of prestacks sends `W`-local systems to `W'`-local systems.  This commutes with
the restriction of local systems to neighbourhoods of points.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `MainEquivalence.restrictToTuple_spreadMap`: restriction near tuples of points.
* `MainEquivalence.familyEvaluation_spreadOverMap`: restriction near the subsets of a family.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits InfinityCat DerivedGeometry LanglandsStatement
  LanglandsSpectral FurtherNotions SatakeTheory SatakeTheory.CoarseFunctor

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) {W W' : Prestack k}
  (f : W ⟶ W')

/-- Inverse images of a map of local systems along the projection to a point are its products. -/
theorem pullback_localSystemsMap (T : Prestack k) :
    ((Over.pullback T.proj).map (localSystemsMap X f).hom).left =
      (Prestack.prod.map (localSystemsMap X f) (𝟙 T)).hom.left := by
  refine pullback.hom_ext ?_ ?_
  · exact (pullback.lift_fst _ _ _).trans (congrArg Prestack.Hom.points
      (Prestack.prod.map_fst (localSystemsMap X f) (𝟙 T))).symm
  · exact (pullback.lift_snd _ _ _).trans (congrArg Prestack.Hom.points
      ((Prestack.prod.map_snd (localSystemsMap X f) (𝟙 T)).trans (Category.comp_id _))).symm

/-- **Evaluation near tuples of points** commutes with maps of targets. -/
theorem restrictToTuple_spreadMap (ι : Type u) : restrictToTuple X W ι ≫ spreadMap X f ι =
    Prestack.prod.map (localSystemsMap X f) (𝟙 _) ≫ restrictToTuple X W' ι := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  exact (congrArg (·.left) (mappingFibration.comap_postcomp (tuplesDeRham X ι).proj
    (incidencePoint X ι) f.hom)).trans (congrArg (· ≫ _) (pullback_localSystemsMap X f _))

/-- **Evaluation near the subsets of a family** commutes with maps of targets. -/
theorem familyEvaluation_spreadOverMap (A : SubsetFamily X) :
    familyEvaluation X W A ≫ spreadOverMap X f A =
      Prestack.prod.map (localSystemsMap X f) (𝟙 _) ≫ familyEvaluation X W' A := by
  refine spreadOver.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (spreadOverMap_toRan X f A)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (familyEvaluation_toRan X W A)).trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (ranEvaluation_ranSpreadMap X f)).trans ?_)))
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (familyEvaluation_toRan X W' A))).symm
    refine (Category.assoc _ _ _).symm.trans (Eq.trans (congrArg (· ≫ _) ?_)
      (Category.assoc _ _ _))
    refine Prestack.prod.hom_ext ?_ ?_
    · rw [Category.assoc, Prestack.prod.map_fst, ← Category.assoc, Prestack.prod.lift_fst,
        Category.assoc, Prestack.prod.lift_fst, Prestack.prod.map_fst]
    · rw [Category.assoc, Prestack.prod.map_snd, Category.comp_id, Prestack.prod.lift_snd,
        Category.assoc, Prestack.prod.lift_snd, ← Category.assoc, Prestack.prod.map_snd,
        Category.comp_id]
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (spreadOverMap_toBase X f A)).trans ?_)
    refine (familyEvaluation_toBase X W A).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (familyEvaluation_toBase X W' A))).symm)
    exact ((Prestack.prod.map_snd _ _).trans (Category.comp_id _)).symm

end MainEquivalence
