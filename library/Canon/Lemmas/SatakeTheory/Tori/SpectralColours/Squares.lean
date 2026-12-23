import Canon.LanglandsStatement.LocalSystemPoints.Restriction

/-!
# Tuples and supports at colours as base changes

The tuples over operations whose output is a colour of the factorisation operad are the base change
of all tuples of Hecke actions, and also of the tuples of the factorisation operad.  The same holds
for the points that count.

## Main results

* `SatakeTheory.isPullback_colourTuples_toHecke`,
  `SatakeTheory.isPullback_colourTuples_toOperationTuples`
* `SatakeTheory.isPullback_colourSupportToOperationIncidence`
* `SatakeTheory.isIso_heckeSupportToColourSupport`
-/

universe v u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement
  LanglandsStatement.HeckeActionOperad

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- The tuples at colours among those of Hecke actions. -/
theorem isPullback_colourTuples_toHecke :
    IsPullback (colourTuples.toHecke X) (colourTuples X).hom (heckeTuples X).hom
      (colourBaseToHecke (k := k)) := by
  refine IsPullback.of_right (h₁₂ := pullback.snd _ _) (v₁₃ := nerveMap (CategoryOfElements.π _))
    (h₂₂ := reducedHeckeChains) ?_ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback _ _).flip
  have h := (IsPullback.of_hasPullback (reducedColourChains (k := k))
    (nerveMap (CategoryOfElements.π (colourToHecke ⋙ heckeTupleFunctor X)))).flip.paste_horiz
      (isPullback_nerveMap_elements_precomp colourToHecke (heckeTupleFunctor X))
  rw [reducedColourChains_toHecke] at h
  rwa [colourTuples.toHecke, pullback.lift_snd]

/-- The tuples at colours are those of the factorisation operad. -/
theorem isPullback_colourTuples_toOperationTuples :
    IsPullback (colourTuples.toOperationTuples X) (colourTuples X).hom (operationTuples X).hom
      (colourBaseToFactorisation (k := k)) := by
  refine IsPullback.of_right (h₁₂ := pullback.snd _ _) (v₁₃ := nerveMap (CategoryOfElements.π _))
    (h₂₂ := reducedChains) ?_ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback _ _).flip
  have h := (IsPullback.of_hasPullback (reducedColourChains (k := k))
    (nerveMap (CategoryOfElements.π (colourToHecke ⋙ heckeTupleFunctor X)))).flip.paste_horiz
      (isPullback_nerveMap_elements_of_iso colourToFactorisation (operationTupleFunctor X)
        (colourTupleIso X))
  rw [reducedColourChains_toFactorisation] at h
  rwa [colourTuples.toOperationTuples, pullback.lift_snd]

/-- The nerve of a full subcategory on the objects whose images have a property is a pullback. -/
theorem isPullback_nerveMap_lift {C D : Type u} [Category.{v} C] [Category.{v} D] (F : C ⥤ D)
    {P : ObjectProperty C} {Q : ObjectProperty D} (h : ∀ c, P c ↔ Q (F.obj c)) :
    IsPullback (nerveMap (Q.lift (P.ι ⋙ F) fun c => (h c.obj).1 c.property)) (nerveMap P.ι)
      (nerveMap Q.ι) (nerveMap F) := by
  obtain rfl : P = Q.inverseImage F := funext fun c => propext (h c)
  exact isPullback_nerveMap_lift_inverseImage F Q

/-- The points that count at colours are the incidences of the factorisation operad. -/
theorem isPullback_colourSupportToOperationIncidence :
    IsPullback (colourSupportToOperationIncidence X).left (colourSupport X).hom
      (operationIncidence X).hom (colourTuples.toOperationTuples X) := by
  refine IsPullback.of_bot ?_ (Over.w (colourSupportToOperationIncidence X))
    (isPullback_colourTuples_toOperationTuples X)
  have e₁ : (colourSupport X).hom ≫ (colourTuples X).hom = pullback.fst _ _ :=
    pullback.lift_fst _ _ _
  have e₂ : (operationIncidence X).hom ≫ (operationTuples X).hom = pullback.fst _ _ :=
    pullback.lift_fst _ _ _
  rw [e₁, e₂]
  refine IsPullback.of_right (h₁₂ := pullback.snd _ _) (v₁₃ := nerveMap
    ((operationIncidenceProperty X).ι ⋙ CategoryOfElements.π (operationPairFunctor X)))
    (h₂₂ := reducedChains) ?_ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback _ _).flip
  have h := (IsPullback.of_hasPullback (reducedColourChains (k := k))
    (nerveMap ((colourSupportProperty X).ι ⋙
      CategoryOfElements.π (colourToHecke ⋙ heckePairFunctor X)))).flip.paste_horiz
      ((isPullback_nerveMap_lift (NatTrans.mapElements (colourPairIso X).hom ⋙
        Functor.Elements.precomp colourToFactorisation (operationPairFunctor X))
          (colourSupport_iff X)).paste_vert
        (isPullback_nerveMap_elements_of_iso colourToFactorisation (operationPairFunctor X)
          (colourPairIso X)))
  rw [reducedColourChains_toFactorisation] at h
  have e : (colourSupportToOperationIncidence X).left ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ nerveMap (colourSupportToIncidence X) := pullback.lift_snd _ _ _
  exact Eq.mpr (congrArg (IsPullback · _ _ _) e) h

/-- The points that count at colours, from the pairs of all tuples of Hecke actions. -/
theorem isPullback_colourSupportPairs :
    IsPullback (pullback.snd _ _ ≫ nerveMap ((heckeSupportProperty X).lift
        ((colourSupportProperty X).ι ⋙ Functor.Elements.precomp colourToHecke (heckePairFunctor X))
          fun e => e.property))
      (pullback.fst (reducedColourChains (k := k)) (nerveMap ((colourSupportProperty X).ι ⋙
        CategoryOfElements.π (colourToHecke ⋙ heckePairFunctor X))))
      (nerveMap ((heckeSupportProperty X).ι ⋙ CategoryOfElements.π (heckePairFunctor X)))
      (colourBaseToHecke ≫ reducedHeckeChains) := by
  rw [← reducedColourChains_toHecke]
  exact (IsPullback.of_hasPullback _ _).flip.paste_horiz (isPullback_colourSupport X)

/-- The points that count at colours, as points that count at Hecke actions. -/
def colourSupportToHecke : (colourSupport X).left ⟶ (heckeSupport X).left :=
  pullback.lift (pullback.fst _ _ ≫ colourBaseToHecke) (pullback.snd _ _ ≫ nerveMap _)
    ((Category.assoc _ _ _).trans (isPullback_colourSupportPairs X).w.symm)

/-- The points that count at colours are those of all tuples of Hecke actions. -/
theorem isPullback_colourSupportToHecke :
    IsPullback (colourSupportToHecke X) (colourSupport X).hom (heckeSupport X).hom
      (colourTuples.toHecke X) := by
  refine IsPullback.of_bot ?_ (pullback.hom_ext ?_ ?_) (isPullback_colourTuples_toHecke X)
  · have e₁ : (colourSupport X).hom ≫ (colourTuples X).hom = pullback.fst _ _ :=
      pullback.lift_fst _ _ _
    have e₂ : (heckeSupport X).hom ≫ (heckeTuples X).hom = pullback.fst _ _ :=
      pullback.lift_fst _ _ _
    rw [e₁, e₂]
    refine IsPullback.of_right (h₁₂ := pullback.snd _ _) (v₁₃ := nerveMap
      ((heckeSupportProperty X).ι ⋙ CategoryOfElements.π (heckePairFunctor X)))
      (h₂₂ := reducedHeckeChains) ?_ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback _ _).flip
    exact Eq.mpr (congrArg (IsPullback · _ _ _) (pullback.lift_snd _ _ _))
      (isPullback_colourSupportPairs X)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((pullback.lift_fst _ _ _).trans ?_))
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).symm
    exact (pullback.lift_fst_assoc _ _ _ _).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((pullback.lift_snd_assoc _ _ _ _).trans ?_))
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).symm
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine Eq.trans ?_ (congrArg (· ≫ nerveMap (Functor.Elements.precomp colourToHecke
      (heckeTupleFunctor X))) (pullback.lift_snd _ _ _)).symm
    exact (Category.assoc _ _ _).trans (Category.assoc _ _ _).symm

/-- The points that count over a tuple at colours, among those of Hecke actions. -/
theorem heckeSupportToColourSupport_toHecke :
    (heckeSupportToColourSupport X).left ≫ colourSupportToHecke X =
      pullback.fst (heckeSupport X).hom (colourTuples.toHecke X) := by
  refine pullback.hom_ext (f := reducedHeckeChains) (g := nerveMap
    ((heckeSupportProperty X).ι ⋙ CategoryOfElements.π (heckePairFunctor X))) ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((pullback.lift_fst_assoc _ _ _ _).trans ?_))
    refine (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (isPullback_colourTuples_toHecke X).w.symm).trans ?_)
    refine (pullback.condition_assoc _).symm.trans (congrArg (_ ≫ ·) ?_)
    exact pullback.lift_fst _ _ _
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((pullback.lift_snd_assoc _ _ _ _).trans ?_))
    exact (isPullback_colourSupport X).lift_fst _ _ _

/-- The two descriptions of the points that count at colours agree. -/
instance isIso_heckeSupportToColourSupport : IsIso (heckeSupportToColourSupport X) := by
  have hu := isPullback_colourSupportToHecke X
  have e : (heckeSupportToColourSupport X).left = ((IsPullback.of_hasPullback (heckeSupport X).hom
      (colourTuples.toHecke X)).isoIsPullback _ _ hu).hom :=
    hu.hom_ext ((heckeSupportToColourSupport_toHecke X).trans
        (IsPullback.isoIsPullback_hom_fst _ _ _ _).symm)
      ((Over.w (heckeSupportToColourSupport X)).trans
        (IsPullback.isoIsPullback_hom_snd _ _ _ _).symm)
  have : IsIso ((Over.forget _).map (heckeSupportToColourSupport X)) := by
    rw [Over.forget_map, e]
    exact Iso.isIso_hom _
  exact isIso_of_reflects_iso _ (Over.forget _)

end SatakeTheory

end
