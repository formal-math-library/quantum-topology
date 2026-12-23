import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.AloneSheaves

/-!
# Sheaves on local systems with new labels alone, as a family

The modules with new labels alone are a base change of the spectral family, and over a set of labels
they are the sheaves on local systems with a tuple of points.

## Main results

* `SatakeTheory.isPullback_aloneModules`: the base change.
* `SatakeTheory.exists_isEquivalence_aloneModules`: the modules over a set of labels.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial InfinityCat DerivedGeometry
  LanglandsStatement LanglandsTheory DerivedGeometry.Prestack
open LanglandsTheory.ModuleLabels (fromTupleSheaves isEquivalence_fromTupleSheaves)
open LanglandsTheory.SpectralFibration (isCoCartesianFibration_spectralFamily)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- The modules with new labels alone are a base change of the spectral family. -/
theorem isPullback_aloneModules :
    IsPullback (pullback.fst (plainProj (spectralFamily.proj X W)) (nerveMap
        (NewLabels.over (PlainOperator.moduleObject.{u + 1} 0) ⋙ LabelledOperator.relabel)) ≫
          pullback.fst _ _) (pullback.snd _ _) (spectralFamily.proj X W)
      (nerveMap ((NewLabels.over (PlainOperator.moduleObject.{u + 1} 0) ⋙
        LabelledOperator.relabel) ⋙ PlainOperator.toHecke)) :=
  (IsPullback.of_hasPullback _ _).paste_horiz (IsPullback.of_hasPullback _ _)

/-- **Over a set of new labels alone the modules are the sheaves on local systems with tuples.** -/
theorem exists_isEquivalence_aloneModules [CharZero k] (s : (nerve AloneLabels.{u + 1}) _⦋0⦌) :
    ∃ E : (QCoh (localSystemsWithTuples X W (ULift.{u} (Fin ((nerveEquiv s).card + 1)))) :
        SSet.{u + 1}) ⟶ fibre (pullback.snd (plainProj (spectralFamily.proj X W)) (nerveMap
          (NewLabels.over (PlainOperator.moduleObject.{u + 1} 0) ⋙ LabelledOperator.relabel))) s,
      IsEquivalence E ∧ E ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
        fromTupleSheaves X W ((nerveEquiv s).card + 1) ≫ (fibre _ _).ι := by
  obtain ⟨i, hi⟩ := exists_fibre_iso_of_isPullback (isPullback_aloneModules X W) (s := s)
    (v := nerveEquiv.symm (HeckeActionOperad.moduleObject.{u + 1} ((nerveEquiv s).card + 1)))
    (ComposableArrows.ext₀ rfl)
  have := (isCoCartesianFibration_spectralFamily X W).1
  have hE := isEquivalence_fromTupleSheaves X W ((nerveEquiv s).card + 1)
  have := hE.2.1
  refine ⟨fromTupleSheaves X W _ ≫ i.inv, hE.comp (isEquivalence_of_isIso i.inv), ?_⟩
  rw [Category.assoc, ← hi, i.inv_hom_id_assoc]

end SatakeTheory

end
