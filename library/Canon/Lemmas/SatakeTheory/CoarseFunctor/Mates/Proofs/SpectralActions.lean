import Canon.Lemmas.FurtherTheory.RelativeTensor.Universal
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.TrivialActions
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.SheafActions

/-!
# Invertible sheaves act on modules of the spectral family by equivalences

In the spectral family an invertible sheaf on the spread prestack acts by an equivalence on the
modules that have the same labels.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main result

* `SatakeTheory.isEquivalence_act_spectralFamily`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet LanglandsTheory
  DerivedGeometry.Prestack SegalAction
open LanglandsTheory.RanTuples (Labels)
open LanglandsTheory.ModuleLabels (isEquivalence_fromTupleSheaves)
open LanglandsStatement.HeckeActionOperad (moduleObject)
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace SatakeTheory

open LabelledOperator

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {n : ℕ}

/-- **Invertible sheaves act by equivalences** on the modules of the spectral family. -/
theorem isEquivalence_act_spectralFamily
    {hcol : (pullback.fst (spectralFamily.proj X W) (nerveMap PlainOperator.toHecke) ≫
        spectralFamily.keepColours X W) ≫ representationFamily.proj X W =
      plainProj (spectralFamily.proj X W) ≫ nerveMap PlainOperator.colours}
    (hten : IsTensored (indexFunctor (pullback.snd (representationFamily.proj X W)
        (nerveMap (relabel ⋙ PlainOperator.colours)))) (mapHo (moduleColours hcol))
      (labelled ⟨FinPtd.of 0, Fin.elim0⟩ n) (ForgetsColours n))
    {P : (QCoh (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (representationFamily.proj X W)
        (nerveMap (relabel ⋙ PlainOperator.colours)))
          (nerveEquiv.symm (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ n) n))}
    (hP : P ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X W n ≫ (fibre _ _).ι)
    (ht : ForgetsColours n (toModuleAlone
      (labelled (withModule.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ n) n)))
    {O : (QCoh (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1}) _⦋0⦌}
    (hO : IsUnit (sheafClass O)) : (act hten (((mapHo P ⋙ fibreToFiber _ _) ⋙
      fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ n) ht).obj (hoObj O))).IsEquivalence := by
  have hQ := SpectralFibration.isCoCartesianFibration_spectralFamily X W
  have := hQ.1
  have := quasicategory_fibre (spectralFamily.proj X W)
    (nerveEquiv.symm (moduleObject.{u + 1} (n + 1)))
  obtain ⟨g, hg, hb⟩ := exists_isPair_carries_spectralFamily
    (sheafClass_structureSheaf (spreadPrestack X W (Labels.{u} n))) (𝟙 _)
  have hE := isEquivalence_fromTupleSheaves X W (n + 1)
  have := hE.1
  have := hE.2.1
  refine isEquivalence_act_of_isUnit hQ hten hP ht
    (isStableCategory_of_isEquivalence hE (isStableCategory_qcoh _))
      (FurtherTheory.hasSmallColimits_of_isEquivalence hE (isCocomplete_qcoh _)) hg hb
        (isEquivalence_of_isIso (𝟙 _)).preservesSmallColimits (fun x => ?_) hO
  have h : mapHo (𝟙 (fibre (spectralFamily.proj X W)
    (nerveEquiv.symm (moduleObject.{u + 1} (n + 1))) : SSet.{u + 1})) = 𝟭 _ :=
    congrArg Cat.Hom.toFunctor (hoFunctor.map_id _)
  rw [h]
  exact ⟨Iso.refl x⟩

end SatakeTheory
