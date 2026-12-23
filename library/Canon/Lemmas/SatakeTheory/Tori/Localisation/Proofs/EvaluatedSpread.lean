import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ColourSpread
import Canon.Lemmas.SatakeTheory.Tori.Localisation.EvaluatedColours

/-!
# Evaluated local systems at the colours

A local system restricted to the spectral spaces of the colours is seen at them as before.

## Main results

* `SatakeTheory.evaluatedDGPoints_spectralPoint`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits DerivedGeometry LanglandsStatement

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) (W : Prestack k) {K : SSet.{u + 1}} {ι : Type u}

/-- Evaluated local systems as spectral points are seen at the colours. -/
theorem evaluatedDGPoints_spectralPoint :
    evaluatedDGPoints x₀ W ≫ spectralPoint X W ≫ pullback.fst _ _ = seenPoints x₀ W := by
  have h : (evaluatedPoints x₀ W ≫ restrictToColour X W) ≫ besidePoints X W =
      evaluatedPoints x₀ W ≫ keptAtColour X W := by
    refine pullback.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
      rw [← Category.assoc, Category.assoc (evaluatedPoints x₀ W), restrictToColour_toOperation,
        Category.assoc (evaluatedPoints x₀ W) (keptAtColour X W), pullback.lift_fst,
        evaluatedPoints, pullback.lift_fst, ← Category.assoc, pullback.lift_fst]
      rfl
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
      rw [Category.comp_id, Category.assoc (evaluatedPoints x₀ W), pullback.lift_snd]
  rw [spectralPoint, pullback.lift_fst, evaluatedDGPoints, pullback.lift_fst_assoc,
    representationPoints.toSpectral, ← Category.assoc, h, Category.assoc]

end SatakeTheory

end
