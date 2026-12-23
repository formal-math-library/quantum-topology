import Canon.Lemmas.SatakeTheory.Tori.Localisation.ColourPoints
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Structure

/-!
# New colours as sheaves on the spread prestack

Over a module with labels, further labels give one Hecke colour with these labels, and no others.
So these colours are the quasi-coherent sheaves on the spread prestack.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `SatakeTheory.exists_newColours_of_spreadSheaves`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral
open LanglandsTheory.RanTuples (Labels wholeObj)

noncomputable section

namespace SatakeTheory

/-- Over the module the further colour is the only one. -/
theorem LabelledOperator.colours_moduleObject {s m : ℕ} (l : Fin s → Fin (m + 1)) :
    LabelledOperator.colours.{u + 1}.obj ⟨PlainOperator.moduleObject s, m, l⟩ = wholeObj.{u} m :=
  congrArg (FactorisationOperad.mk (FinPtd.of 1)) (funext fun i => by fin_cases i; rfl)

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- **Sheaves on the spread prestack are the new colours** over a module with labels. -/
theorem exists_newColours_of_spreadSheaves {s m : ℕ} (l : Fin s → Fin (m + 1)) :
    ∃ E : (Prestack.QCoh (spreadPrestack X W (Labels m)) : SSet.{u + 1}) ⟶
        fibre (pullback.snd (representationFamily.proj X W) (nerveMap LabelledOperator.colours))
          (nerveEquiv.symm ⟨PlainOperator.moduleObject s, m, l⟩),
      IsEquivalence E ∧
        E ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X W m ≫ (fibre _ _).ι := by
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback (IsPullback.of_hasPullback
    (representationFamily.proj X W) (nerveMap LabelledOperator.colours.{u + 1}))
    (s := nerveEquiv.symm ⟨PlainOperator.moduleObject s, m, l⟩)
    (v := nerveEquiv.symm (wholeObj.{u} m))
    (ComposableArrows.ext₀ (LabelledOperator.colours_moduleObject l))
  have := (isCoCartesianFibration_representationFamily X W).1
  have h := isEquivalence_fromSpreadSheaves X W m
  have := h.2.1
  refine ⟨fromSpreadSheaves X W m ≫ e.inv, h.comp (isEquivalence_of_isIso e.inv), ?_⟩
  rw [Category.assoc, ← he, e.inv_hom_id_assoc]

end SatakeTheory

end
