import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Lemmas.FurtherNotions.RanRepresentations.Proofs.RanSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Cover.DiagramTStructure
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ColourDiagonals

/-!
# t-structures on sheaves over the Ran space

Let `W` be a prestack, spread over the Ran space of a curve: its points are the finite sets of
points of the curve with a map to `W` from the de Rham stack of a neighbourhood.  Suppose that the
sheaves on the prestacks spread over the powers of the curve carry t-structures for which pullback
to the diagonals is exact.  Then the sheaves over the Ran space have a t-structure for which the
restrictions to the powers of the curve are exact and detect both halves.

## Main results

* `SatakeTheory.CoarseFunctor.exists_tStructure_ranSpread`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Opposite Triangulated
open DerivedGeometry InfinityCat LanglandsStatement LanglandsTheory.RanTuples LanglandsSpectral
open FurtherNotions SSet

noncomputable section

namespace SatakeTheory.CoarseFunctor

open DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- **The t-structure on sheaves over the Ran space** from exact ones over the powers of the
curve. -/
theorem exists_tStructure_ranSpread
    (t : ∀ n : ℕ, TStructure (StableHomotopy
      (isStableCategory_qcoh (spreadPrestack X W (Labels.{u} n)))))
    (ht : ∀ {m n : ℕ} (φ : Fin (m + 1) → Fin (n + 1)), Function.Surjective φ →
      let D := StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_qcoh _)
        (underlyingPullback (spreadDiagonal X W fun i : Labels.{u} m => .up (φ i.down)))
      (∀ M, (t m).le 0 M → (t n).le 0 (D.obj M)) ∧ ∀ M, (t m).ge 0 M → (t n).ge 0 (D.obj M)) :
    ∃ T : TStructure (StableHomotopy (isStableCategory_qcoh (ranSpread X W))), ∀ d M,
      (T.le d M ↔ ∀ n, (t n).le d ((StableHomotopy.map (isStableCategory_qcoh _)
        (isStableCategory_qcoh _)
          (underlyingPullback (spreadRange X W (Labels.{u} n)))).obj M)) ∧
      (T.ge d M ↔ ∀ n, (t n).ge d ((StableHomotopy.map (isStableCategory_qcoh _)
        (isStableCategory_qcoh _)
          (underlyingPullback (spreadRange X W (Labels.{u} n)))).obj M)) := by
  obtain ⟨T, h, h'⟩ := exists_tStructure_of_sections.{u} (isStableCategory_qcoh (ranSpread X W))
    (fun I : LabelSet.{u} => isStableCategory_qcoh (spreadPrestack X W (Labels.{u} I.last)))
    (fun I => t I.last) (isCoCartesianFibration_representationFamily X W)
    (fun I => isEquivalence_fromSpreadSheaves X W I.last) (G := LabelSet.toColour.{u})
    (fun {I J} f => ⟨_, preservesSmallColimits_underlyingPullback_field _,
      carries_spreadDiagonal (φ := fun i : Labels.{u} I.last => .up (f.1 i.down)) rfl
        (fun _ => rfl) (V := 𝟙 _) (areNaturallyEquivalent_refl _), ht f.1 f.2⟩)
    (isEquivalence_ranSections X W) (ranSections_value X W)
    fun I => preservesSmallColimits_underlyingPullback_field _
  exact ⟨T, fun d M => ⟨(h d M).trans ⟨fun H n => H ⟨n⟩, fun H I => H I.last⟩,
    (h' d M).trans ⟨fun H n => H ⟨n⟩, fun H I => H I.last⟩⟩⟩

end SatakeTheory.CoarseFunctor
