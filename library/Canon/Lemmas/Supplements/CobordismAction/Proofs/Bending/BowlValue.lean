import Canon.Lemmas.Supplements.CobordismAction.Proofs.Bending.BowlUnit
import Canon.Lemmas.Supplements.CobordismAction.Proofs.Bending.IdleStrips

/-!
# Half annuli and discs in a target with duals

In a target with duals the bowl is the unit of an adjunction and the annulus is invertible.  So
half annuli with strands are attached if and only if discs with strands are.

## Main results

* `Supplements.isUnitSquare_pointValue_bowl`
* `Supplements.areAttached_half_iff_disc_of_hasDuals`
-/

open CategoryTheory Simplicial Opposite HigherBord HigherFusion CobordismLow
open HigherCat (SegalGamma NUpleSimplicialSpace IsSymmetricMonoidalComplete HasDuals)
open CobordismLow.DimensionTwo.DualPart (IsUnitSquare)
open CobordismSingularities (AreAttached loopedFaces)
open CobordismLow.Local (part Index)
open TangleGeneral.Values
open Canon (mapSpace)

noncomputable section

namespace Supplements

variable {len : Fin 3 → ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- **The bowl is the unit of an adjunction** in every theory on families. -/
theorem isUnitSquare_pointValue_bowl (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)
    (z : (mapSpace (baseDiagram len) (Local.model C)) _⦋0⦌) :
    IsUnitSquare (isPlane_chainPlane hC ⦋len 2⦌).isSegalSpace_row
      (isPlane_chainPlane hC ⦋len 2⦌).isSegalSpace_column
        (pointValue z (planeCell isRoundPair_bowl)) (pointValue z (planeCell isRoundPair_rim)) := by
  obtain ⟨f, hf⟩ := exists_theory_pointValue_eq (J := PictureCell.mk (Cell.standard len)) z
  have h := isUnitSquare_roundBowl (q := ⦋len 2⦌) hC hD f
    (isRoundPair_bowl.isRoundSelection (len := len)) (isRoundPair_rim.isRoundSelection (len := len))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl rfl
  exact (congrArg₂ (IsUnitSquare (isPlane_chainPlane hC ⦋len 2⦌).isSegalSpace_row
    (isPlane_chainPlane hC ⦋len 2⦌).isSegalSpace_column) (hf _ _ _) (hf _ _ _)).mp h

/-- **Half annuli and discs.**  For a target with duals the first parts of the annuli with strands
are attached if and only if the discs with strands are. -/
theorem areAttached_half_iff_disc_of_hasDuals (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) :
    AreAttached C (emptyPictures len) (part (loopedFaces (Set.Iic 1) (boxIndex ⦋len 2⦌))).ι
        (fun g => CobordismLow.Slices.elementMap (d := Index.mk 1 (boxIndex ⦋len 2⦌))
          (roundCell isRoundPair_half g)) ↔
      AreAttached C (emptyPictures len) (part (loopedFaces (Set.Iic 1) (boxIndex ⦋len 2⦌))).ι
        (fun g => CobordismLow.Slices.elementMap (d := Index.mk 1 (boxIndex ⦋len 2⦌))
          (roundCell isRoundPair_disc g)) :=
  areAttached_half_iff_disc hC (isUnitSquare_pointValue_bowl hC hD) (isIso_pointValue_strip hC)

end Supplements
