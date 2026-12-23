import Canon.Lemmas.PrTensor.Proofs.FibrantEnds
import Canon.Lemmas.PrTensor.Proofs.Labelling.Strings
import Canon.Lemmas.PrTensor.Proofs.Labelling.Transport
import Canon.Lemmas.PrTensor.Proofs.LineCells.Exhaustion
import Canon.Lemmas.PrTensor.Proofs.Membership.Levels
import Canon.Lemmas.PrTensor.Proofs.MoritaPr.AlgebraCompletion
import Canon.Lemmas.PrTensor.Proofs.MoritaPr.LevelwiseEquivalent
import Canon.Lemmas.PrTensor.Proofs.NormalStrings.CellData
import Canon.Lemmas.PrTensor.Proofs.NormalStrings.Ends

/-!
# The Morita category of presentable tensor categories is presented

The Morita category of algebras in the 2-category `Pr` of locally presentable linear categories has
the cells of the 3-category `Tens`: tensor categories, bimodule categories, cocontinuous bimodule
functors and transformations of these, with the composites and products of the source.

## Main results

* `PrTensor.exists_labelsStrings`: the algebras in `Pr` are labelled by these cells.
* `PrTensor.exists_tensPresentation`: the Morita category exists and is presented as `Tens`.
* `PrTensor.IsMoritaPr.nonempty_tensPresentation`: so is everything that is levelwise equivalent.
-/

universe u v

open CategoryTheory HigherCat
open HigherCat.Bridge (toGammaSpace)
open BraidedDualizability.TensModel
open BraidedDualizability.BrTensModel.Universe.GammaSpace (anchored)
open BraidedDualizability.BrTensModel.Small (UTrans)
open PrTensor.Labelling

namespace PrTensor

variable {k : Type u} [Field k]

/-- The algebras in `Pr` are labelled by the cells of presentable tensor categories. -/
theorem exists_labelsStrings {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u + 2} 3}
    (hY : IsAlgRows (prRows k) 1 Y) :
    ∃ U : UTrans (anchored (normalStrings k).stringSpace) (toGammaSpace Y),
      LabelsStrings (normalStringCellData k) U := by
  obtain ⟨ι, hι⟩ := id hY
  have hU := writesStrings_stringTrans hι fun _ _ z => vertexPoint_mem_range hι z
  exact ⟨_, hasFibrantEnds_of_isAlgRows le_rfl hY _, isExhaustive_strings hι hU,
    hU.π₀_mk_ends_eq hι⟩

/-- The Morita categories of algebras in `Pr` are levelwise equivalent to one presented as the
3-category `Tens`. -/
theorem exists_tensPresentation_of_isMoritaRows
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u + 2} 3} (hB : IsMoritaRows (prRows k) 1 B) :
    ∃ A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 3,
      Nonempty (TensPresentation k A) ∧ IsLevelwiseEquivalent A B := by
  obtain ⟨hB', Y, j, hY, kY, sY, hj⟩ := exists_isAlgRows_of_eq (N := 3) le_rfl rfl hB
  obtain ⟨U, hU⟩ := exists_labelsStrings (Y := Y) hY
  exact hU.exists_tensPresentation normalStrings.isStringDiagram kY sY j hj hB'
    ⟨fun m K => (hB'.2 m).2.1 K.unop, B, hB, isLevelwiseEquivalent_of_eqvGen (.refl _)⟩

/-- **The Morita category of algebras in `Pr` exists, presented as the 3-category `Tens`.** -/
theorem exists_tensPresentation (k : Type u) [Field k] :
    ∃ A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 3, Nonempty (TensPresentation k A) :=
  let ⟨_, hB⟩ := exists_isMoritaRows k le_rfl
  let ⟨A, hA, _⟩ := exists_tensPresentation_of_isMoritaRows hB
  ⟨A, hA⟩

/-- **The Morita category of algebras in `Pr` is presented as the 3-category `Tens`.** -/
theorem IsMoritaPr.nonempty_tensPresentation {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3}
    (hA : IsMoritaPr k 1 A) : Nonempty (TensPresentation k A) := by
  obtain ⟨kA, B, hB, hAB⟩ := hA
  obtain ⟨A', hA', hA'B⟩ := exists_tensPresentation_of_isMoritaRows hB
  exact BraidedDualizability.Transport.nonempty_tensPresentation_of_isLevelwiseEquivalent
    (hAB.trans hA'B.symm) kA hA'

end PrTensor
