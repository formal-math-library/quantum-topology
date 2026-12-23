import Canon.Lemmas.PrTensor.Proofs.FibrantEnds
import Canon.Lemmas.PrTensor.Proofs.GridCells.AllCells
import Canon.Lemmas.PrTensor.Proofs.Labelling.Grids
import Canon.Lemmas.PrTensor.Proofs.Labelling.Transport
import Canon.Lemmas.PrTensor.Proofs.Membership.Grids
import Canon.Lemmas.PrTensor.Proofs.MoritaPr.AlgebraCompletion
import Canon.Lemmas.PrTensor.Proofs.MoritaPr.LevelwiseEquivalent
import Canon.Lemmas.PrTensor.Proofs.NormalGrids.CellDiagrams
import Canon.Lemmas.PrTensor.Proofs.NormalGrids.Ends

/-!
# The Morita category of presentable braided tensor categories is presented

The Morita category of algebras with two compatible multiplications in the 2-category `Pr` of
locally presentable linear categories has the cells of the 4-category `BrTens`: braided tensor
categories, central algebras, centered bimodule categories, their functors and transformations, with
the composites and products of the source.

## Main results

* `PrTensor.exists_labelsGrids`: the algebras in `Pr` are labelled by these cells.
* `PrTensor.IsMoritaPr.nonempty_brTensPresentation`: the Morita category is presented as `BrTens`.
* `PrTensor.exists_brTensPresentation`: it exists.
-/

universe u v

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace
open HigherCat.Bridge (toGammaSpace)
open BraidedDualizability.BrTensModel
open BraidedDualizability.BrTensModel.Small (UTrans)
open PrTensor.Labelling

namespace PrTensor

variable {k : Type u} [Field k]

/-- The algebras with two multiplications in `Pr` are labelled by the cells of presentable braided
tensor categories. -/
theorem exists_labelsGrids {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u + 2} 4}
    (hY : IsAlgRows (prRows k) 2 Y) :
    ∃ U : UTrans (normalGrids k).constantPoints (toGammaSpace Y),
      LabelsGrids (normalGridCellData k).labels U := by
  obtain ⟨ι, hι⟩ := id hY
  have hU := writesGrids_gridTrans hι fun _ _ z => vertexPoint_mem_range hι z
  exact ⟨_, hasFibrantEnds_of_isAlgRows one_le_two hY _,
    hU.hasPlaneDiagrams.isExhaustive hι fun _ => .of_isIso _, fun f _ => hU.π₀_mk_ends_eq hι f⟩

/-- The Morita categories of algebras with two multiplications in `Pr` are levelwise equivalent to
one with the labels of the 4-category `BrTens`. -/
theorem exists_brTensLabels_of_isMoritaRows
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u + 2} 4} (hB : IsMoritaRows (prRows k) 2 B) :
    ∃ A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4,
      Nonempty (BrTensLabels (⊤ : SubBrTens k) A) ∧ IsLevelwiseEquivalent A B := by
  obtain ⟨hB', Y, j, hY, kY, sY, hj⟩ := exists_isAlgRows_of_eq (N := 4) one_le_two rfl hB
  obtain ⟨U, hU⟩ := exists_labelsGrids (Y := Y) hY
  exact hU.exists_brTensLabels (normalGridCellData k).composites
    (normalGridCellData k).products kY sY j hj hB'

/-- The identity carries the labels of `BrTens` to themselves. -/
theorem BrTensLabels.isCarried_id {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
    (P : BrTensLabels (⊤ : SubBrTens k) A) : P.IsCarried P (𝟙 A) where
  obj _ := rfl
  one _ := by
    simp only [NatTrans.id_app, homSpaceMapOfEq_id]
    rfl
  two _ := by
    simp only [NatTrans.id_app, homSpaceMapOfEq_id]
    rfl
  three _ := by
    simp only [NatTrans.id_app, homSpaceMapOfEq_id]
    rfl
  four _ := by
    simp only [NatTrans.id_app, homSpaceMapOfEq_id]
    rfl

/-- **The Morita category of algebras with two multiplications in `Pr` is presented as the
4-category `BrTens`.** -/
theorem IsMoritaPr.nonempty_brTensPresentation {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
    (hA : IsMoritaPr k 2 A) : Nonempty (BrTensPresentation (⊤ : SubBrTens k) A) := by
  obtain ⟨kA, B, hB, hAB⟩ := hA
  obtain ⟨A', ⟨P'⟩, hA'B⟩ := exists_brTensLabels_of_isMoritaRows hB
  have h := hAB.trans hA'B.symm
  obtain ⟨P⟩ := BraidedDualizability.Transport.nonempty_brTensLabels_of_isLevelwiseEquivalent h kA
    ⟨P'⟩
  exact ⟨P.presentation (isPartOfBrTens_iff.2 ⟨A', A', P', P', 𝟙 A',
    ⟨fun m K => (P'.complete_values m).2.1 K.unop, B, hB, hA'B⟩, P'.isCarried_id, h⟩)⟩

/-- **The Morita category of algebras with two multiplications in `Pr` exists, presented as the
4-category `BrTens`.** -/
theorem exists_brTensPresentation (k : Type u) [Field k] :
    ∃ A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4,
      Nonempty (BrTensPresentation (⊤ : SubBrTens k) A) := by
  obtain ⟨B, hB⟩ := exists_isMoritaRows k one_le_two
  obtain ⟨A, ⟨P⟩, hAB⟩ := exists_brTensLabels_of_isMoritaRows hB
  exact ⟨A, IsMoritaPr.nonempty_brTensPresentation
    ⟨fun m K => (P.complete_values m).2.1 K.unop, B, hB, hAB⟩⟩

end PrTensor
