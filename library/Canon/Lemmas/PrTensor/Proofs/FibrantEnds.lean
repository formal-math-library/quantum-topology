import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.FibrantEnds.BicategoryCells
import Canon.Lemmas.PrTensor.Proofs.PrOp2.Rows
import Canon.PrTensor.Presentation.MoritaPr

/-!
# The ends of cells of algebras in `Pr`

Source and target of the cells of every dimension in the space of algebras with `n` compatible
multiplications in `Pr` form a Kan fibration.
-/

universe u v

open CategoryTheory HigherCat HigherCat.Bridge
open ComparisonTheorems.TCPresentation (CellLabels Cells hasCellLifts_rows keepsAlgebras)
open HomotopicalAlgebra SSet.modelCategoryQuillen

namespace PrTensor

/-- Source and target of the cells of every dimension in the space of algebras with `n` compatible
multiplications in `Pr` form a Kan fibration. -/
theorem hasFibrantEnds_of_isAlgRows {k : Type u} [Field k] {n : ℕ} (hn : 1 ≤ n)
    {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u + 2} (n + 1 + 1)} (hY : IsAlgRows (prRows k) n Y)
    {I : CellLabels.{v} (n + 1 + 1)} (c : Cells I ((toGammaSpace Y).level 1)) :
    c.HasFibrantEnds := by
  obtain ⟨ι, hι⟩ := hY
  have hπ := PrOp2.isSymmetricMonoidal_rowsProj k
  have h := hasCellLifts_rows (keepsAlgebras hπ
    (fun l => PrOp2.isCoCartesianEdge_rows_map (toZero l).op) hn
    (fun _ _ => PrOp2.hasGoodRelativeTensorProducts k) _) hπ hι
  exact .of_mono (φ := (toGammaSpaceLevel Y 1).hom) (fun _ => inferInstance)
    (fun _ => inferInstance) (h.hasFibrantEnds _)

end PrTensor
