import Canon.Lemmas.LanglandsSpectral.LS.Chart.DerivativeSquares
import Canon.Lemmas.LanglandsSpectral.LS.Chart.TensorSplitExtension
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Chart.Proofs.StrictFamily

/-!
# The strict edges of a split extension are the split extensions of the points

For a chart and a split extension `T ⊕ N[j] → (T ⊕ N[j]) ⧸ N` the edges `z ⊗ (T ⊕ N[j]) → z ⊗ T`
map to the split extensions `zT ⊕ zN[j] → zT`, bijectively on homology.

## Main definitions and results

* `LanglandsSpectral.tensorToExtensionEdges`, with
  `LanglandsSpectral.isHomologyBijective_tensorToExtensionEdges`.
-/

universe u

open CategoryTheory DerivedGeometry CommDGAlgCat
open DerivedGeometry.DeRhamLine DerivedGeometry.DeRhamLine.LinePoint
  SatakeTheory.RankOne.DerivedGeometry.DeRhamLine.LinePoint
open LanglandsStatement.FormalLine (SheetsOf sheetAlg sheetAlgHom sheetsIncl)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

open _root_.LanglandsSpectral

variable {k : Type u} [Field k] [Algebra ℚ k] {F : CommAlgCat.{u} k ⥤ Type u}
  {c : ∀ R : CommAlgCat.{u} k, F.obj R → R}
  (hmap : ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S) (p : F.obj R),
    c S (F.map f p) = f.hom (c R p))
  (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N] [Module T N]
  [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N] (j : ℤ)

/-- **The edges of tensor products with a split extension, to the split extensions.** -/
def tensorToExtensionEdges :
    tensorEdges (DGQuotient.commQuotientMap (splitSquareZero k T N j).isDGIdeal_ann) hmap ⟶
      extensionEdges (coordinateSheets hmap) T N j where
  app z := ComposableArrows.homMk₁ (tensorShiftComparison k (sheetAlg z) T N j)
    (tensorQuotientComparison k (sheetAlg z) T N j)
    (by
      show tensorMap (CommDGAlgCat.ofAlgebraMap (sheetAlgHom (𝟙 z)))
          (DGQuotient.commQuotientMap (splitSquareZero k T N j).isDGIdeal_ann) ≫
        tensorQuotientComparison k (sheetAlg z) T N j = tensorShiftComparison k (sheetAlg z) T N j ≫
          splitAugment k (sheetTensor T z) (SheetModule T N z) j
      rw [show CommDGAlgCat.ofAlgebraMap (sheetAlgHom (𝟙 z)) = 𝟙 _ from hom_ext_apply fun a =>
        AlgHom.congr_fun (congrArg LinePoint.Hom.toAlgHom ((sheetsIncl _).map_id z)) a]
      exact tensorMap_quotient_comparison k (sheetAlg z) T N j)
  naturality _ _ f := ComposableArrows.hom_ext₁
    (tensorShiftComparison_natural k T N j (sheetAlgHom f))
    (tensorQuotientComparison_natural k T N j (sheetAlgHom f))

omit [Algebra ℚ k] in
/-- The comparison is bijective on homology at every level. -/
theorem isHomologyBijective_tensorToExtensionEdges (z : SheetsOf (coordinateSheets hmap))
    (l : Fin 2) : IsHomologyBijective (((tensorToExtensionEdges hmap T N j).app z).app l) := by
  match l with
  | 0 =>
    have h := tensorShiftComparison_bijective k (sheetAlg z) T N j
    exact isHomologyBijective_of_surjective _ h.2 fun x hx _ =>
      ⟨0, map_zero _, (map_zero _).trans (h.1 (hx.trans (map_zero _).symm)).symm⟩
  | 1 => exact isHomologyBijective_tensorQuotientComparison k (sheetAlg z) T N j

end SatakeTheory.RankOne.LanglandsSpectral

end
