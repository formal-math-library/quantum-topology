import Canon.Lemmas.PrTensor.Proofs.MoritaPr.BrTens
import Canon.Lemmas.PrTensor.Proofs.MoritaPr.Unique
import Canon.Lemmas.PrTensor.Proofs.StrictModel.CompletionComparison
import Canon.Lemmas.PrTensor.Proofs.StrictModel.GridExtension
import Canon.PrTensor.Presentation.Proofs.Model4.Conjugate.BoundaryLifts
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.SegalGrid

/-!
# The completed Morita grids are the Morita category of `Pr`

The strings of Morita grids give a diagram of uple Segal spaces, whose completion has the cells of
braided tensor categories.  So do the algebras with two compatible multiplications in the 2-category
`Pr` of locally presentable linear categories, and the map from the grids to them takes cells to
cells.  Hence the completion is the Morita category of these algebras.

## Main results

* `PrTensor.isLevelwiseEquivalent_of_replacedCells`: completions of diagrams exhausted by the same
  cells.
* `BraidedDualizability.BrTensModel.isMoritaPr_of_isCompletion`: the completed Morita grids.
-/

universe u v w

noncomputable section

open CategoryTheory Simplicial Opposite Canon Canon.MultiSimplicialSpace Canon.GammaSpace
open HigherCat (NUpleSimplicialSpace underlyingSegal IsSymmetricMonoidalComplete)
open HigherCat.Bridge
open PrTensor PrTensor.Labelling
open ComparisonTheorems.TCPresentation
open BraidedDualizability.BrTensModel (globularGamma)
open BraidedDualizability.BrTensModel.Small (UTrans)

/-- Families of maps from discrete simplicial sets are equal when their values at vertices are. -/
theorem BraidedDualizability.BrTensModel.Small.UTrans.ext_vertices {J : Type} [SmallCategory J]
    {V : J ⥤ Type w} {Z : J ⥤ SSet.{v}} {S T : UTrans (V ⋙ Functor.const SimplexCategoryᵒᵖ) Z}
    (h : ∀ j x, (S.app j).app (op ⦋0⦌) x = (T.app j).app (op ⦋0⦌) x) : S = T :=
  uTrans_ext fun j d x ↦
    ((S.app j).naturality (SimplexCategory.const d.unop ⦋0⦌ 0).op x).trans
      ((congrArg _ (h j x)).trans
        ((T.app j).naturality (SimplexCategory.const d.unop ⦋0⦌ 0).op x).symm)

namespace PrTensor

variable {n : ℕ} {I : CellLabels.{u} n} {X : GammaSpace.{w} n}

/-- The images of labelled cells along a map of diagrams followed by a family of maps. -/
theorem Labelling.map_ofHom_compTrans {Y : GammaSpace.{w} n} {Z : GammaSpace.{v} n}
    (c : Cells I (X.level 1)) (φ : X ⟶ Y) (U : UTrans Y Z) :
    c.map (levelTrans (compTrans (ofHom φ) U) 1) =
      (c.map (ofHom ((Functor.curry.map φ).app (SegalGamma.mk 1)))).map (levelTrans U 1) :=
  Cells.map_comp (ofHom ((Functor.curry.map φ).app (SegalGamma.mk 1))) (levelTrans U 1) c

/-- Let labelled cells exhaust an injectively fibrant diagram of uple Segal spaces and their images
a fibrant replacement of another one.  Then the completions of the fold Segal spaces underlying the
two diagrams are levelwise equivalent. -/
theorem isLevelwiseEquivalent_of_replacedCells [NeZero n] {Y : GammaSpace.{max w v} n}
    {U : UTrans X Y} (hX : IsInjectivelyFibrant X)
    (sX : ∀ m, HigherCat.IsNUpleSegal ((ofGammaSpace X).obj m)) (hY : IsInjectivelyFibrant Y)
    {c : Cells I ((globularGamma X).level 1)} (hc : (c.map (ofHom ((Functor.curry.map
      (globularInclusion X)).app (SegalGamma.mk 1)))).IsExhaustive)
    (hU : (c.map (levelTrans (compTrans (ofHom (globularInclusion X)) U) 1)).IsExhaustive)
    {A : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{w} n}
    (i : ofGammaSpace X ⋙ underlyingSegal n ⟶ A) (hi : ∀ m, HigherCat.IsCompletion (i.app m))
    (hA : IsSymmetricMonoidalComplete A)
    {T B : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{max w v} n} {η : toGammaSpace T ⟶ Y}
    (hη : IsLevelwiseWeakEquivalence η) (kT : ∀ m K, SSet.KanComplex ((T.obj m).obj K))
    (sT : ∀ m, HigherCat.IsNUpleSegal (T.obj m)) (j : T ⋙ underlyingSegal n ⟶ B)
    (hj : ∀ m, HigherCat.IsCompletion (j.app m)) (hB : IsSymmetricMonoidalComplete B) :
    IsLevelwiseEquivalent A B := by
  obtain ⟨Z, i', hi', hZ, sZ, hBZ⟩ := exists_fibrantCompletion sT j hj hB
    (CobordismLurie.Completion.toDiagramAndBack T ≫
      Functor.whiskerLeft toCanonGamma (Functor.curry.map η)) kT (fun m K ↦ hY.kanComplex_obj _)
    fun m K ↦ (HigherCat.isWeakEquivalence_of_isIso ((toGammaSpaceLevel T m).inv.app K)).comp
      ((isWeakEquivalence_iff _).1 (hη (SegalGamma.mk m, K)))
  exact (isLevelwiseEquivalent_of_cells hX sX hY hc hU i hi hA hZ sZ i' hi').trans
    (isLevelwiseEquivalent_of_eqvGen hBZ).symm

end PrTensor

namespace BraidedDualizability.BrTensModel

open GridDiagram

variable {k : Type u} [Field k]

section Cells

variable {S : SubBrTens k} {G : GridDiagram.{u + 1}} {d : CellData4 S G} {N : GridPointClass G}

/-- The inclusion of the strings between the points of a class takes cells to cells. -/
theorem GridPointClass.map_cells_labels (h : N.HasCells d) :
    (GridPointClass.labels h).cells.map (constantPointsMap N.inclusion) = d.labels.cells :=
  StrictCells4.ext_vertices (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) fun η ↦
    (StrictCells4.map_four_val _ _ η).trans (Subtype.ext (coreNerve_map_arrowChain _ _ rfl _))

variable {A : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {Y B : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{u + 2} 4}
  {U : UTrans N.diagram.constantPoints (toGammaSpace Y)} {X : Canon.GammaSpace.{u + 2} 4}
  {η : toGammaSpace Y ⟶ X} {U' : UTrans G.replacedGrids X}

/-- Let the cells of a sub-4-category of `BrTens` in a diagram of strings of grids label a diagram
of uple Segal spaces, and let the labelling extend to the replaced grids.  Then the completions of
the two are levelwise equivalent. -/
theorem isLevelwiseEquivalent_of_labelsGrids {h : N.HasCells d}
    (hU : LabelsGrids (GridPointClass.labels h) U) (hG : G.IsSegalGrid) (hB : G.HasBoundaryLifts)
    (hX : IsInjectivelyFibrant X) (hη : IsLevelwiseWeakEquivalence η)
    (hU' : ∀ p (x : (N.diagram.constantPoints.obj p) _⦋0⦌),
      (U'.app p).app (op ⦋0⦌) (((replacedGridsMap N.inclusion).app p).app (op ⦋0⦌)
        ((N.diagram.constantPointMap.app p).app (op ⦋0⦌) x)) =
          (η.app p).app (op ⦋0⦌) ((U.app p).app (op ⦋0⦌) x))
    (i : ofGammaSpace G.replacedGrids ⋙ underlyingSegal 4 ⟶ A)
    (hi : ∀ m, HigherCat.IsCompletion (i.app m)) (hA : IsSymmetricMonoidalComplete A)
    (kY : ∀ m K, SSet.KanComplex ((Y.obj m).obj K)) (sY : ∀ m, HigherCat.IsNUpleSegal (Y.obj m))
    (j : Y ⋙ underlyingSegal 4 ⟶ B) (hj : ∀ m, HigherCat.IsCompletion (j.app m))
    (hB' : IsSymmetricMonoidalComplete B) : IsLevelwiseEquivalent A B := by
  let K := d.labels.cells.map G.constantPointMap
  refine isLevelwiseEquivalent_of_replacedCells.{u + 2, u + 2, u + 1} (c := ofStrict K.globular)
    (U := U') hG.isSegalClassified.isInjectivelyFibrant_replacedGrids
    hG.isSegalClassified.isNUpleSegal_upleSpace hX ?_ ?_ i hi hA hη kY sY j hj hB'
  · rw [map_ofStrict_globular]
    exact isExhaustive_ofStrict (CellLabels4.isExhaustive_map_constantPointMap hG hB d.exhaustive)
  · have e : compTrans (ofHom (constantPointsMap N.inclusion ≫ G.constantPointMap)) U' =
        compTrans U (ofHom η) :=
      Small.UTrans.ext_vertices fun p x ↦ (congrArg ((U'.app p).app (op ⦋0⦌))
        (app_app_eq_of_comp_eq (constantPointMap_replacedGridsMap N.inclusion) p _ x).symm).trans
          (hU' p x)
    have hL : IsLabelling (ofStrict (GridPointClass.labels h).cells) ∅ U :=
      ⟨hU.hasFibrantEnds, hU.isExhaustive, fun _ h ↦ h.elim⟩
    have hE := (hL.comp_ofHom (fun _ ↦ kY _ _) hX hη).isExhaustive
    have hK := ofStrict_map_map (GridPointClass.labels h).cells (constantPointsMap N.inclusion)
      G.constantPointMap
    rw [GridPointClass.map_cells_labels] at hK
    rw [← e, map_ofHom_compTrans, ← hK] at hE
    rw [map_ofHom_compTrans, map_ofStrict_globular]
    exact hE

end Cells

/-- **The completed Morita grids are the Morita category of algebras with two multiplications in**
`Pr`. -/
theorem isMoritaPr_of_isCompletion {A : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
    (i : ofGammaSpace (moritaGridCondition k).stringDiagram.replacedGrids ⋙ underlyingSegal 4 ⟶ A)
    (hi : ∀ m, HigherCat.IsCompletion (i.app m)) (hA : IsSymmetricMonoidalComplete A) :
    IsMoritaPr k 2 A := by
  obtain ⟨B, hB⟩ := exists_isMoritaRows k one_le_two
  obtain ⟨hB', Y, j, hY, kY, sY, hj⟩ := exists_isAlgRows_of_eq (N := 4) one_le_two rfl hB
  obtain ⟨U, hU⟩ := exists_labelsGrids (Y := Y) hY
  obtain ⟨X, η, U', hX, hη, hU'⟩ := exists_replacedGrids_trans (Y := Y) hY U
  have hU : LabelsGrids (GridPointClass.labels (hasCells_constGrids k)) U := hU
  have h := isLevelwiseEquivalent_of_labelsGrids (A := A) (B := B) (η := η) (U' := U') hU
    moritaGridCondition.isSegalGrid (moritaGridCondition.hasBoundaryLifts k) hX hη hU'
  exact ⟨fun m K ↦ (hA.2 m).2.1 K.unop, B, hB, h i hi hA kY sY j hj hB'⟩

end BraidedDualizability.BrTensModel
