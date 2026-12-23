import Canon.Lemmas.PointedMorita.AlignedFamily
import Canon.Lemmas.PointedMorita.BasicFamily
import Canon.Lemmas.PointedMorita.BasicTuples
import Canon.Lemmas.PointedMorita.BoxOpens

/-!
# The cells of aligned families of open boxes

Aligned families of boxes form a full subcategory of the category of families of open subsets of
`ℝⁿ`.  Hyperplanes give its objects families of cells.

## Main definitions

* `FactorizationHomology.cellsOfOpens`: the functor to families of cells.
* `FactorizationHomology.basicCellsOfOpens`: the same for basic boxes, with basic cells.
-/

universe u

open CategoryTheory

noncomputable section

namespace FactorizationHomology

variable {n : ℕ} {K : Fin n → SimplexCategory}

/-- The functor that sends an aligned family of open boxes to its family of cells. -/
def cellsOfOpens (s : ∀ d, Fin (K d).len → ℝ) :
    (BoxTuple.opensWith.{u} (BoxTuple.IsAligned (n := n))).FullSubcategory ⥤ CellFamily.{u} K :=
  BoxTuple.boxesOf BoxTuple.IsAligned ⋙ BoxTuple.toCellFamily s

/-- The functor that sends an aligned family of basic open boxes to its family of basic cells. -/
def basicCellsOfOpens (s : ∀ d, Fin (K d).len → ℝ) :
    (BoxTuple.opensWith.{u} (BoxTuple.IsAligned ⊓ BoxTuple.IsBasic s)).FullSubcategory ⥤
      (CellFamily.IsBasic.{u} (K := K)).FullSubcategory :=
  ObjectProperty.lift _
    (ObjectProperty.ιOfLE (BoxTuple.opensWith_mono inf_le_left) ⋙ cellsOfOpens s) fun U =>
      BoxTuple.isBasic_toCellFamily (BoxTuple.of_choose _
        (BoxTuple.opensWith_mono inf_le_right _ U.property))

end FactorizationHomology
