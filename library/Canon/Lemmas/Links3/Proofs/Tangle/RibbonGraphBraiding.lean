/-
The braiding of the category of sliced diagrams of the proofs is the official one.
-/
import Canon.Lemmas.Links3.Proofs.Tangle.BundleCrossing
import Canon.Lemmas.Links3.Proofs.Tangle.RibbonGraphCat
import Canon.Other.Proofs.Knot.Tangle.DiagramRibbon
import Canon.Published3.Tangle.RibbonGraphBraiding

/-!
# The braiding of the category of coloured ribbon graphs

The proofs braid the category of sliced diagrams by carrying one bundle of strands over another
one.  The comparison with the official category of coloured ribbon graphs takes this braiding to
the official braiding.

## Main results

* `Published3.Links.RibbonGraphCat.mapIso_braiding`: the braidings correspond.
* `Published3.Links.RibbonGraphCat.comparisonBraided`: the comparison is a braided functor.
-/

open CategoryTheory

universe u v

namespace Published3.Links.RibbonGraphCat

open Canon.SlicedTangle (DiagramCategory)

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- **The braiding of two rows** of the proofs is the official one. -/
theorem mapIso_braiding (X Y : DiagramCategory κ Coupon) :
    comparison.mapIso (DiagramCategory.braiding X Y) =
      Published3.RibbonGraphCat.braiding (comparison.obj X) (comparison.obj Y) :=
  Iso.ext (RibbonGraphCat.homMk_eq_of_word (map_simpleEquiv_braidWord true X.ends Y.ends))

/-- The comparison respects the braidings. -/
instance comparisonBraided : (comparison (κ := κ) (Coupon := Coupon)).Braided where
  braided X Y :=
    (congrArg Iso.hom (mapIso_braiding X Y)).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm

end Published3.Links.RibbonGraphCat
