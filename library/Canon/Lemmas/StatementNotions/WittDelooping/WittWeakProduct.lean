import Canon.Lemmas.StatementNotions.Supercohomology.ProductExchange
import Canon.Lemmas.StatementNotions.Supercohomology.ProductPentagon
import Canon.Lemmas.StatementNotions.Supercohomology.ProductTriangle
import Canon.Lemmas.StatementNotions.WittDelooping.PreWitt
import Canon.Lemmas.StatementNotions.WittDelooping.WeakProduct

/-!
# The product in the Witt space before the completion

The product over super vector spaces is associative, unital and commutative up to natural dense
embeddings on the linear Gray categories whose completion belongs to the Witt space.

## Main definitions

* `HigherFusion.PreWittObject.weakProduct`: the product with these natural maps.
-/

open CategoryTheory StatementNotions
open scoped CategoryTheory.Prod
open FurtherProofs.MultifusionClassification

noncomputable section

namespace HigherFusion.PreWittObject

theorem pentagon (W X Y Z : PreWittObject.{0, 0} ℂ) :
    assoc (product.obj (W, X)) Y Z ≫ assoc W X (product.obj (Y, Z)) =
      product.map (assoc W X Y ×ₘ 𝟙 Z) ≫ assoc W (product.obj (X, Y)) Z ≫
        product.map (𝟙 W ×ₘ assoc X Y Z) :=
  Subtype.ext (IndexedCat.assocHom_pentagon W.toIndexed X.toIndexed Y.toIndexed Z.toIndexed)

theorem triangle (X Y : PreWittObject.{0, 0} ℂ) :
    leg.app (product.obj (X, Y)) ≫ assoc X Y (ofWitt.obj superObject) =
      product.map (𝟙 X ×ₘ leg.app Y) :=
  Subtype.ext (IndexedCat.leg_comp_assoc (WittObject.toIndexed.obj superObject) (0 : Fin 1)
    X.toIndexed Y.toIndexed)

/-- The exchange of the factors of a product. -/
def exchange (X Y : PreWittObject.{0, 0} ℂ) : product.obj (X, Y) ⟶ product.obj (Y, X) :=
  ⟨IndexedCat.exchange X.toIndexed Y.toIndexed,
    IndexedCat.isDenseEmbedding_exchange X.toIndexed Y.toIndexed⟩

theorem exchange_naturality {X X' Y Y' : PreWittObject.{0, 0} ℂ} (f : X ⟶ X') (g : Y ⟶ Y') :
    product.map (f ×ₘ g) ≫ exchange X' Y' = exchange X Y ≫ product.map (g ×ₘ f) :=
  Subtype.ext (IndexedCat.exchange_naturality f.1 g.1)

/-- **The product over super vector spaces**, with its natural maps. -/
def weakProduct : WeakProduct (parityAction.{0, 0} (k := ℂ)) where
  product := product
  product_map_app X Y := product_map_parity (X, Y)
  assoc := assoc
  assoc_naturality := assoc_naturality
  pentagon := pentagon
  unit := ofWitt.obj superObject
  unitor X := leg.app X
  unitor_naturality f := leg.naturality f
  triangle := triangle
  exchange := exchange
  exchange_naturality := exchange_naturality
  isWeakEquivalence := isWeakEquivalence_product

end HigherFusion.PreWittObject
