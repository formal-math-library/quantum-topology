import Canon.HigherCat.WeakEquivalence
import Canon.HigherFusion.FusionTwo.Classification.BZTwo

/-!
# Products that are associative and commutative up to natural maps

## Main definitions

* `StatementNotions.WeakProduct`: a product on a category with maps `(X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z)`,
  `X ⟶ X ⊗ U` and `X ⊗ Y ⟶ Y ⊗ X`.
-/

universe u

open CategoryTheory HigherCat HigherFusion

open scoped CategoryTheory.Prod

namespace StatementNotions

/-- A product on a category `C` with an involution `θ` of the identity functor.  It is associative,
unital and commutative up to natural maps, which need not be invertible, and the products with an
object are weak equivalences of the classifying space. -/
structure WeakProduct {C : Type u} [SmallCategory C] (θ : IdInvolution C) where
  /-- The product. -/
  product : C × C ⥤ C
  /-- The involution of a product is the product of the involutions. -/
  product_map_app (X Y : C) : product.map (θ.app X ×ₘ θ.app Y) = θ.app (product.obj (X, Y))
  /-- The associator. -/
  assoc (X Y Z : C) : product.obj (product.obj (X, Y), Z) ⟶ product.obj (X, product.obj (Y, Z))
  /-- The associator is natural. -/
  assoc_naturality {X X' Y Y' Z Z' : C} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    product.map (product.map (f ×ₘ g) ×ₘ h) ≫ assoc X' Y' Z' =
      assoc X Y Z ≫ product.map (f ×ₘ product.map (g ×ₘ h))
  /-- The pentagon. -/
  pentagon (W X Y Z : C) :
    assoc (product.obj (W, X)) Y Z ≫ assoc W X (product.obj (Y, Z)) =
      product.map (assoc W X Y ×ₘ 𝟙 Z) ≫ assoc W (product.obj (X, Y)) Z ≫
        product.map (𝟙 W ×ₘ assoc X Y Z)
  /-- The unit. -/
  unit : C
  /-- The map to the product with the unit. -/
  unitor (X : C) : X ⟶ product.obj (X, unit)
  /-- The map to the product with the unit is natural. -/
  unitor_naturality {X Y : C} (f : X ⟶ Y) : f ≫ unitor Y = unitor X ≫ product.map (f ×ₘ 𝟙 unit)
  /-- The triangle. -/
  triangle (X Y : C) :
    unitor (product.obj (X, Y)) ≫ assoc X Y unit = product.map (𝟙 X ×ₘ unitor Y)
  /-- The exchange of the factors. -/
  exchange (X Y : C) : product.obj (X, Y) ⟶ product.obj (Y, X)
  /-- The exchange is natural. -/
  exchange_naturality {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    product.map (f ×ₘ g) ≫ exchange X' Y' = exchange X Y ≫ product.map (g ×ₘ f)
  /-- The products with an object are weak equivalences. -/
  isWeakEquivalence (Y : C) :
    IsWeakEquivalence (nerveMap (CategoryTheory.Prod.sectL C Y ⋙ product))

end StatementNotions
