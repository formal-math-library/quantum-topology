import Canon.Other.Proofs.Category.Fusion.Subcategory
import Canon.Other.Proofs.Category.Ribbon

/-!
# The ribbon structure inherited by a tensor subcategory

A tensor subcategory of a ribbon category is a ribbon category: its braiding and twist are those
of the ambient category.
-/

universe v u

namespace Canon

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C]

namespace TensorSubcategory

/-- The ribbon structure that a tensor subcategory of an abelian ribbon category inherits: the
twist of an object is its twist in the ambient category. In a semisimple category these
subcategories are Müger's semisimple tensor subcategories.


-/
instance ribbonCategory (S : TensorSubcategory C) : RibbonCategory S.prop.FullSubcategory where
  twist X := S.prop.isoMk (RibbonCategory.twist X.obj)
  twist_naturality f := S.prop.hom_ext (RibbonCategory.twist_naturality f.hom)
  twist_tensor X Y := S.prop.hom_ext (RibbonCategory.twist_tensor X.obj Y.obj)
  twist_rightDual X := S.prop.hom_ext (RibbonCategory.twist_rightDual X.obj)

end TensorSubcategory

end Canon
