import Canon.Bridge.Proofs.CGP.SlicedFunctor
import Canon.Lemmas.TensorCat.FamilyTwist
import Mathlib.CategoryTheory.Monoidal.Rigid.FunctorCategory

/-!
# Families of objects of a ribbon category

Families of objects of a ribbon category are a ribbon category, with the twist formed index by
index.

## Main definitions

* `Lyubashenko.Bichrome.ribbonFamilies`: the ribbon category of families.
-/

open CategoryTheory MonoidalCategory

universe v u v' u'

noncomputable section

namespace Lyubashenko.Bichrome

variable {J : Type u'} [Groupoid.{v'} J] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [BraidedCategory C] [Canon.RibbonCategory C]

/-- Families of objects of a ribbon category form a ribbon category. -/
instance ribbonFamilies : Canon.RibbonCategory (J ⥤ C) where
  twist X := NatIso.ofComponents (fun j => Canon.RibbonCategory.twist (X.obj j))
    fun f => Canon.RibbonCategory.twist_naturality (X.map f)
  twist_naturality f := by
    ext j
    exact Canon.RibbonCategory.twist_naturality (f.app j)
  twist_tensor X Y := by
    ext j
    exact Canon.RibbonCategory.twist_tensor (X.obj j) (Y.obj j)
  twist_rightDual X := by
    ext j
    exact Canon.RibbonCategory.twist_rightDual (X.obj j)

end Lyubashenko.Bichrome

end
