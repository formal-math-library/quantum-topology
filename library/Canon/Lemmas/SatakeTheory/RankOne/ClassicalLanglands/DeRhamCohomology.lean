import Canon.ClassicalLanglands.DModule.Linear
import Canon.Lemmas.ClassicalLanglands.SheafOfModules.GrothendieckAbelian
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# De Rham cohomology of D-modules and cup products

For a smooth scheme `X` over a field `k` of characteristic zero, the de Rham cohomology of a left
`D_X`-module `M` in degree `m` is
`Ext^m(O_X, M)` in the category of sheaves of left `D_X`-modules, and classes of `O_X` act on it
by Yoneda composition, which is the cup product.
-/

universe u

noncomputable section

namespace SatakeTheory.RankOne.ClassicalLanglands

open AlgebraicGeometry CategoryTheory DerivedGeometry CategoryTheory.Abelian

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- Sheaves of `D_X`-modules have small `Ext` groups. -/
theorem hasExt_differentialOperatorSheaf :
    HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
  SheafOfModules.hasExt _

attribute [local instance] hasExt_differentialOperatorSheaf

end SatakeTheory.RankOne.ClassicalLanglands

end
