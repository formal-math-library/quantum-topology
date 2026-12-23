import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Sites.LeftExact

/-!
# Sheaves of modules on essentially small sites

Sheaves of modules on an essentially small site have sheafifications and form a Grothendieck abelian
category, which has enough injectives.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson

variable {C : Type 1} [Category.{0} C] [EssentiallySmall.{0} C] (J : GrothendieckTopology C)
  (R : Type) [Ring R]

instance : HasSheafify J (ModuleCat.{0} R) := hasSheafifyEssentiallySmallSite.{0} J _

instance : IsGrothendieckAbelian.{0} (Sheaf J (ModuleCat.{0} R)) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall J _

end WebsterWilliamson
