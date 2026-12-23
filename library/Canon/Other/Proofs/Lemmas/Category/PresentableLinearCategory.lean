import Canon.Other.Proofs.Category.PresentableLinearCategory
import Canon.Other.Proofs.Lemmas.Category.PresentableLinearCategory.Module
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Modules as a presentable linear category

The category of modules over a commutative ring as an object of the 2-category of presentable
linear categories.
-/

universe u

namespace Canon.PresentableLinearCategory

open CategoryTheory Limits

variable (k : Type u) [CommRing k]

/-- The category of `k`-modules as a presentable `k`-linear category. -/
abbrev module : PresentableLinearCategory.{u, u, u + 1} k where
  carrier := ModuleCat.{u} k
  isLocallyPresentable := isLocallyPresentable_moduleCat k

end Canon.PresentableLinearCategory
