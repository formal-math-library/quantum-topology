import Canon.Lemmas.CategoryTheory.SplitMonoGraded
import Canon.Lemmas.Comodule.GradedEquivalence
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingStack.ForgetAdjoint

/-!
# The weight functors of comodules over a monoid algebra

Taking the vectors of one weight is an exact functor with an exact right adjoint from comodules
over `k[X]` to comodules over `k`, and all weights together give an equivalence with the product.
Monomorphisms of these comodules split.

## Main results

* `Comod.splitMonoCategory_monoidAlgebra`, `Comod.splitMonoCategory_ground`
-/

open CategoryTheory Limits

universe u

noncomputable section

namespace SatakeTheory.RankOne.Comod

open _root_.Comod

variable (k : Type u) [Field k]

variable (X : Type) [AddCommMonoid X]

/-- Monomorphisms of comodules over a monoid algebra split. -/
theorem splitMonoCategory_monoidAlgebra :
    SplitMonoCategory (Comod.{u, u, u} k (AddMonoidAlgebra k X)) :=
  have := ModuleCat.splitMonoCategory.{u, u} k
  have := splitMonoCategory_gradedObject (C := ModuleCat.{u} k) X
  have : (toGraded.{u, 0, u} k X).IsEquivalence := isEquivalence_toGraded.{u, 0, u}
  Functor.splitMonoCategoryImpOfIsEquivalence (toGraded.{u, 0, u} k X).asEquivalence.inverse

end SatakeTheory.RankOne.Comod

end
