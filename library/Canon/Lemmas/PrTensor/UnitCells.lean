/-
The unit cells of the Morita theory of braided tensor categories, as predicates on cells.
-/
import Canon.Lemmas.PrTensor.LinearFunctorExamples
import Canon.Lemmas.PrTensor.RegularCentral
import Canon.PrTensor.Centered

/-!
# The unit cells

The unit object of the Morita theory of braided tensor categories is the category of vector
spaces; its identity 1-morphism is its regular central algebra, the identity 2-morphism of
that is its identity centered bimodule category, and the identity 3-morphism of that is its
identity functor. The predicates of this file single out these cells among all central
algebras, centered bimodule categories and centered bimodule functors.

* `PrTensorLemmas.IsUnitOne C`: `C` is the regular central algebra of vector spaces.
* `PrTensorLemmas.IsUnitTwo M`: `M` is its identity centered bimodule category.
* `PrTensorLemmas.IsUnitThree f`: `f` is the identity functor of that.
-/

universe u

namespace PrTensorLemmas

open CategoryTheory MonoidalCategory PrTensor

variable (k : Type u) [Field k]

/-- A central algebra is the regular central algebra of the category of vector spaces. -/
inductive IsUnitOne : ∀ {A B : BrTensCat k}, CentralAlg A B → Prop
  | mk : IsUnitOne (regularCentralAlg (BrTensCat.vect k))

/-- A centered bimodule category is the identity centered bimodule category of the regular
central algebra of the category of vector spaces. -/
inductive IsUnitTwo : ∀ {A B : BrTensCat k} {C D : CentralAlg A B}, CenteredBimod C D → Prop
  | mk : IsUnitTwo (CenteredBimod.regular (regularCentralAlg (BrTensCat.vect k)))

/-- A centered bimodule functor is the identity functor of the identity centered bimodule
category of the regular central algebra of the category of vector spaces. -/
inductive IsUnitThree :
    ∀ {A B : BrTensCat k} {C D : CentralAlg A B} {M N : CenteredBimod C D}, (M ⟶ N) → Prop
  | mk : IsUnitThree (𝟙 (CenteredBimod.regular (regularCentralAlg (BrTensCat.vect k))))

/-- The identity centered bimodule category of the regular central algebra of the category
of vector spaces has an object that is not a zero object: the ground field. -/
theorem id_unit_regular_ne_zero :
    𝟙 (𝟙_ (ModuleCat.{u} k) :
      (CenteredBimod.regular (regularCentralAlg (BrTensCat.vect k))).carrier) ≠ 0 :=
  id_moduleCat_unit_ne_zero k

end PrTensorLemmas
