import Canon.TensorCat.QuotientPivotal

/-!
# The pivotal structure of the quotient by a tensor ideal

* `CategoryTheory.TensorIdeal.Quotient.eq_pivotalCategory_iff`: it is the only one for which the
  quotient functor is pivotal.
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace CategoryTheory.TensorIdeal.Quotient

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] (I : TensorIdeal k C)
  [RightRigidCategory C] [PivotalCategoryB C]

/-- **The pivotal structure** (`CategoryTheory.TensorIdeal.Quotient.pivotalCategory`) of the
quotient by a tensor ideal is the only one for which the quotient functor carries the pivotal
isomorphisms to pivotal isomorphisms. -/
theorem eq_pivotalCategory_iff {P : PivotalCategoryB I.Quotient} :
    P = pivotalCategory I ↔ ∀ X : C, P.pivotalIso (I.quotientFunctor.obj X) =
      I.quotientFunctor.mapIso (PivotalCategoryB.pivotalIso X) := by
  refine ⟨fun h X => h ▸ rfl, fun h => ?_⟩
  obtain ⟨p, _, _⟩ := P
  obtain rfl : p = fun X : I.Quotient =>
      I.quotientFunctor.mapIso (PivotalCategoryB.pivotalIso X.as) := funext fun X => h X.as
  rfl

end CategoryTheory.TensorIdeal.Quotient
