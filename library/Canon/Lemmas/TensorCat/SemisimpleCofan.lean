/-
Semisimple objects as coproducts of simple objects.
-/
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.Lemmas.TensorCat.SimpleCofanOfBicone

/-!
# Semisimple objects as coproducts of simple objects

* `TensorCat.IsSemisimpleObject.exists_cofan`: a semisimple object is isomorphic to the point of
  a colimit cofan over a family of simple objects indexed by a type of the universe of the
  morphisms, the form in which direct sums that may be infinite are handled.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

universe v u

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- A semisimple object is isomorphic to the point of a colimit cofan over a family of simple
objects indexed by a type of the universe of the morphisms. The converse fails: such a family
may be infinite. -/
theorem IsSemisimpleObject.exists_cofan {X : C} (h : IsSemisimpleObject X) :
    ∃ (ι : Type v) (S : ι → C) (c : Cofan S),
      (∀ i, Simple (S i)) ∧ Nonempty (IsColimit c) ∧ Nonempty (X ≅ c.pt) :=
  exists_cofan_simple_of_exists_bicone h

end TensorCat
