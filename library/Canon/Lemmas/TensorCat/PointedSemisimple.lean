/-
The pointed category of a bicharacter is semisimple.
-/
import Canon.Lemmas.TensorCat.PointedClasses
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.Lemmas.TensorCat.SimpleBicone
import Canon.TensorCat.Basic

/-!
# The pointed category of a bicharacter is semisimple

Over a field every object of the category `TensorCat.Pointed b` of a bicharacter `b` is
simple, so every object is a direct sum of simple objects, with one summand.

* `TensorCat.Pointed.isSemisimple`: the pointed category is semisimple.
-/

namespace TensorCat

namespace Pointed

open CategoryTheory

universe v u

variable {G : Type u} {k : Type v} [AddCommGroup G] [Field k] {b : Bicharacter G k}

/-- The pointed category of a bicharacter over a field is semisimple: each of its objects is
simple, a direct sum with one summand. -/
instance isSemisimple : IsSemisimple (Pointed b) :=
  ⟨fun x => .of_bicone (exists_bicone_simple_of_simple x)⟩

end Pointed

end TensorCat
