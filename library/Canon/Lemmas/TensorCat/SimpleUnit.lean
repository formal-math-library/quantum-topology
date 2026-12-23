/-
A semisimple object whose endomorphisms are the scalars is simple; the unit object of a
fusion category is simple.
-/
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.Lemmas.TensorCat.SimpleBicone
import Canon.TensorCat.Basic

/-!
# The unit object of a fusion category is simple

* `TensorCat.IsSemisimpleObject.simple_of_bijective`: a semisimple object `X` of a
  `k`-linear category for which `k → End X` is bijective is simple.
* `TensorCat.IsFusion.simple_unit`: the unit object of a fusion category is simple.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- A semisimple object whose endomorphisms are exactly the scalars is simple: among the
finitely many simple summands there is one (else the identity is zero) and only one (else two of
the projections onto summands are non-zero scalars with product zero). -/
theorem IsSemisimpleObject.simple_of_bijective {X : C} (h : IsSemisimpleObject X)
    (hb : Function.Bijective (algebraMap k (End X))) : Simple X :=
  simple_of_exists_bicone_simple_of_bijective k h.exists_bicone hb

/-- The unit object of a fusion category is simple. -/
theorem IsFusion.simple_unit (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [h : IsFusion k C] : Simple (𝟙_ C) :=
  (IsSemisimple.isSemisimpleObject (𝟙_ C)).simple_of_bijective k h.unit_end

end TensorCat
