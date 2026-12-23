/-
Circles coloured by all objects of the pointed category of a finite group.
-/
import Canon.Lemmas.RelativeModular.Pointed
import Canon.Published3.TensorCat.OpenHopfLink

/-!
# Circles coloured by all objects of a pointed category

Let `b` be a bicharacter on a finite abelian group `A`.  The objects of its pointed category are the
elements of `A`.

* `Published3.PointedCircles.allObjects b`: the finite set of all objects.
* `Published3.PointedCircles.scalar_sum_openHopfLink`: circles coloured by all objects around an
  object `x` act as the sum of the double braidings of `x` with the elements of `A`.
-/

namespace Published3.PointedCircles

open CategoryTheory MonoidalCategory TensorCat TensorCat.Pointed

variable {A R : Type*} [AddCommGroup A] [Fintype A]

/-- All objects of the pointed category of a bicharacter on a finite group. -/
def allObjects [CommRing R] (b : Bicharacter A R) : Finset (Pointed b) :=
  (Finset.univ : Finset A).map ⟨fun a => ⟨a⟩, fun _ _ h => congrArg Pointed.deg h⟩

/-- Every object is one of all objects. -/
theorem mem_allObjects [CommRing R] {b : Bicharacter A R} (x : Pointed b) : x ∈ allObjects b :=
  Finset.mem_map.2 ⟨x.deg, Finset.mem_univ _, rfl⟩

/-- The circles coloured by all objects around an object `x`, weighted by `c`, act as `c` times the
sum of the double braidings with `x`. -/
theorem scalar_sum_openHopfLink [Field R] (b : Bicharacter A R) (c : R) (x : Pointed b) :
    scalar (∑ W ∈ allObjects b, c • openHopfLink (quadraticTwist b) W x) =
      c * ∑ a : A, (b.toFun x.deg a * b.toFun a x.deg : R) := by
  rw [allObjects, Finset.sum_map, scalar_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [scalar_smul]
  change c * scalar (ModifiedTrace.rightPartialTrace (quadraticTwist b) ⟨a⟩ _) = _
  rw [scalar_rightPartialTrace_quadraticTwist, scalar_comp, scalar_braiding_hom,
    scalar_braiding_hom]
  rfl

end Published3.PointedCircles
