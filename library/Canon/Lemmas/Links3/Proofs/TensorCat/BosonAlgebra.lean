import Canon.Other.Proofs.Lemmas.Category.BosonAlgebra
import Canon.Published3.TensorCat.BosonAlgebra

/-!
# The algebra of a boson

The commutative algebra `𝟙 ⊕ z` of a boson `z` in the proofs is the official one.

## Main results

* `Published3.Links.BosonAlgebra.mul_eq`: the multiplication.
* `Published3.Links.BosonAlgebra.algebra_eq`: the commutative algebra.
-/

open CategoryTheory MonoidalCategory Limits

namespace Published3.Links.BosonAlgebra

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C]
  [HasBinaryBiproducts C] (b : Canon.BosonData C)

/-- **The multiplication** on the sum of the unit object and a boson. -/
theorem mul_eq : b.mul = bosonMul b.mulIso := by
  have key {A : Type v} [AddCommGroup A] (w x y z : A) : w + x + (y + z) = w + y + z + x := by abel
  simp only [Canon.BosonData.mul, Preadditive.add_comp, Category.assoc]
  exact key _ _ _ _

/-- **The commutative algebra** of a boson. -/
theorem algebra_eq [MonoidalPreadditive C] :
    ({ X := b.algebra } : CommMon C) = bosonAlgebra b.braiding_self b.mulIso := by
  have key {X : C} (M N : MonObj X) (hM : @IsCommMonObj _ _ _ _ X M)
      (hN : @IsCommMonObj _ _ _ _ X N) (h : M = N) :
      @CommMon.mk _ _ _ _ X M hM = @CommMon.mk _ _ _ _ X N hN := by
    subst h
    rfl
  exact key _ _ _ _ (MonObj.ext _ _ (mul_eq b))

end Published3.Links.BosonAlgebra
