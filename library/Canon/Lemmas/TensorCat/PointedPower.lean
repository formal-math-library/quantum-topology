import Canon.Lemmas.TensorCat.PointedFunctor

/-!
# Bicharacters of the cyclic group of order four with values in the field with five elements

The bicharacter `(x, y) ↦ u ^ (x y)` of a unit `u` of `ZMod 5`. For `u = 2` and `u = 3 = 2⁻¹`
it gives two braidings on the same pointed category, each the reverse of the other, whose
self-braidings take different values: neither is symmetric.
-/

namespace TensorCat

namespace Pointed

/-- Five is prime, so that `ZMod 5` is a field. -/
theorem fact_prime_five : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The bicharacter `(x, y) ↦ u ^ (x y)` on `ZMod 4`, for a unit `u` of `ZMod 5`; the fourth
power of every such unit is `1`. -/
def powerBicharacter (u : (ZMod 5)ˣ) : Bicharacter (ZMod 4) (ZMod 5) where
  toFun x y := u ^ (x * y).val
  map_add_left x y z := by revert u x y z; decide
  map_add_right x y z := by revert u x y z; decide

/-- The unit `2` of `ZMod 5`, with inverse `3`. -/
def unitTwo : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩

end Pointed

end TensorCat
