/-
Small pointed categories for examples of shadow symbols.
-/
import Canon.Lemmas.TensorCat.Pointed
import Mathlib.Tactic.NormNum.Prime

/-!
# Fermions and anyons

The trivial bicharacter on `ℤ/2` with the twist `-1` in degree `1`, whose object of degree `1` has
dimension `-1`, and the objects of the bicharacter `2 ^ (x y)` on `ℤ/3` over `ℤ/7`.

* `TensorCat.Pointed.ShadowModels.fermions`, `TensorCat.Pointed.ShadowModels.anyons`.
-/

namespace TensorCat.Pointed.ShadowModels

instance : Fact (Nat.Prime 7) := fact_prime_seven

/-- The trivial bicharacter on `ℤ/2`. -/
def flat : Bicharacter (ZMod 2) ℚ where
  toFun _ _ := 1
  map_add_left _ _ _ := by simp
  map_add_right _ _ _ := by simp

/-- The twist `-1` on the object of degree `1`. -/
def signTwist (g : ZMod 2) : ℚˣ :=
  if g = 1 then -1 else 1

/-- The objects of the two degrees. -/
def fermions (i : ZMod 2) : Pointed flat :=
  ⟨i⟩

/-- The objects of the three degrees. -/
def anyons (i : ZMod 3) : Pointed bicharThree :=
  ⟨i⟩

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- The trivial bicharacter on `ℤ/2` with values in `ℤ/5`, where `-1` has the square root `2`. -/
def flatFive : Bicharacter (ZMod 2) (ZMod 5) where
  toFun _ _ := 1
  map_add_left _ _ _ := by simp
  map_add_right _ _ _ := by simp

/-- The twist `-1` on the object of degree `1`, over `ℤ/5`. -/
def signTwistFive (g : ZMod 2) : (ZMod 5)ˣ :=
  if g = 1 then -1 else 1

/-- The objects of the two degrees, over `ℤ/5`. -/
def fermionsFive (i : ZMod 2) : Pointed flatFive :=
  ⟨i⟩

end TensorCat.Pointed.ShadowModels
