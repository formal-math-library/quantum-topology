/-
Roots of unity and the complex 3-cocycles inflated from a cyclic quotient.
-/
import Canon.Lemmas.TensorCat.MignardSchauenburg.InflatedCenter
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Complex three-cocycles inflated from a cyclic quotient

For a homomorphism `π` of a group `G` to the cyclic group of order `p` and a natural number `u`,
`TensorCat.MignardSchauenburg.inflCocycle π u` is the inflation along `π` of the `u`-th power of
the standard generator of the third cohomology of the cyclic group: the cocycle
`TensorCat.VecG.inflatedCocycle` of the root of unity `exp (2πi u / p ^ 2)`.

* `rootChar N`: the character `x ↦ exp (2πi x / N)` of `ZMod N`, with values in the units of `ℂ`.
* `inflRoot p u`: the root of unity `exp (2πi u / p ^ 2)`.
-/

noncomputable section

namespace TensorCat

namespace MignardSchauenburg

open groupCohomology

/-- The character `x ↦ exp (2πi x / N)` of `ZMod N`, with values in the units of `ℂ`. -/
def rootChar (N : ℕ) [NeZero N] : AddChar (ZMod N) ℂˣ :=
  Circle.toUnits.compAddChar ZMod.toCircle

/-- The value of `rootChar` as a complex number is that of the standard character. -/
theorem val_rootChar {N : ℕ} [NeZero N] (x : ZMod N) :
    (rootChar N x : ℂ) = ZMod.stdAddChar x := rfl

/-- The character `rootChar` is injective. -/
theorem rootChar_injective {N : ℕ} [NeZero N] : Function.Injective (rootChar N) :=
  fun _ _ h => ZMod.injective_stdAddChar (congrArg Units.val h)

variable {p : ℕ} [NeZero p]

/-- The root of unity with exponent `p x` of order dividing `p ^ 2` is the one with exponent
`x` of order dividing `p`. -/
theorem rootChar_sq_mul (x : ℕ) :
    rootChar (p ^ 2) ((p * x : ℕ) : ZMod (p ^ 2)) = rootChar p (x : ZMod p) := by
  refine Units.ext ?_
  rw [val_rootChar, val_rootChar, ZMod.stdAddChar_apply, ZMod.stdAddChar_apply,
    ZMod.toCircle_natCast, ZMod.toCircle_natCast]
  congr 1
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
  push_cast
  field_simp

variable (p) in
/-- The root of unity `exp (2πi u / p ^ 2)`. -/
def inflRoot (u : ℕ) : ℂˣ :=
  rootChar (p ^ 2) (u : ZMod (p ^ 2))

/-- The powers of `inflRoot`. -/
theorem inflRoot_pow (u m : ℕ) :
    inflRoot p u ^ m = rootChar (p ^ 2) ((u * m : ℕ) : ZMod (p ^ 2)) := by
  rw [inflRoot, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, Nat.cast_mul, mul_comm]

variable (p) in
/-- The root of unity `inflRoot` has order dividing `p ^ 2`. -/
theorem inflRoot_pow_sq (u : ℕ) : inflRoot p u ^ (p * p) = 1 := by
  rw [inflRoot_pow, Nat.cast_mul, ← sq, ZMod.natCast_self, mul_zero, AddChar.map_zero_eq_one]

variable {G : Type*} [Group G] (π : G →* Multiplicative (ZMod p))

/-- The inflation along `π` of the `u`-th power of the standard 3-cocycle of the cyclic group of
order `p`. -/
def inflCocycle (u : ℕ) : mulCocycles₃ G ℂˣ :=
  VecG.inflatedCocycle π (inflRoot p u) (inflRoot_pow_sq p u)

/-- The scalar of the half-braiding in the sector of `d` at `g` is the root of unity with
exponent `u [π d] [π g]`. -/
theorem inflatedScalar_inflRoot (u : ℕ) (d g : G) :
    VecG.inflatedScalar π (inflRoot p u) d g =
      rootChar (p ^ 2) ((u * ((π d).toAdd.val * (π g).toAdd.val) : ℕ) : ZMod (p ^ 2)) :=
  inflRoot_pow u _

end MignardSchauenburg

end TensorCat
