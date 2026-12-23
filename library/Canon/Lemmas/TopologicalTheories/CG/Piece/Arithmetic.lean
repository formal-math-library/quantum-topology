/-
The residues of the integral group ring of `ℤ/m × ℤ` modulo a prime.
-/
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The group ring of `ℤ/m × ℤ` modulo a prime

The group ring maps to the rational functions over `𝔽_ℓ` by `(x, j) ↦ t ^ j`.

## Main definitions

* `FarTopology.CG.residueHom`: the map to the rational functions.
-/

open Polynomial

noncomputable section

namespace FarTopology.CG

/-- The multiplicative group of the values of the cocycles. -/
abbrev Values (m : ℕ) : Type := Multiplicative (ZMod m × ℤ)

variable (m ℓ : ℕ) [Fact ℓ.Prime]

/-- The powers of the variable of the rational functions over `𝔽_ℓ`. -/
def residueChar : Values m →* RatFunc (ZMod ℓ) where
  toFun g := RatFunc.X ^ (Multiplicative.toAdd g).2
  map_one' := by simp
  map_mul' g h := by rw [toAdd_mul, Prod.snd_add, zpow_add₀ RatFunc.X_ne_zero]

/-- The map of the group ring to the rational functions over `𝔽_ℓ`. -/
def residueHom : MonoidAlgebra ℤ (Values m) →+* RatFunc (ZMod ℓ) :=
  (MonoidAlgebra.lift ℤ (RatFunc (ZMod ℓ)) (Values m) (residueChar m ℓ)).toRingHom

/-- The map on a term. -/
theorem residueHom_single (g : Values m) (n : ℤ) :
    residueHom m ℓ (MonoidAlgebra.single g n) =
      (n : RatFunc (ZMod ℓ)) * RatFunc.X ^ (Multiplicative.toAdd g).2 := by
  show MonoidAlgebra.lift ℤ (RatFunc (ZMod ℓ)) (Values m) (residueChar m ℓ)
    (MonoidAlgebra.single g n) = _
  rw [MonoidAlgebra.lift_single, Algebra.smul_def, eq_intCast]
  rfl

end FarTopology.CG
