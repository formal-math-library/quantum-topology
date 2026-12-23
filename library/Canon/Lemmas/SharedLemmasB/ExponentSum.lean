import Canon.Braid.ExponentSum
import Canon.Lemmas.Braid.Dehornoy.Uncountable

/-!
# The exponent sum of a braid on three strands

The braid group on three strands acts on a plane by affine maps whose linear parts are the powers
of a rotation. The power at a braid (`Braid.BraidGroup.toAffineRight`) is its exponent sum.
-/

namespace SharedLemmasB

open Braid Braid.BraidGroup

/-- The rotational part of the affine action of a braid on three strands is its exponent sum. -/
theorem toAffineRight_eq_exponentSum : toAffineRight = exponentSum 3 := by
  refine hom_ext fun i => ?_
  rw [toAffineRight, MonoidHom.comp_apply, toAffine_σ, exponentSum, lift_σ]
  rfl

end SharedLemmasB
