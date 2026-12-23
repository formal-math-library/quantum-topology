import Canon.Lemmas.JonesDichotomy.FullTwist
import Canon.Published3.Skein.ColourEigenvalues

/-!
# The scalar of a full twist on several strands

`JonesRep.Generic.twistValue A m v` is the scalar by which the full twist on `m` strands acts where
the strands have the colour `v - 1` together.  The official `Skein.twistEigenvalue A n` is the
scalar of a full twist of one strand of the colour `n`, which twists each of the strands in it as
well.

## Main results

* `Published3.Links.FullTwistValue.twistValue_mul_pow`: the first is the second divided by the
  scalars of the curls in the `m` strands.
-/

namespace Published3.Links.FullTwistValue

open Skein

variable {K : Type*} [Field K] {A : K}

/-- **Agreement up to the framing.**  Where `m` strands have the colour `n`, a number of the parity
of `m`, the scalar of their full twist and the `m` scalars of a curl in one strand make up the
official scalar of the colour `n`. -/
theorem twistValue_mul_pow (hA : A ≠ 0) {m n : ℕ} (h : Even (m + n)) :
    JonesRep.Generic.twistValue A m (n + 1) * twistEigenvalue A 1 ^ m = twistEigenvalue A n := by
  rw [JonesRep.Generic.twistValue, twistEigenvalue, twistEigenvalue, mul_pow, pow_one,
    neg_one_pow_congr (Nat.even_add.1 h), mul_left_comm, ← pow_mul, ← zpow_natCast A,
    ← zpow_natCast A, ← zpow_add₀ hA]
  congr 2
  push_cast
  ring

end Published3.Links.FullTwistValue
