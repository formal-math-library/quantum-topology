/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonBasis
import Canon.Lemmas.Skein.BigonEndWeight

/-!
# The end weights of the single arcs of the bigon

Over a ring with `3 = 0` and for a unit `r` with `r² = -1` the end weights of the strip are
linear forms on the stated skein module of the bigon (`Skein.Bigon.endWeightForm`).  On the
single arc `α_{s t}`, the class of the arc across the bigon with the state `s` on the left edge
and `t` on the right edge, they have the values `r⁻¹ (s - t)`, for equal signs of the two edges,
and `s + t`, for opposite signs.

## Main statements

* `Skein.Bigon.endWeightForm_one_one_arcs`, `Skein.Bigon.endWeightForm_one_neg_one_arcs`: the
  values of the two end weights on the single arcs `α_{s t}`.
-/

open scoped Manifold
open Set

namespace Skein

namespace Bigon

variable {R : Type*} [CommRing R] {r : Rˣ}

/-- The end weight for equal signs of the two edges has the value `r⁻¹ (s - t)` on the single
arc `α_{s t}`. -/
theorem endWeightForm_one_one_arcs (h3 : (3 : R) = 0) (hr : (r : R) ^ 2 = -1) (s t : ℤˣ) :
    endWeightForm orientation 1 1 h3 hr (arcs R r ![s] ![t]) =
      ((r⁻¹ : Rˣ) : R) * ((((s : ℤˣ) : ℤ) : R) - (((t : ℤˣ) : ℤ) : R)) := by
  rw [arcs, arcs_one_eq_levelTangle]
  exact endWeightForm_one_one_mk orientation _ _ _ h3 hr s t

/-- The end weight for opposite signs of the two edges has the value `s + t` on the single arc
`α_{s t}`. -/
theorem endWeightForm_one_neg_one_arcs (h3 : (3 : R) = 0) (hr : (r : R) ^ 2 = -1) (s t : ℤˣ) :
    endWeightForm orientation 1 (-1) h3 hr (arcs R r ![s] ![t]) =
      (((s : ℤˣ) : ℤ) : R) + (((t : ℤˣ) : ℤ) : R) := by
  rw [arcs, arcs_one_eq_levelTangle]
  exact endWeightForm_one_neg_one_mk orientation _ _ _ h3 hr s t

end Bigon

end Skein
