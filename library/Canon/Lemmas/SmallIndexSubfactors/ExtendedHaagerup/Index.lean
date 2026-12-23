import Canon.Lemmas.SmallIndexSubfactors.IndexValues

/-!
# The index of the extended Haagerup connection

The cells of the connection lie in `ℤ[l][s]` with `l³ - 8 l² + 17 l - 5 = 0` and `s² = 2 - l`. Here
`l` is fixed as the extended Haagerup index, with rational bounds fine enough to decide signs in
`ℤ[l]`, and `s` as the square root of `2 - l` with positive imaginary part.

## Main definitions

* `SmallIndexSubfactors.ExtendedHaagerup.indexValue`, `imagUnit`: the numbers `l` and `s`.
-/

namespace SmallIndexSubfactors

namespace ExtendedHaagerup

/-- The extended Haagerup index. -/
noncomputable def indexValue : ℝ :=
  8 / 3 + 2 / 3 * (((13 / 2 : ℂ) * (-5 - 3 * Complex.I * (√3 : ℝ))) ^ (1 / 3 : ℂ)).re

/-- The index is a root of `X³ - 8 X² + 17 X - 5`. -/
theorem indexValue_root : indexValue ^ 3 - 8 * indexValue ^ 2 + 17 * indexValue - 5 = 0 :=
  extendedHaagerup_index_root

/-- The index is greater than `431 / 100`. -/
theorem lt_indexValue : 431 / 100 < indexValue :=
  extendedHaagerup_index_bounds.1

/-- Above `431 / 100` the cubic has the sign of the distance to the index. -/
theorem lt_indexValue_iff {x : ℝ} (hx : 431 / 100 ≤ x) :
    x < indexValue ↔ x ^ 3 - 8 * x ^ 2 + 17 * x - 5 < 0 := by
  have h := indexValue_root
  have hl := lt_indexValue
  constructor
  · intro hlt
    nlinarith [mul_pos (sub_pos.2 hlt) (show 0 < x ^ 2 + x * indexValue + indexValue ^ 2 -
      8 * (x + indexValue) + 17 by nlinarith)]
  · intro hneg
    by_contra hn
    rw [not_lt] at hn
    nlinarith [mul_nonneg (sub_nonneg.2 hn) (show 0 ≤ x ^ 2 + x * indexValue + indexValue ^ 2 -
      8 * (x + indexValue) + 17 by nlinarith)]

/-- The square root of `2 - l` with positive imaginary part. -/
noncomputable def imagUnit : ℂ :=
  (Real.sqrt (indexValue - 2) : ℝ) * Complex.I

/-- The square of `imagUnit` is `2 - l`. -/
theorem imagUnit_mul_self : imagUnit * imagUnit = ((2 - indexValue : ℝ) : ℂ) := by
  have h := Real.mul_self_sqrt (show 0 ≤ indexValue - 2 by linarith [lt_indexValue])
  have h' : (Real.sqrt (indexValue - 2) : ℂ) * Real.sqrt (indexValue - 2) =
      ((indexValue - 2 : ℝ) : ℂ) := by rw [← Complex.ofReal_mul, h]
  rw [imagUnit]
  push_cast at h' ⊢
  linear_combination ((Real.sqrt (indexValue - 2) : ℂ) * Real.sqrt (indexValue - 2)) *
    Complex.I_mul_I - h'

end ExtendedHaagerup

end SmallIndexSubfactors
