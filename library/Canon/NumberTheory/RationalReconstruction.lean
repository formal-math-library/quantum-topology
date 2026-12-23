import Mathlib.Data.Int.ModEq

namespace Int

/-- The pair `(r, t)` *solves the rational reconstruction problem* for `n, b, r*, t*` (here
`rStar`, `tStar`): `r ≡ b t (mod n)`, `|r| ≤ r*` and `0 < |t| ≤ t*`. The denominator `t` may be
negative; `t = 0` is excluded. The source's standing hypotheses `r* ≥ 0`, `t* > 0`,
`n > 2 r* t*` are carried by `Int.RationalReconstructionProblem`, not by this relation.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §4.6, unnumbered
(prose), p. 90.
Catalogue: nt-def-rational-reconstruction. -/
def IsRationalReconstruction (n b rStar tStar r t : ℤ) : Prop :=
  r ≡ b * t [ZMOD n] ∧ |r| ≤ rStar ∧ 0 < |t| ∧ |t| ≤ tStar

/-- An instance of the *rational reconstruction problem*: integers `n, b, r*, t*` (here `rStar`,
`tStar`) with `r* ≥ 0`, `t* > 0` and `n > 2 r* t*`, together with the promise that some pair
`(r, t)` solves it (`Int.IsRationalReconstruction n b r* t* r t`). The problem is to find a
solution; by Theorem 4.8 all solutions have the same ratio `r/t`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §4.6, unnumbered
(prose), p. 90.
Catalogue: nt-def-rational-reconstruction. -/
structure RationalReconstructionProblem where
  /-- The modulus `n`. -/
  n : ℤ
  /-- The residue `b`, known modulo `n`. -/
  b : ℤ
  /-- The bound `r*` on the absolute value of the numerator. -/
  rStar : ℤ
  /-- The bound `t*` on the absolute value of the denominator. -/
  tStar : ℤ
  /-- The numerator bound is non-negative. -/
  rStar_nonneg : 0 ≤ rStar
  /-- The denominator bound is positive. -/
  tStar_pos : 0 < tStar
  /-- The modulus exceeds `2 r* t*`, strictly. -/
  two_mul_mul_lt : 2 * rStar * tStar < n
  /-- The promise: some pair `(r, t)` solves the problem. -/
  exists_solution : ∃ r t : ℤ, IsRationalReconstruction n b rStar tStar r t

end Int
