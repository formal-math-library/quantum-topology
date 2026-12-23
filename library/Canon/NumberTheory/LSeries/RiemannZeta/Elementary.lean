import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace Complex

/-- The **critical strip** of the Riemann zeta function: the set of complex numbers `s` with
`0 < Re s < 1`, i.e. the preimage of the open interval `(0, 1)` under the real part. The strip is
open: the lines `Re s = 0` and `Re s = 1` are excluded. It contains every non-trivial zero of
`ζ`, and the Riemann hypothesis says that every zero of `ζ` in it lies on `Re s = 1/2`.
It is the same set as Mathlib's `Complex.HadamardThreeLines.verticalStrip 0 1`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §5.5.2, unnumbered
(prose after Conjecture 5.18), p. 120.
Catalogue: nt-def-critical-strip. -/
def criticalStrip : Set ℂ :=
  re ⁻¹' Set.Ioo 0 1

end Complex
