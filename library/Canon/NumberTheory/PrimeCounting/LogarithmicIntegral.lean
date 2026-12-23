import Canon.NumberTheory.PrimeCounting.Elementary
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace Real

/-- The **logarithmic integral** `Li(x) = ∫_2^x dt / log t` (natural logarithm, basepoint `2`),
the comparison function of the prime number theorem: `π(x) ∼ Li(x) ∼ x / log x`. It is Mathlib's
oriented interval integral of `1 / log t` from `2` to `x`; `Li(2) = 0`, `Li` is increasing with
derivative `1 / log x` on `(1, ∞)`, and it is negative on `(1, 2)`. The sources define it for
`x ≥ 2` only; for `x ≤ 1` the integral diverges at `t = 1` and the value is Mathlib's junk `0`.
This is *not* the principal-value `li(x) = PV ∫_0^x dt / log t`, which exceeds it by `li(2)`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §5.5.2, unnumbered
(prose).
See more: Stein, *Elementary Number Theory*, §1.2, p. 18, prose.
Catalogue: nt-def-logarithmic-integral. -/
noncomputable def logIntegral (x : ℝ) : ℝ :=
  ∫ t in (2 : ℝ)..x, 1 / log t

end Real
