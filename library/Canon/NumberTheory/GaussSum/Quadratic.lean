import Canon.NumberTheory.LegendreSymbol.Elementary
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Complex

namespace Complex

/-- The standard primitive `n`-th root of unity `ζ_n = cos(2π/n) + i sin(2π/n) = e^{2πi/n}`,
the first `n`-th root of unity after `1` going counterclockwise (`ζ_4 = i`). For `n ≥ 1` it is a
primitive `n`-th root of unity (`Complex.isPrimitiveRoot_exp`); at `n = 0`, outside the source,
it is `e^0 = 1`.
See more: Stein, *Elementary Number Theory*, §4.4, unnumbered (prose).
Catalogue: nt-con-standard-primitive-nth-root-of-unity. -/
noncomputable def stdRootOfUnity (n : ℕ) : ℂ :=
  exp (2 * Real.pi * I / n)

end Complex

/-- The quadratic Gauss sum `g_a = Σ_{n=1}^{p-1} (n/p) ζ^{an}` attached to an integer `a` and a
prime `p`, where `(n/p)` is the Legendre symbol and `ζ = ζ_p = e^{2πi/p}` is the standard
primitive `p`-th root of unity; the exponent `a n` is an integer power, so negative `a` is
allowed. The source fixes an odd prime `p`; at `p = 2` the value is `(−1)^a`, outside the source.
See more: Stein, *Elementary Number Theory*, Definition 4.4.3.
Catalogue: nt-def-gauss-sum-3. -/
noncomputable def quadraticGaussSum (p : ℕ) [Fact p.Prime] (a : ℤ) : ℂ :=
  ∑ n ∈ Finset.Ico 1 p, (legendreSym p n : ℂ) * stdRootOfUnity p ^ (a * n)
