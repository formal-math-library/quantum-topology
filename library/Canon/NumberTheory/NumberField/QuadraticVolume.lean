import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

open ZMod

namespace NumberField

/-- The discriminant of the quadratic field `ℚ(√d)`, for `d` a square-free integer: `d` if
`d ≡ 1 (mod 4)`, and `4d` otherwise. It is negative exactly for imaginary quadratic fields (the sign
convention of Mathlib's `NumberField.discr`). For
non-square-free `d` that is not a perfect square the value is the standard formula for the
discriminant of the order `ℤ[(1 + √d)/2]` or `ℤ[√d]`; at a perfect square other than `0` and `1`
it is the formula only; at `d = 1` it is `1`, the discriminant of `ℚ`.
See more: Thurston, The geometry and topology of three-manifolds (notes), p. 168, unnumbered
(definition of the discriminant of `ℚ(√−d)`).
Catalogue: qt-def-discriminant-of-a-quadratic-field. -/
def quadraticFieldDiscr (d : ℤ) : ℤ :=
  if d % 4 = 1 then d else 4 * d

/-- The positive discriminant `D` of the imaginary quadratic field `K = ℚ(√−d)`, `d ≥ 1`
square-free, in the source's sign convention: `D = d` if `d ≡ 3 (mod 4)` and `D = 4d` otherwise.
It is the absolute value of the field discriminant `quadraticFieldDiscr (-d)`; the source's
Kronecker symbol `(−D/n)` is taken at `-D = quadraticFieldDiscr (-d)`.
See more: Thurston, The geometry and topology of three-manifolds (notes), p. 168, unnumbered
(definition of the discriminant of `ℚ(√−d)`).
Catalogue: qt-def-discriminant-of-a-quadratic-field. -/
def imagQuadraticFieldDiscr (d : ℕ) : ℤ :=
  -quadraticFieldDiscr (-(d : ℤ))

end NumberField

/-- The Kronecker symbol `(a/n)` for an integer `a` and a natural number `n`: for `n ≥ 1` with
prime factorisation `n = p₁ ⋯ pₜ` (with multiplicity) it is the product of the local factors
`(a/pᵢ)` (so `(a/1) = 1`): at `p = 2` the factor is `ZMod.χ₈ a` (`0` for `a` even, `1` for
`a ≡ ±1 (mod 8)`, `-1` for `a ≡ ±3 (mod 8)`), at an odd prime it is the Legendre symbol
`legendreSym p a` (`0` if `p ∣ a`, `1` if `a` is a nonzero square mod `p`, `-1` otherwise).
For `n = 0` it is `1` if `a = ±1` and `0` otherwise.
For a discriminant `D` of an imaginary quadratic field, the source's symbol `(−D/n)` is
`kroneckerSym (-D) n`.
See more: Thurston, The geometry and topology of three-manifolds (notes), pp. 168–169, unnumbered
(definition of the generalised quadratic symbol `(−D/n)`, items (i)–(iv)).
Catalogue: qt-def-kronecker-symbol. -/
def kroneckerSym (a : ℤ) (n : ℕ) : ℤ :=
  if n = 0 then (if a.natAbs = 1 then 1 else 0) else
    (n.primeFactorsList.pmap (fun p hp => if p = 2 then χ₈ a else @legendreSym p ⟨hp⟩ a)
      fun _ hp => Nat.prime_of_mem_primeFactorsList hp).prod
