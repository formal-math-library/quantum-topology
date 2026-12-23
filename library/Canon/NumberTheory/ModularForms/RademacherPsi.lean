/-
Rademacher's function Phi on the modular group and its correction to a class invariant.
-/
import Canon.NumberTheory.ArithmeticFunction.DedekindSum
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Data.Int.Order.Basic

/-!
# The Rademacher functions `Φ` and `Ψ`

Rademacher's `Φ` on `SL(2, ℤ)`, which is `b / d` at `c = 0` and
`(a + d) / c - 12 sgn(c) s(d, |c|)` elsewhere, fails to be a homomorphism by three times a sign.
Less three times the sign of `c (a + d)` it is Rademacher's `Ψ`, an even and odd-under-inversion
function that is constant on the conjugacy classes of `SL(2, ℤ)`.

## Main definitions

* `Matrix.SpecialLinearGroup.rademacherPhi A`: the number `Φ(A)` of `A = (a b; c d)`.
* `Matrix.SpecialLinearGroup.rademacherPsi A`: the number `Φ(A) - 3 sgn(c (a + d))`.
-/

namespace Matrix.SpecialLinearGroup

/-- **Rademacher's function `Φ`** of `A = (a b; c d)` in `SL(2, ℤ)`: `b / d` if `c = 0` and
`(a + d) / c - 12 sgn(c) s(d, |c|)` otherwise, where `s` is the Dedekind sum `dedekindSum`.

See more: funar-torus-bundles-not p.13
Convention: at `c = 0` the printed `β/γ`, with its zero denominator, is read as the meant `β/δ` of Rademacher–Grosswald; the source's `s(a, |c|)` equals `s(d, |c|)` as `a d ≡ 1` modulo `c`. -/
def rademacherPhi (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) : ℚ :=
  if A 1 0 = 0 then (A 0 1 : ℚ) / (A 1 1 : ℚ)
  else ((A 0 0 : ℚ) + A 1 1) / (A 1 0 : ℚ) -
    12 * ((A 1 0).sign : ℚ) * dedekindSum (A 1 1) (A 1 0).natAbs

/-- **Rademacher's function `Ψ`** of `A = (a b; c d)` in `SL(2, ℤ)`: the number
`Φ(A) - 3 sgn(c (a + d))`. It is the class invariant that corrects `Φ`: an integer, unchanged by
`A ↦ -A` and by conjugation, and of opposite sign on `A⁻¹`. When `|a + d| > 2` it is also three
times Meyer's function as modified by Turaev, whose sign is that of `c (a + d - 2)`.

See more: funar-torus-bundles-not p.14
See more: funar-torus-bundles-not p.17
See more: Matsusaka, Shin, Note on an explicit formula of Rademacher symbols for triangle groups,
arXiv:2409.12779, Introduction; Kuno, Meyer functions and the signatures of fibered 4-manifolds,
arXiv:1204.1701
Convention: the number itself is taken, which is `3 φ` of p.14, not a third of it; the sign is Rademacher's, that of `c (a + d)`. It is that of p.14's `c (a + d - 2)` unless the trace is `0`, `1` or `2`, which no hyperbolic matrix has; at trace `2` the printed formula, as we read and formalise it, takes two values on conjugate matrices, so in this reading it is no class function there. -/
def rademacherPsi (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) : ℚ :=
  rademacherPhi A - 3 * ((A 1 0 * (A 0 0 + A 1 1)).sign : ℚ)

end Matrix.SpecialLinearGroup
