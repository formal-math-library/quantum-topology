import Canon.CGP.Scalars
import Canon.RepresentationTheory.QuantumGroup.AkutsuDeguchiOhtsukiBracket

/-!
# Complex powers of the root of unity `exp(πi/r)`

Costantino, Geer and Patureau-Mirand write `q ^ x` and `{x} = q ^ x - q ^ (-x)`, Akutsu, Deguchi and
Ohtsuki write `s^x` and `[x]`, for the same root of unity. The powers agree, and `[x]` is the
quotient of `{x}` by `{1}`.
-/

namespace SharedLemmasB

/-- The two complex powers of `exp(πi/N)` are the same function. -/
theorem sPow_eq_qPow (N : ℕ) (k : ℂ) : AkutsuDeguchiOhtsuki.sPow N k = CGP.qPow N k :=
  congrArg Complex.exp (by ring)

/-- The number `[k]` is the quotient of `{k}` by `{1}`. -/
theorem qBracket_eq_qBrace_div (N : ℕ) (k : ℂ) :
    AkutsuDeguchiOhtsuki.qBracket N k = CGP.qBrace N k / CGP.qBrace N 1 := by
  simp only [AkutsuDeguchiOhtsuki.qBracket, CGP.qBrace, sPow_eq_qPow]

end SharedLemmasB
