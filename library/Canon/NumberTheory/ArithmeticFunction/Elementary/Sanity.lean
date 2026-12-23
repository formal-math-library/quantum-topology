import Canon.NumberTheory.ArithmeticFunction.Elementary
import Mathlib.Data.Real.Basic

open ArithmeticFunction
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius

namespace ArithmeticFunctionElementarySanity

/-- Euler's function `φ` as an arithmetic function, `n ↦ Nat.totient n` (value `0` at
`0` by `Nat.totient_zero`).
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §2.9, prose.
Catalogue: nt-def-multiplicative-function. -/
def totientFn : ArithmeticFunction ℕ :=
  ⟨Nat.totient, Nat.totient_zero⟩

/-- For every real arithmetic function `f`
and every `n`, `(1 ⋆ f)(n) = Σ_{d ∣ n} f(d)`, where the source's `1` is `ζ`; and `ζ` is not the
unit `1` of the Dirichlet product (they differ at `2`).
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §2.9, prose.
Catalogue: nt-def-constant-one-arithmetic-function. -/
theorem zeta_mul_apply_eq_sum_divisors :
    (∀ (f : ArithmeticFunction ℝ) (n : ℕ),
        ((ζ : ArithmeticFunction ℝ) * f) n = ∑ d ∈ n.divisors, f d) ∧
      (ζ : ArithmeticFunction ℝ) ≠ 1 := by
  refine ⟨fun f n => coe_zeta_mul_apply, fun h => ?_⟩
  have h2 := congrArg (fun g : ArithmeticFunction ℝ => g 2) h
  simp at h2

/-- `I ⋆ f = f` for every real
arithmetic function `f`, where the source's `I` is Mathlib's `1`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §2.9, prose.
Catalogue: nt-def-dirichlet-convolution-identity-function. -/
theorem one_mul_eq (f : ArithmeticFunction ℝ) : (1 : ArithmeticFunction ℝ) * f = f :=
  one_mul f

/-- For the real-valued Möbius function, `µ(6) = 1` and
`µ(4) = 0`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §2.9, prose.
Catalogue: nt-def-m-bius-function. -/
theorem moebius_six_four :
    (μ : ArithmeticFunction ℝ) 6 = 1 ∧ (μ : ArithmeticFunction ℝ) 4 = 0 := by
  have h6 : μ 6 = 1 := by
    rw [show (6 : ℕ) = 2 * 3 from rfl,
      isMultiplicative_moebius.map_mul_of_coprime
        ((Nat.coprime_primes Nat.prime_two Nat.prime_three).2 (by decide)),
      moebius_apply_prime Nat.prime_two, moebius_apply_prime Nat.prime_three]
    norm_num
  have h4 : μ 4 = 0 := by
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, moebius_apply_prime_pow Nat.prime_two (by decide)]
    norm_num
  simp [h6, h4]

/-- The real-valued arithmetic functions `I`, `1`
(`ζ`), `µ` and Euler's `φ` are multiplicative.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §2.9, prose.
Catalogue: nt-def-multiplicative-function. -/
theorem isMultiplicative_one_zeta_moebius_totient :
    IsMultiplicative (1 : ArithmeticFunction ℝ) ∧ IsMultiplicative (ζ : ArithmeticFunction ℝ) ∧
      IsMultiplicative (μ : ArithmeticFunction ℝ) ∧
        IsMultiplicative (totientFn : ArithmeticFunction ℝ) :=
  ⟨isMultiplicative_one, isMultiplicative_zeta.natCast, isMultiplicative_moebius.intCast,
    IsMultiplicative.natCast ⟨Nat.totient_one, fun h => Nat.totient_mul h⟩⟩

end ArithmeticFunctionElementarySanity
