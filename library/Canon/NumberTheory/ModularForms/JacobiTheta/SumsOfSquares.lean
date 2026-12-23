import Canon.NumberTheory.ModularForms.JacobiTheta.ThetaConstants
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.SetTheory.Cardinal.Finite

open Complex
open UpperHalfPlane hiding I
open scoped Real

noncomputable section

namespace Nat

/-- The number `r₂(n) = #{(a, b) ∈ ℤ² : a² + b² = n}` of representations of `n` as a sum of two
squares of integers, ordered pairs and signs counted separately (`r₂(0) = 1`, `r₂(5) = 8`).
The set is finite; `Nat.card` counts it. It is the coefficient of `qⁿ` in `θ(z)²`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), p. 26,
unnumbered (Sums of Two and Four Squares).
Catalogue: nt-def-sum-of-two-squares-representation-function-r2-n. -/
def sumTwoSquaresCount (n : ℕ) : ℕ :=
  Nat.card {p : ℤ × ℤ // p.1 ^ 2 + p.2 ^ 2 = n}

/-- The number `r₄(n) = #{(a, b, c, d) ∈ ℤ⁴ : a² + b² + c² + d² = n}` of representations of `n` as
a sum of four squares, ordered quadruples and signs counted separately (`r₄(0) = 1`,
`r₄(1) = 8`). It is the coefficient of `qⁿ` in the weight-2 form `θ(z)⁴` on `Γ₀(4)`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), p. 27,
unnumbered.
Catalogue: nt-def-sum-of-four-squares-representation-function-r4-n. -/
def sumFourSquaresCount (n : ℕ) : ℕ :=
  Nat.card {p : ℤ × ℤ × ℤ × ℤ // p.1 ^ 2 + p.2.1 ^ 2 + p.2.2.1 ^ 2 + p.2.2.2 ^ 2 = n}

end Nat

namespace ModularForm

/-- The `n`-th `q`-expansion coefficient of the Eisenstein series `G_{k,χ}` of weight `k` and
character `χ` mod `N ≥ 1`: the constant term `c_k(χ) = ½L(1−k, χ)` for `n = 0` (with `L` the
analytically continued Dirichlet `L`-function), and `Σ_{d∣n} χ(d) d^{k−1}` for `n ≥ 1`. The power
`d^{k−1}` is taken in `ℤ`, so the formula is literal also for `k = 0`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), p. 17,
prose (Remark).
Catalogue: nt-def-eisenstein-series-with-nebentypus. -/
def eisensteinNebentypusCoeff {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (k n : ℕ) :
    ℂ :=
  if n = 0 then χ.LFunction (1 - k) / 2
  else ∑ d ∈ n.divisors, χ (d : ZMod N) * (d : ℂ) ^ ((k : ℤ) - 1)

/-- The Eisenstein series of weight `k` and character `χ` mod `N`,
`G_{k,χ}(z) = c_k(χ) + Σ_{n≥1} (Σ_{d∣n} χ(d) d^{k−1}) qⁿ`, `q = e^{2πiz}`, `c_k(χ) = ½L(1−k, χ)`, as
a function on `ℍ`. For `χ` non-trivial and `k ≥ 1` with `χ(−1) = (−1)^k` it is a modular form of
weight `k` and character `χ` on `Γ₀(N)` (a statement). For the trivial character mod `1` it is
Zagier's `G_k = −B_k/2k + Σ σ_{k−1}(n)qⁿ`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), p. 17,
prose (Remark).
Catalogue: nt-def-eisenstein-series-with-nebentypus. -/
def eisensteinNebentypus {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (k : ℕ) (z : ℍ) :
    ℂ :=
  ∑' n : ℕ, eisensteinNebentypusCoeff χ k n * cexp (2 * π * I * n * z)

/-- The `n`-th `q`-expansion coefficient of the Kac–Wakimoto auxiliary series `g_h`:
`Σ a^{2h−1}` over the factorisations `n = r·a` with `r` and `a` both odd, i.e. over the divisors
`a ∣ n` with `a` and `n/a` odd. It vanishes for even `n` and for `n = 0`. The power is taken in
`ℤ`, so the formula is literal also for `h = 0`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), §3.1,
unnumbered (in the proof of eq. 35).
Catalogue: nt-con-auxiliary-eisenstein-series-g-h-z-in-the-kac-wakimoto-proof. -/
def kacWakimotoAuxCoeff (h n : ℕ) : ℂ :=
  ∑ a ∈ n.divisors with Odd a ∧ Odd (n / a), (a : ℂ) ^ (2 * (h : ℤ) - 1)

/-- The auxiliary Eisenstein series `g_h(z) = Σ_{r, a ∈ ℕ odd} a^{2h−1} q^{ra}`, `q = e^{2πiz}`, of
Zagier's proof of the Kac–Wakimoto formula, written through its `q`-expansion
`Σ_n (Σ_{ra = n, r, a odd} a^{2h−1}) qⁿ` (the rearrangement is absolutely convergent on `ℍ`). For
`h ≥ 1` it is a modular form of weight `2h` on `Γ₀(4)` (a statement).
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), §3.1,
unnumbered (in the proof of eq. 35).
Catalogue: nt-con-auxiliary-eisenstein-series-g-h-z-in-the-kac-wakimoto-proof. -/
def kacWakimotoAux (h : ℕ) (z : ℍ) : ℂ :=
  ∑' n : ℕ, kacWakimotoAuxCoeff h n * cexp (2 * π * I * n * z)

end ModularForm
