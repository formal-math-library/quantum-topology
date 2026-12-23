import Canon.NumberTheory.BinaryQuadraticForm.Basic
import Canon.NumberTheory.ModularForms.CM.Basic
import Canon.NumberTheory.ModularForms.JacobiTheta.SumsOfSquares
import Canon.NumberTheory.ModularForms.ThetaSeries.QuadraticForm

open Complex
open UpperHalfPlane hiding I
open scoped Real

noncomputable section

namespace BinaryQuadraticForm

/-- The genus character `ε = ε_{D₁,D₂}` attached to coprime fundamental discriminants `D₁`, `D₂`:
the completely multiplicative function with `ε(p) = χ_{D₁}(p)` if `p ∤ D₁` and
`ε(p) = χ_{D₂}(p)` if `p ∣ D₁`, `χ_D(p)` the Kronecker symbol `(D/p)`. The source defines `ε` on
the divisors of `n = (D₁D₂ − x²)/4`, where both prescriptions agree whenever both apply; here it
is defined on every `m` by preferring `χ_{D₁}` (values off such divisors are a convention), and
`ε(0) = 1`. For coprime fundamental `D₁`, `D₂` its values at `m ≥ 1` are `±1`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), §6.2,
pp. 78–79, prose.
Catalogue: nt-def-genus-character. -/
def genusCharacter (D₁ D₂ : ℤ) (m : ℕ) : ℤ :=
  (m.primeFactorsList.map fun p : ℕ =>
    let D := if (p : ℤ) ∣ D₁ then D₂ else D₁
    if p = 2 then ZMod.χ₈ (D : ZMod 8) else jacobiSym D p).prod

/-- The function `F(n) = ∏_{d ∣ n} d^{ε(n/d)}` (a rational number; `ε = ε_{D₁,D₂}` the genus
character), for `n = (D₁D₂ − x²)/4` with `D₁`, `D₂` coprime fundamental negative discriminants; it
is always an integral power of a single prime. Defined for every `n` (`F(0) = 1`, the empty
product).
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), §6.2,
p. 79, unnumbered formula.
Catalogue: nt-def-the-arithmetic-function-f-n. -/
def grossZagierF (D₁ D₂ : ℤ) (n : ℕ) : ℚ :=
  ∏ d ∈ n.divisors, (d : ℚ) ^ genusCharacter D₁ D₂ (n / d)

end BinaryQuadraticForm

namespace Nat

/-- The number `Δ_m(n)` of ways of writing `n` as an ordered sum of `m` triangular numbers
`a(a − 1)/2`. Every triangular number is `k(k + 1)/2` for exactly one `k ∈ ℕ` (`k = a − 1`,
`a ≥ 1`), so `Δ_m(n)` counts the `k ∈ ℕᵐ` with `Σ kᵢ(kᵢ + 1)/2 = n`; equivalently
(`8·k(k+1)/2 + 1 = (2k+1)²`) the number `r_m^odd(8n + m)` of representations of `8n + m` by `m`
odd squares of `ℕ_odd`.
`Δ_0(n)` is `1` for `n = 0` and `0` otherwise.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), §3.1,
unnumbered (before eq. 35).
Catalogue: nt-def-number-of-representations-as-a-sum-of-m-triangular-numbers. -/
def sumTriangularCount (m n : ℕ) : ℕ :=
  Nat.card {k : Fin m → ℕ // ∑ i, k i * (k i + 1) / 2 = n}

end Nat

namespace ModularForm

/-- The Kac–Wakimoto polynomial
`P_s(a₁, …, aₛ) = a₁ ⋯ aₛ ∏_{i<j} (aᵢ² − aⱼ²)² / (4^{s(s−1)} s! ∏_{j=1}^{2s−1} j!)`,
a homogeneous polynomial (of degree `s + 2s(s − 1)`) in `ℚ[a₁, …, aₛ]`. `P_1 = a₁`; `P_0 = 1`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), §3.1,
unnumbered (in eq. 35).
Catalogue: nt-def-kac-wakimoto-polynomial-p-s. -/
def kacWakimotoPoly (s : ℕ) : MvPolynomial (Fin s) ℚ :=
  MvPolynomial.C
      (((4 ^ (s * (s - 1)) * s.factorial * ∏ j ∈ Finset.Icc 1 (2 * s - 1), j.factorial : ℕ) :
        ℚ)⁻¹) *
    (∏ i, MvPolynomial.X i) *
    ∏ i, ∏ j with i < j, (MvPolynomial.X i ^ 2 - MvPolynomial.X j ^ 2) ^ 2

/-- The Laurent `q`-series `Σ_{m ∈ ℤ} a(m) qᵐ`, `q = e^{2πiz}`, of a coefficient function
`a : ℤ → ℂ`, as a function on `ℍ` (`tsum`: `0` where it does not converge).
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), §6.2,
p. 83, prose ('The Borcherds Product Formula').
Catalogue: nt-con-the-weight-1-2-form-f-d-and-its-coefficients-a-d-n. -/
def laurentQSeries (a : ℤ → ℂ) (z : ℍ) : ℂ :=
  ∑' m : ℤ, a m * cexp (2 * π * I * m * z)

/-- `a` is the coefficient sequence of `f_D`: `f = Σ a(m) qᵐ` converges on `ℍ` and is
`q^D + O(q)` (`a(D) = 1`, `a(m) = 0` for the other `m ≤ 0`), lies in Kohnen's plus space
(`a(m) ≠ 0` only for `m ≡ 0, 1 (mod 4)`), has weight `1/2` on `Γ₀(4)` with the multiplier of `θ`
(`f(γz) θ(z) = θ(γz) f(z)`), and is meromorphic at the cusps
(`|f(z)| ≤ C e^{c (Im z + 1/Im z)}`): `f` is a weakly holomorphic form.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), §6.2,
p. 83, prose ('The Borcherds Product Formula').
Catalogue: nt-con-the-weight-1-2-form-f-d-and-its-coefficients-a-d-n. -/
def IsZagierFormCoeffs (D : ℤ) (a : ℤ → ℂ) : Prop :=
  a D = 1 ∧ (∀ m ≤ 0, m ≠ D → a m = 0) ∧ (∀ m, a m ≠ 0 → m % 4 = 0 ∨ m % 4 = 1) ∧
    (∀ z : ℍ, Summable fun m : ℤ => a m * cexp (2 * π * I * m * z)) ∧
    (∀ γ ∈ CongruenceSubgroup.Gamma0 4, ∀ z : ℍ,
      laurentQSeries a (γ • z) * theta z = theta (γ • z) * laurentQSeries a z) ∧
    ∃ C c : ℝ, ∀ z : ℍ, ‖laurentQSeries a z‖ ≤ C * Real.exp (c * (z.im + z.im⁻¹))

open Classical in
/-- The Fourier coefficients `A_D(m)` of the weight-`1/2` form `f_D = q^D + Σ_{m ≥ 1} A_D(m) qᵐ`
(`A_D(D) = 1`): the coefficient sequence satisfying `IsZagierFormCoeffs D` when one exists
(unique for discriminants `D ≤ 0`, a statement), and `0` otherwise (e.g. `D ≡ 2, 3 (mod 4)`).
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), §6.2,
p. 83, prose ('The Borcherds Product Formula').
Catalogue: nt-con-the-weight-1-2-form-f-d-and-its-coefficients-a-d-n. -/
def zagierFormCoeff (D : ℤ) : ℤ → ℂ :=
  if h : ∃ a, IsZagierFormCoeffs D a then h.choose else 0

/-- The weakly holomorphic modular form `f_D(z) = q^D + O(q)` of weight `1/2` in Kohnen's plus
space on `Γ₀(4)`, `q = e^{2πiz}`, for a discriminant `D`: the `q`-series of `A_D`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), §6.2,
p. 83, prose ('The Borcherds Product Formula').
Catalogue: nt-con-the-weight-1-2-form-f-d-and-its-coefficients-a-d-n. -/
def zagierForm (D : ℤ) (z : ℍ) : ℂ :=
  laurentQSeries (zagierFormCoeff D) z

end ModularForm
