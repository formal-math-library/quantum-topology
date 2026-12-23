import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.ModularForms.DedekindEta

open Complex
open scoped Real

noncomputable section

local notation "𝓔" => QuadraticAlgebra ℤ (-1) (-1)
local notation "𝓞₇" => QuadraticAlgebra ℤ (-2) 1

namespace ModularForm

/-- The binary theta series `Θ_{[a,b,c]}(z) = Σ_{(m,n) ∈ ℤ²} q^{a m² + b m n + c n²}` of the
binary form `a m² + b m n + c n²`; meaningful for positive definite forms and `Im z > 0` (otherwise
the `tsum` is Mathlib's junk `0`). The source's `Θ` of discriminant `-3` is
`binaryThetaSeries 1 1 1`; that of discriminant `-7` is `binaryThetaSeries 1 1 2`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), p. 98,
prose.
Catalogue: nt-con-binary-theta-series-of-a-quadratic-form. -/
def binaryThetaSeries (a b c : ℤ) (z : ℂ) : ℂ :=
  ∑' v : ℤ × ℤ, cexp (2 * π * I * ((a * v.1 ^ 2 + b * v.1 * v.2 + c * v.2 ^ 2 : ℤ) : ℂ) * z)

/-- The `n`-th `q`-coefficient of the weight-one Eisenstein series `G_{1,χ}`:
`Σ_{d ∣ n} χ(d)` for `n ≥ 1`, and `L(0, χ)/2 = -B_{1,χ}/2 = -(Σ_{0 ≤ a < N} a χ(a))/(2N)` for
`n = 0` (for `χ = (·/7)` this is the source's `1/2`). Meaningful for odd `χ`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), p. 96,
prose.
Catalogue: nt-def-weight-one-eisenstein-series-attached-to-a-dirichlet-charact. -/
def eisensteinSeriesWeightOneCoeff {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) : ℂ :=
  if n = 0 then -(∑ a ∈ Finset.range N, (a : ℂ) * χ a) / (2 * N)
  else ∑ d ∈ n.divisors, χ d

/-- The weight-one Eisenstein series `G_{1,χ}(z) = L(0,χ)/2 + Σ_{n ≥ 1} (Σ_{d ∣ n} χ(d)) q^n`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), p. 96,
prose.
Catalogue: nt-def-weight-one-eisenstein-series-attached-to-a-dirichlet-charact. -/
def eisensteinSeriesWeightOne {N : ℕ} (χ : DirichletCharacter ℂ N) (z : ℂ) : ℂ :=
  ∑' n : ℕ, eisensteinSeriesWeightOneCoeff χ n * cexp (2 * π * I * n * z)

/-- `α_p = (∛p / 54) Θ(p z₀) / Θ(z₀)` with `Θ = Θ_{[1,1,1]}` and `z₀ = 1/2 + i/(6√3)`; the source
takes `p ≡ 1 (mod 9)` prime.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), p. 98,
prose.
Catalogue: nt-con-the-algebraic-numbers-p-and-p. -/
def sumOfTwoCubesAlpha (p : ℕ) : ℂ :=
  let z₀ : ℂ := 1 / 2 + I / (6 * √3)
  ((p : ℝ) ^ (1 / 3 : ℝ) : ℝ) / 54 * binaryThetaSeries 1 1 1 (p * z₀) / binaryThetaSeries 1 1 1 z₀

/-- `β_p = (⁶√p / √±12) η(p z₁) / η(z₁ / p)` with `z₁ = (r + √-3)/2` and `⁶√p > 0`; the source
takes `r² ≡ -3 (mod 4p)`. The source leaves the sign of `12` open. Here it is `-` for
`p ≡ 1 (mod 4)` and `+` for other `p`: with this sign `β_p` lies in the ring class field of
`ℚ(√-3)` of conductor `p`, whose degree over `ℚ` is the source's `6k` for `p = 9k + 1`. The other
sign gives `±i β_p`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), p. 98,
prose.
Catalogue: nt-con-the-algebraic-numbers-p-and-p. -/
def sumOfTwoCubesBeta (p : ℕ) (r : ℤ) : ℂ :=
  let z₁ : ℂ := (r + √3 * I) / 2
  let d : ℂ := if p % 4 = 1 then -12 else 12
  ((p : ℝ) ^ (1 / 6 : ℝ) : ℝ) / d ^ (1 / 2 : ℂ) * eta (p * z₁) / eta (z₁ / p)

/-- The Dirichlet coefficients of `L(ψ_d, s) = Σ_𝔞 ψ_d(𝔞) N(𝔞)^{-s}` for `K = ℚ(√-7)`:
`Σ λ^d` over the generators `λ ∈ 𝒪` of norm `n` prime to `√-7` and congruent to a square mod
`√-7` (one per ideal), with `θ ↦ (1 + i√7)/2`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms),
equation (108).
Catalogue: nt-def-the-normalised-central-value-a-m-for-2m-1-of-q-7. -/
def sqrtNegSevenLCoeff (d n : ℕ) : ℂ :=
  ∑ᶠ (l : 𝓞₇) (_ : QuadraticAlgebra.norm l = n ∧ ¬ (⟨-1, 2⟩ : 𝓞₇) ∣ l ∧
      ∃ s : 𝓞₇, (⟨-1, 2⟩ : 𝓞₇) ∣ l - s ^ 2),
    ((l.re : ℂ) + l.im * ((1 + √7 * I) / 2)) ^ d

end ModularForm

/-- An entire continuation of the Dirichlet series `Σ f(n) n^{-s}` from the half-plane
`Re s > σ`. By the identity theorem it is unique when it exists. The type is non-empty only for
`σ` at or above the abscissa of absolute convergence of `Σ f(n) n^{-s}` (for a non-zero
continuation): Mathlib's `LSeries f s` is `0` off absolute convergence, so below the abscissa the
law forces the continuation to vanish on a strip, hence everywhere. There the type is empty and
any statement over it is vacuous.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), p. 98,
prose.
Catalogue: nt-def-the-normalised-central-value-s-p-for-e-p-p-1-mod-9. -/
structure LSeries.EntireExtension (f : ℕ → ℂ) (σ : ℝ) where
  /-- The continued function. -/
  toFun : ℂ → ℂ
  /-- It is entire. -/
  differentiable : Differentiable ℂ toFun
  /-- It agrees with the Dirichlet series on `Re s > σ`. -/
  eq_LSeries : ∀ s : ℂ, σ < s.re → toFun s = LSeries f s

namespace ModularForm

/-- `A_m`, defined by `L(ψ_{2m-1}, m) = (2 A_m / (m-1)!) (2π/√7)^m Ω_K^{2m-1}` with the
Chowla–Selberg period `Ω_K = Γ(1/7) Γ(2/7) Γ(4/7) / (4π²)` of `ℚ(√-7)`; `m ≥ 1`. So
`A_1 = 1/4`, `A_3 = A_5 = 1`, `A_7 = 9`. The carrier is non-empty only for `σ` at or above
`m + 1/2`, the abscissa of absolute convergence of `L(ψ_{2m-1}, s)`, because Mathlib's `LSeries`
is `0` off absolute convergence; below it the type is empty and any statement over it is vacuous.
Among admissible `σ` the value does not depend on `σ` (an entire continuation is unique).
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms),
equation (108).
Catalogue: nt-def-the-normalised-central-value-a-m-for-2m-1-of-q-7. -/
def sqrtNegSevenCentralValue (m : ℕ) {σ : ℝ}
    (L : LSeries.EntireExtension (sqrtNegSevenLCoeff (2 * m - 1)) σ) : ℂ :=
  L.toFun m * (m - 1).factorial / (2 * (2 * π / √7) ^ m *
    ((Real.Gamma (1 / 7) * Real.Gamma (2 / 7) * Real.Gamma (4 / 7) / (4 * π ^ 2) : ℝ) : ℂ) ^
      (2 * m - 1))

end ModularForm

namespace WeierstrassCurve

/-- Sylvester's curve `E_n : x³ + y³ = n`, in the Weierstrass model `Y² = X³ - 432 n²` (via
`X = 12n/(x+y)`, `Y = 36n(x-y)/(x+y)`); elliptic iff `n ≠ 0`. Its rank `r_n` is
`Module.finrank ℤ (sumOfTwoCubes n).toAffine.Point`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), p. 97,
prose.
Catalogue: nt-def-sylvester-s-sum-of-two-cubes-curve. -/
def sumOfTwoCubes (n : ℚ) : WeierstrassCurve ℚ := ⟨0, 0, 0, 0, -432 * n ^ 2⟩

/-- The point of `E_n(ℚ)` given by an affine point `(x, y)` of `x³ + y³ = n` with `x + y ≠ 0`;
the cubic's point at infinity `[1 : -1 : 0]` goes to `0`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), p. 97,
prose.
Catalogue: nt-def-sylvester-s-sum-of-two-cubes-curve. -/
def sumOfTwoCubesPoint {n : ℚ} (x y : ℚ) (h : x ^ 3 + y ^ 3 = n) (hxy : x + y ≠ 0) :
    (sumOfTwoCubes n).toAffine.Point :=
  .some (12 * n / (x + y)) (36 * n * (x - y) / (x + y)) <| by
    have hn : n ≠ 0 := by
      rintro rfl
      have key : (x + y) * (3 * (x - y) ^ 2 + (x + y) ^ 2) = 0 := by linear_combination 4 * h
      rcases mul_eq_zero.1 key with h1 | h2
      · exact hxy h1
      · exact hxy (pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg (x - y)]))
    rw [Affine.nonsingular_iff, Affine.equation_iff]
    refine ⟨?_, Or.inl ?_⟩
    · simp only [sumOfTwoCubes]
      field_simp
      rw [← h]
      ring
    · simp only [sumOfTwoCubes, zero_mul, mul_zero, add_zero]
      exact (mul_ne_zero three_ne_zero (pow_ne_zero 2
        (div_ne_zero (mul_ne_zero (by norm_num) hn) hxy))).symm

/-- The normalised central value `S_p`, defined by `L(E_p, 1) = (3Ω'/∛p) S_p` with
`Ω' = √3 Γ(1/3)³ / (2π) = 3Ω`, `Ω = Γ(1/3)³ / (2π√3)`; that is, `S_p = ∛p L(E_p, 1) / (9Ω)`.
Here `L(E_p, s)` is the entire continuation `L` of Mathlib's `WeierstrassCurve.LSeries`
(absolutely convergent for `Re s > 3/2`); the source takes `p ≡ 1 (mod 9)` prime. So
`S_73 = 1` and `S_19 = 0`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), p. 98,
prose.
Catalogue: nt-def-the-normalised-central-value-s-p-for-e-p-p-1-mod-9. -/
def sumOfTwoCubesCentralValue (p : ℕ)
    (L : LSeries.EntireExtension (fun n ↦ ((sumOfTwoCubes p).LFunction n : ℂ)) (3 / 2)) : ℂ :=
  ((p : ℝ) ^ (1 / 3 : ℝ) : ℝ) / (9 * (Real.Gamma (1 / 3) ^ 3 / (2 * π * √3) : ℝ)) * L.toFun 1

end WeierstrassCurve

namespace EisensteinInt

open Classical in
/-- The Grössencharacter `ψ₁` of `ℚ(√-3)`: `ψ₁(𝔞) = λ` for the generator `λ ≡ 1 (mod 3)` of `𝔞`,
and `0` when there is none (exactly when `3 ∣ N(𝔞)`, or `𝔞 = 0`).
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), p. 98,
prose.
Catalogue: nt-def-grossencharacter-attached-to-a-cm-elliptic-curve. -/
def grossencharacter (a : Ideal 𝓔) : 𝓔 :=
  if h : ∃ l : 𝓔, a = Ideal.span {l} ∧ (3 : 𝓔) ∣ l - 1 then h.choose else 0

open Classical in
/-- The cubic twist character `χ_p`: for `𝔞 = (λ)` prime to `p`, the cube root of unity `ζ ∈ ℤ[ω]`
with `ζ ≡ (λ̄/λ)^{(p-1)/3} (mod p)`, i.e. `p ∣ λ^{(p-1)/3} ζ - λ̄^{(p-1)/3}`; `0` otherwise. The
source takes `p ≡ 1 (mod 9)` prime.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), p. 98,
prose.
Catalogue: nt-def-grossencharacter-attached-to-a-cm-elliptic-curve. -/
def cubicTwist (p : ℕ) (a : Ideal 𝓔) : 𝓔 :=
  if h : ∃ ζ : 𝓔, ζ ^ 3 = 1 ∧ ∃ l : 𝓔, a = Ideal.span {l} ∧ IsCoprime l (p : 𝓔) ∧
      (p : 𝓔) ∣ l ^ ((p - 1) / 3) * ζ - star l ^ ((p - 1) / 3) then h.choose else 0

end EisensteinInt
