import Canon.NumberTheory.ModularForms.LevelOne.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.NumberTheory.ModularForms.Discriminant

open scoped Real MatrixGroups UpperHalfPlane

noncomputable section

namespace ModularForm

open EisensteinSeries
open UpperHalfPlane (qExpansion)

/-- Stein's unnormalised discriminant function
`D(z) = (60 G₄(z))³ - 27 (140 G₆(z))² = g₂(z)³ - 27 g₃(z)²`, where
`G_k(z) = Σ'_{(m, n) ≠ (0, 0)} (mz + n)^{-k}` is the nonnormalised Eisenstein series
`EisensteinSeries.nonnormalizedG`. For the lattice `Λ = ℤω₁ + ℤω₂` with `z = ω₁/ω₂`, `16 D(z)`
is the discriminant of the cubic `4x³ - 60 G₄(z) x - 140 G₆(z)` of the Weierstrass equation. It
is a function on `ℍ`; that it is a weight-12 cusp form for `SL(2, ℤ)` is a theorem.
See more: Stein, *Modular Forms: A Computational Approach*, p. 14, unnumbered, continuing to p. 15.
Catalogue: nt-def-modular-discriminant-unnormalized. -/
def unnormalizedDiscriminant (z : ℍ) : ℂ :=
  (60 * nonnormalizedG 4 z) ^ 3 - 27 * (140 * nonnormalizedG 6 z) ^ 2

/-- The extended Miller basis `f₀, f₁, …, f_d` of `M_k = ModularForm 𝒮ℒ k`, `d = dim S_k`
(`S_k = CuspForm 𝒮ℒ k`): `millerBasis k i` is the modular form `f` with
`a_j(f) = δ_{ij}` for `0 ≤ j ≤ d`, i.e. the basis of `M_k` dual to the coefficient functionals
`a₀, …, a_d`. For `i = 0` this is Stein's `f₀`: the multiple of `G_k` with constant term `1`
minus the combination of the Miller basis `f₁, …, f_d` of `S_k` killing `a₁, …, a_d`. For
`1 ≤ i ≤ d` it is the Miller basis element `f_i` of Lemma 2.20 (which has `a₀(f_i) = 0`).
It is chosen by `Function.invFun` of `f ↦ (a₀(f), …, a_d(f))`; this map is bijective for even
`k ≥ 0`, `k ≠ 2`, so `f` is unique there (a theorem). For `k = 2`, `k` odd or `k < 0` the space
`M_k` is zero and `millerBasis k i = 0`; for `i > d` the value is junk (the zero form where the
map is injective).
See more: Stein, *Modular Forms: A Computational Approach*, §2.3, p. 21, unnumbered (introducing
`f₀`).
Catalogue: nt-con-miller-basis-extended-to-m-k. -/
def millerBasis (k : ℤ) (i : ℕ) : ModularForm 𝒮ℒ k :=
  Function.invFun
    (fun f : ModularForm 𝒮ℒ k ↦ fun j : Fin (Module.finrank ℂ (CuspForm 𝒮ℒ k) + 1) ↦
      (qExpansion 1 f).coeff (j : ℕ))
    (fun j ↦ if (j : ℕ) = i then 1 else 0)

end ModularForm

/-- The output of the Kellner–Cohen–Belabas algorithm for the Bernoulli number `Bₙ`
(convention `B₁ = -1/2`, Mathlib's `bernoulli`), with exact real arithmetic in place of the
source's finite-precision step (2):
(1) `B₀ = 1`, `B₁ = -1/2`, `Bₙ = 0` for odd `n ≥ 3`; otherwise, for even `n ≥ 2`,
(2) `K = 2 n! / (2π)ⁿ`; (3) `d = ∏_{p prime, (p - 1) ∣ n} p` (von Staudt–Clausen; such `p` are
`≤ n + 1`); (4) `M = ⌈(K d)^{1/(n-1)}⌉`; (5) `z = ∏_{p ≤ M prime} (1 - p⁻ⁿ)⁻¹` (the source finds
these `p` with a sieve); (6) `a = (-1)^{n/2+1} ⌈d K z⌉`; (7) return `a / d`.
That the output is `bernoulli n` is the algorithm's correctness theorem.
See more: Stein, *Modular Forms: A Computational Approach*, Algorithm 2.45.
Catalogue: nt-con-algorithm-to-compute-the-bernoulli-number-bn-exactly. -/
def bernoulliByZetaApprox (n : ℕ) : ℚ :=
  if n = 0 then 1 else if n = 1 then -1 / 2 else if Odd n then 0 else
    let K : ℝ := 2 * n.factorial / (2 * π) ^ n
    let d : ℕ := ∏ p ∈ (Finset.range (n + 2)).filter (fun p ↦ p.Prime ∧ (p - 1) ∣ n), p
    let M : ℕ := ⌈(K * d) ^ ((1 : ℝ) / ((n : ℝ) - 1))⌉₊
    let z : ℝ := ∏ p ∈ (Finset.range (M + 1)).filter Nat.Prime, (1 - ((p : ℝ) ^ n)⁻¹)⁻¹
    let a : ℤ := (-1) ^ (n / 2 + 1) * ⌈(d : ℝ) * K * z⌉
    (a : ℚ) / d
