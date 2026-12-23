import Mathlib.Data.Int.Interval
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Topology.Algebra.Polynomial

open Polynomial

noncomputable section

namespace Int

variable {M : Type*} [AddCommMonoid M]

/-- The sum `Σ*_{a ≤ i < b} f(i) = Σ_{a ≤ i < b, p ∤ i} f(i)` of `f` over the integers of the
half-open range `[a, b)` not divisible by `p`. It is `0` when `b ≤ a`. The source fixes a prime
`p`; the notation is defined for every natural number `p` (for `p = 1` it is the empty sum).
See more: Ando–Hopkins–Rezk, Multiplicative orientations of KO-theory and of tmf, §10.2,
unnumbered.
Catalogue: ht-not-sum-over-integers-prime-to-p. -/
def sumIcoPrimeTo (p : ℕ) (a b : ℤ) (f : ℤ → M) : M :=
  ∑ i ∈ Finset.Ico a b with ¬ (p : ℤ) ∣ i, f i

end Int

namespace Padic

/-- The index `N(r) = (p - 1)pʳ`, for `r ≥ 0`, at which limits of `p`-adic Eisenstein series
and Bernoulli quotients are taken. For `p` prime it is `φ(p^{r+1})`, the order of
`(ℤ/p^{r+1})ˣ`, so `cᴺ⁽ʳ⁾ ≡ 1 mod p^{r+1}` for every `p`-adic unit `c`. Defined for every
natural number `p` (the source's `p` is prime).
See more: Ando–Hopkins–Rezk, Multiplicative orientations of KO-theory and of tmf, §14,
unnumbered (before Proposition 14.6).
Catalogue: ht-not-the-quantity-n-r-p-1-p-r. -/
def kummerIndex (p r : ℕ) : ℕ :=
  (p - 1) * p ^ r

variable (p : ℕ) [Fact p.Prime]

/-- The set `Aₙ` of polynomials `h(x) = Σ_{k ≥ n} aₖ xᵏ ∈ ℚ_p[x]` (all coefficients below degree
`n` vanish) such that `h(c) ∈ ℤ_p` for every unit `c ∈ ℤ_p^×`. The values of `h` at non-units
are unconstrained: `(x^{p-1} - 1)/p ∈ A₀` although it is `-1/p` at `0`. For `n = 0` there is no
vanishing condition.
See more: Ando–Hopkins–Rezk, Multiplicative orientations of KO-theory and of tmf, §9,
unnumbered (before Definition 9.6).
Catalogue: ht-def-the-set-an-of-p-adically-integral-polynomials-with-leading-d. -/
def unitIntegralPolynomials (n : ℕ) : Set ℚ_[p][X] :=
  {h | (∀ k < n, h.coeff k = 0) ∧ ∀ c : ℤ_[p]ˣ, h.eval ((c : ℤ_[p]) : ℚ_[p]) ∈ PadicInt.subring p}

/-- The set `A` of polynomials `h(x) ∈ ℚ_p[x]` with `h(0) = 0` and `h(a) ∈ ℤ_p` whenever
`a ∈ ℤ_p^×`; it is the set `A₁` of `Padic.unitIntegralPolynomials`. The source asserts that `A`
is dense in the space `map(ℤ_p^×, ℤ_p)` of continuous functions, through
`Padic.mazurPolynomials.toContinuousMap`.
See more: Ando–Hopkins–Rezk, Multiplicative orientations of KO-theory and of tmf, §10.2,
unnumbered (before Theorem 10.3).
Catalogue: ht-def-the-set-a-of-polynomials-vanishing-at-0-and-integral-on-unit. -/
def mazurPolynomials : Set ℚ_[p][X] :=
  {h | h.eval 0 = 0 ∧ ∀ a : ℤ_[p]ˣ, h.eval ((a : ℤ_[p]) : ℚ_[p]) ∈ PadicInt.subring p}

variable {p}

/-- A polynomial `h ∈ A` as the continuous function `ℤ_p^× → ℤ_p`, `a ↦ h(a)`: the map
`A → map(ℤ_p^×, ℤ_p)` in which the source's density statement takes place (`ℤ_p^×` carries the
topology of `ℤ_[p]ˣ`, the subspace topology of `ℤ_p`).
See more: Ando–Hopkins–Rezk, Multiplicative orientations of KO-theory and of tmf, §10.2,
unnumbered (before Theorem 10.3).
Catalogue: ht-def-the-set-a-of-polynomials-vanishing-at-0-and-integral-on-unit. -/
def mazurPolynomials.toContinuousMap (h : mazurPolynomials p) : C(ℤ_[p]ˣ, ℤ_[p]) where
  toFun a := ⟨h.1.eval ((a : ℤ_[p]) : ℚ_[p]), h.2.2 a⟩
  continuous_toFun := by
    have hv : Continuous fun a : ℤ_[p]ˣ => ((a : ℤ_[p]) : ℚ_[p]) :=
      PadicInt.isOpenEmbedding_coe.continuous.comp (Units.continuous_val (M := ℤ_[p]))
    exact PadicInt.isOpenEmbedding_coe.isInducing.continuous_iff.2 (h.1.continuous.comp hv)

variable (p)

/-- A sequence `(zₖ)_{k ≥ n}` of `p`-adic numbers satisfies the generalized Kummer congruences
if `Σ aₖ zₖ ∈ ℤ_p` for every polynomial `h(x) = Σ aₖ xᵏ ∈ Aₙ`
(`Padic.unitIntegralPolynomials p n`). The sequence is a function `z : ℕ → ℚ_[p]`; its values
at `k < n` are multiplied by `aₖ = 0` and so do not matter. Equivalently `h ↦ Σ aₖ zₖ` is a
`ℚ_p`-linear functional carrying `Aₙ` into `ℤ_p`; for `zₖ = ∫ xᵏ dμ` it is `h ↦ ∫ h dμ`.
See more: Ando–Hopkins–Rezk, Multiplicative orientations of KO-theory and of tmf, Definition 9.6.
Catalogue: ht-def-generalized-kummer-congruences. -/
def GeneralizedKummerCongruences (n : ℕ) (z : ℕ → ℚ_[p]) : Prop :=
  ∀ h ∈ unitIntegralPolynomials p n, (h.sum fun k a => a * z k) ∈ PadicInt.subring p

end Padic
