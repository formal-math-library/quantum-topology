import Canon.NumberTheory.ModularForms.LevelOne.Basic
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Defs

open UpperHalfPlane
open scoped MatrixGroups ModularForm Manifold

noncomputable section

namespace ModularForm

/-- The weight-`k` slash action of `α ∈ GL(2, ℝ)⁺` on functions on `ℍ`, normalised so that the
centre acts trivially in even weight: `(f |_k α)(z) = (det α)^{k/2} (cz + d)^{-k} f(αz)`, with
`(det α)^{k/2} = (√det α)^k`. Milne's `f |_k α` of weight `2k` is `normalizedSlash (2 * k) α f`.
Mathlib's `f ∣[k] α` uses `(det α)^{k-1}` instead; the two agree for `det α = 1`.
Original citation: Milne, Modular Functions and Modular Forms, p. 75–76.
See more: Sutherland, 18.786 Number Theory II (Spring 2024), Lecture 6, Definition 6.3; Conrey,
Farmer, An extension of Hecke's converse theorem, arXiv:math/9502209, §1; Hanke, Quadratic Forms and
Automorphic Forms, arXiv:1105.5759.
See more: Getz–Hahn, *An Introduction to Automorphic Representations*, §15.3, unnumbered (p. 80).
Catalogue: nt-not-weight-k-slash-operator-2. -/
def normalizedSlash (k : ℤ) (α : GL(2, ℝ)⁺) (f : ℍ → ℂ) : ℍ → ℂ := fun z =>
  ((√((α : GL (Fin 2) ℝ).det : ℝ) : ℝ) : ℂ) ^ k * denom (α : GL (Fin 2) ℝ) z ^ (-k) *
    f ((α : GL (Fin 2) ℝ) • z)

/-- A modular function for `Γ ≤ SL(2, ℤ)`: a meromorphic function `f` on `ℍ` with `f(γz) = f(z)`
for `γ ∈ Γ` which is meromorphic at every cusp `α`: with `σ = cuspMatrix α` (`σ ∞ = α`) and `h`
the width of `α`, `z ↦ f(σz)` is `h`-periodic and `f(σz) = F(e^{2πiz/h})` with `F` meromorphic at
`0`. Equivalently (a theorem) a meromorphic function on `Γ\ℍ*`. Values at poles are junk.
Original citation: Milne, Modular Functions and Modular Forms, p. 48.
See more: Sutherland, 18.786 Number Theory II (Spring 2024), Lecture 6, Definitions 6.4, 6.5 (k = 0);
Sutherland, 18.783 Elliptic Curves (Fall 2023), Lecture 19.
Catalogue: nt-def-modular-function-3. -/
structure IsModularFunction (Γ : Subgroup SL(2, ℤ)) (f : ℍ → ℂ) : Prop where
  /-- `f` is meromorphic on `ℍ`. -/
  meromorphicOn : MeromorphicOn (f ∘ ofComplex) {z : ℂ | 0 < z.im}
  /-- `f` is `Γ`-invariant. -/
  smul_eq : ∀ γ ∈ Γ, ∀ z : ℍ, f (γ • z) = f z
  /-- `f` is meromorphic at every cusp. -/
  isMeromorphicAtImInfty : ∀ α : OnePoint ℚ,
    IsMeromorphicAtImInfty (ModularGroup.cuspWidth Γ α) fun z => f (ModularGroup.cuspMatrix α • z)

/-- A meromorphic modular form of weight `k` for `Γ ≤ SL(2, ℤ)`: Milne's conditions 4.5(a, b, c)
with ⸢holomorphic⸣ replaced by ⸢meromorphic⸣: `f ∣[k] γ = f` for `γ ∈ Γ`, `f` is meromorphic on
`ℍ`, and `f ∣[k] σ` is meromorphic at `∞` for `σ = cuspMatrix α`, at every cusp `α`. Milne's
weight `2k` is `2 * k`. In weight `0` these are the modular functions (a theorem).
Original citation: Milne, Modular Functions and Modular Forms, p. 49.
See more: Sutherland, 18.786 Number Theory II (Spring 2024), Lecture 6, Definitions 6.4, 6.5; Scholl,
Modular forms, Part III lecture notes (2016), §§1–2.
Catalogue: nt-def-meromorphic-modular-form. -/
structure IsMeromorphicModularForm (Γ : Subgroup SL(2, ℤ)) (k : ℤ) (f : ℍ → ℂ) : Prop where
  /-- `f` is meromorphic on `ℍ`. -/
  meromorphicOn : MeromorphicOn (f ∘ ofComplex) {z : ℂ | 0 < z.im}
  /-- `f(γz) = (cz + d)^k f(z)` for `γ ∈ Γ`. -/
  slash_eq : ∀ γ ∈ Γ, f ∣[k] γ = f
  /-- `f` is meromorphic at every cusp. -/
  isMeromorphicAtImInfty : ∀ α : OnePoint ℚ,
    IsMeromorphicAtImInfty (ModularGroup.cuspWidth Γ α) (f ∣[k] ModularGroup.cuspMatrix α)

/-- A modular form of weight `k` for `Γ ≤ SL(2, ℤ)`: (a) `f(γz) = (cz + d)^k f(z)` for `γ ∈ Γ`;
(b) `f` is holomorphic on `ℍ`; (c) `f` is holomorphic at every cusp `α`, i.e. for
`σ = cuspMatrix α` the expansion of `f ∣[k] σ` in `q_h = e^{2πiz/h}` has no negative powers.
Milne's weight `2k` is `2 * k`. For finite-index `Γ` these are the functions underlying Mathlib's
`ModularForm Γ k` (a theorem).
Original citation: Milne, Modular Functions and Modular Forms, Definition 4.5.
See more: Sutherland, 18.786 Number Theory II (Spring 2024), Lecture 6, Definitions 6.4, 6.5;
Sutherland, 18.783 Elliptic Curves (Spring 2021), Lecture 24, Definition 24.5; Scholl, Modular
forms, Part III lecture notes (2016), §§1–2.
Catalogue: nt-def-modular-form-4. -/
structure IsModularForm (Γ : Subgroup SL(2, ℤ)) (k : ℤ) (f : ℍ → ℂ) : Prop where
  /-- `f` is holomorphic on `ℍ`. -/
  mdifferentiable : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f
  /-- `f(γz) = (cz + d)^k f(z)` for `γ ∈ Γ`. -/
  slash_eq : ∀ γ ∈ Γ, f ∣[k] γ = f
  /-- `f` is holomorphic at every cusp. -/
  isHolomorphicAtCusp : ∀ α : OnePoint ℚ, IsHolomorphicAtCusp Γ k f α

end ModularForm

namespace EisensteinSeries

/-- The normalised Eisenstein series of weight `k`: `E_k(z) = G_k(z) / 2ζ(k)`, with
`G_k = Σ'_{(m,n) ≠ 0} (mz + n)^{-k}` (`nonnormalizedG`). Milne's `E_k` (weight `2k`) is
`normalizedE (2 * k)`. For `k = 2`, where the double sum does not converge absolutely, `G_2` is
Mathlib's iterated sum `Σ_m Σ_n (mz + n)^{-2}` (`m` over symmetric intervals), so that
`normalizedE 2 = E2`; this is the summation order of the usual `q`-expansion. For `k = 0` and
odd `k` (outside the usual range) the value is `0` (junk).
See more: Zhang, Analogs of Dirichlet L-functions in chromatic homotopy theory, arXiv:1910.14582;
Cohen, An Introduction to Modular Forms, arXiv:1809.10907, §3.3 (proof of Proposition 3.12), §3.4
after Proposition 3.13; Scholl, Modular forms, Part III lecture notes (2016), §§1–2, Proposition
2.1.
Catalogue: nt-def-normalized-eisenstein-series. -/
def normalizedE (k : ℕ) : ℍ → ℂ :=
  if k = 2 then E2 else fun z => nonnormalizedG k z / (2 * riemannZeta k)

/-- The rational constant `λ` in `E_k = 1 + λ Σ_{n ≥ 1} σ_{k-1}(n) qⁿ`: `λ = -2k / B_k` with
Mathlib's Bernoulli numbers (`B_2 = 1/6`, `B_4 = -1/30`). With Milne's (positive) Bernoulli
numbers `B'_j = |B_{2j}|` and weight `2j` this is his `λ_j = (-1)^j 4j / B'_j`; `λ = -24` in
weight `2` and `240` in weight `4`.
See more: Zhang, Analogs of Dirichlet L-functions in chromatic homotopy theory, arXiv:1910.14582;
Cohen, An Introduction to Modular Forms, arXiv:1809.10907, §3.3 (proof of Proposition 3.12), §3.4
after Proposition 3.13; Scholl, Modular forms, Part III lecture notes (2016), §§1–2, Proposition
2.1.
Catalogue: nt-def-normalized-eisenstein-series. -/
def normalizedECoeff (k : ℕ) : ℚ :=
  -(2 * k) / bernoulli k

/-- The Eisenstein series of weight `k` for `Γ(N)` attached to `a = (c₀, d₀) mod N`:
`G(z; c₀, d₀; N) = Σ (cz + d)^{-k}` over all `(c, d) ≠ (0, 0)` with `(c, d) ≡ (c₀, d₀) mod N`, no
coprimality asked (Mathlib's `eisensteinSeries` is the sum over coprime such pairs). Milne's
weight `2k` is `2 * k`. For `k ≤ 2` the sum does not converge and the value is junk. For `N = 0`
the congruence is equality, and the sum has the single term `(c₀z + d₀)^{-k}`.
Original citation: Milne, Modular Functions and Modular Forms, Definition 4.36(b).
See more: Sahu, A note on the spaces of Eisenstein series on general congruence subgroups,
arXiv:2312.10627, equation (2.3), at s = 0.
Catalogue: nt-def-eisenstein-series-3. -/
def generalEisensteinSeries {N : ℕ} (a : Fin 2 → ZMod N) (k : ℤ) (z : ℍ) : ℂ :=
  ∑' v : {v : Fin 2 → ℤ | v ≠ 0 ∧ (Int.cast ∘ v : Fin 2 → ZMod N) = a}, eisSummand k v z

end EisensteinSeries
