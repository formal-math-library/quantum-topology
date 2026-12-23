import Canon.Algebra.ContinuedFractions.Elementary
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.NumberTheory.Pell
import Mathlib.Topology.Instances.AddCircle.Defs

namespace Pell

/-- `(x, y)` is a solution of the Pell equation `x² = d y² + 1` in positive integers. For `d < 0`
or `d` a nonzero square there is none; for `d = 0` every `(1, y)` with `y > 0` is one, which is
why the source requires `d ≠ 0`. The solutions in all integers form Mathlib's `Pell.Solution₁ d`.
See more: Lenstra, *Solving the Pell equation*, MSRI Publ. 44, §1, unnumbered.
Catalogue: nt-def-pell-s-equation-2. -/
def IsPosSolution (d x y : ℤ) : Prop :=
  0 < x ∧ 0 < y ∧ x ^ 2 = d * y ^ 2 + 1

open Classical in
/-- The fundamental solution `x₁ + y₁√d` of Pell's equation: the solution with `x > 1`, `y > 0`
and `x` least (Mathlib's `Pell.IsFundamental`), which for `d > 0` is the least positive solution.
It exists, and is unique, exactly when `d > 0` is not a square; otherwise the value is the
trivial solution `1 = (1, 0)` (junk).
See more: Lenstra, *Solving the Pell equation*, MSRI Publ. 44, §1, unnumbered.
Catalogue: nt-def-fundamental-solution-of-pell-s-equation. -/
noncomputable def fundamentalSolution (d : ℤ) : Solution₁ d :=
  if h : ∃ a : Solution₁ d, IsFundamental a then h.choose else 1

/-- The regulator `R_d = log (x₁ + y₁√d)` of the Pell equation, `x₁ + y₁√d` the fundamental
solution. It is the regulator of the kernel of the norm map `ℤ[√d]^× → ℤ^×`, not of `ℤ[√d]^×`
(twice the latter when the fundamental unit has norm `−1`). It is `log 1 = 0` when `d ≤ 0` or `d`
is a square.
See more: Lenstra, *Solving the Pell equation*, MSRI Publ. 44, §3, unnumbered.
Catalogue: nt-def-regulator. -/
noncomputable def regulator (d : ℤ) : ℝ :=
  Real.log ((fundamentalSolution d).x + (fundamentalSolution d).y * √(d : ℝ))

open Computability Turing in
/-- An algorithm with input `d`, written in binary (`Computability.encodeNat`), given as a Turing
machine computing `f` (`Turing.TM2ComputableInTime`), runs in polynomial time when for some
`c₀ > 0` the machine itself, on every admissible input `d` (a non-square), halts with output `f d`
within `⌊(1 + log d) ^ c₀⌋` steps. The bound is on the machine's actual step count, not on the
certified time function `A.time`, so the notion depends only on the machine and its alphabets.
Steps of the machine stand in for bit operations.
See more: Lenstra, *Solving the Pell equation*, MSRI Publ. 44, §3, unnumbered.
Catalogue: nt-def-polynomial-time-algorithm-2. -/
def IsPolynomialTime {β βΓ : Type} {eb : β → List βΓ} {f : ℕ → β}
    (A : TM2ComputableInTime encodeNat eb f) : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ d : ℕ, ¬IsSquare d →
    Nonempty (TM2OutputsInTime A.tm (List.map A.inputAlphabet.invFun (encodeNat d))
      (some (List.map A.outputAlphabet.invFun (eb (f d)))) ⌊(1 + Real.log d) ^ c₀⌋₊)

/-- One factor `(a + b√d) ^ n` of a power product: integers `a, b, n` with `n ≠ 0` and
`a + b√d ≠ 0` (`a ≠ 0` or `b ≠ 0`).
See more: Lenstra, *Solving the Pell equation*, MSRI Publ. 44, §5, unnumbered.
Catalogue: nt-def-power-product. -/
structure PowerProduct.Factor where
  /-- the rational part `a` of the base -/
  a : ℤ
  /-- the coefficient `b` of `√d` in the base -/
  b : ℤ
  /-- the exponent -/
  n : ℤ
  /-- the exponent is nonzero -/
  n_ne_zero : n ≠ 0
  /-- the base `a + b√d` is nonzero -/
  base_ne_zero : a ≠ 0 ∨ b ≠ 0

/-- A power product `∏_{i=1}^{t} (aᵢ + bᵢ√d) ^ nᵢ` in `ℚ(√d)`, as the expression: the list of its
`t ≥ 0` factors (the empty list is the empty product). The expression does not depend on `d`.
See more: Lenstra, *Solving the Pell equation*, MSRI Publ. 44, §5, unnumbered.
Catalogue: nt-def-power-product. -/
abbrev PowerProduct : Type := List PowerProduct.Factor

/-- The element of `ℚ(√d) = QuadraticAlgebra ℚ d 0` that a power product represents, for `d` not
a rational square (`ℚ(√d)` a field, so negative exponents are inverses).
See more: Lenstra, *Solving the Pell equation*, MSRI Publ. 44, §5, unnumbered.
Catalogue: nt-def-power-product. -/
def PowerProduct.eval (d : ℤ) [Fact (∀ r : ℚ, r ^ 2 ≠ (d : ℚ) + 0 * r)] (P : PowerProduct) :
    QuadraticAlgebra ℚ (d : ℚ) 0 :=
  (P.map fun f ↦ (⟨f.a, f.b⟩ : QuadraticAlgebra ℚ (d : ℚ) 0) ^ f.n).prod

/-- The length `∑ᵢ (log |nᵢ| + log (|aᵢ| + |bᵢ|√d))` of a power product expression, roughly the
number of bits needed to write down the `aᵢ, bᵢ, nᵢ`; the empty product has length `0`.
See more: Lenstra, *Solving the Pell equation*, MSRI Publ. 44, p. 11, prose.
Catalogue: nt-def-length-of-a-power-product-expression. -/
noncomputable def PowerProduct.length (d : ℤ) (P : PowerProduct) : ℝ :=
  (P.map fun f ↦ Real.log |(f.n : ℝ)| + Real.log (|(f.a : ℝ)| + |(f.b : ℝ)| * √(d : ℝ))).sum

/-- The continued fraction method: `l` is the period length of the (purely periodic) expansion
of `⌊√d⌋ + √d`; the output is the numerator and denominator `(p_n, q_n)` of the `n`-th convergent
of `√d = [a₀; a₁, a₂, …]`, with `n = l − 1` (end of the first period) if `l` is even and
`n = 2l − 1` (end of the second period) if `l` is odd. The convergents are taken for `√d`,
not for `⌊√d⌋ + √d`, whose head `2a₀` would give `(x₁ + a₀y₁, y₁)`. For `d` a square there is no
period (`l = 0`, junk) and the value is `(⌊√d⌋, 1)`.
See more: Lenstra, *Solving the Pell equation*, MSRI Publ. 44, §1, unnumbered.
Catalogue: nt-con-continued-fraction-method-for-solving-pell-s-equation. -/
noncomputable def cfMethod (d : ℤ) : ℤ × ℤ :=
  let l := (GenContFract.of ((⌊√(d : ℝ)⌋ : ℝ) + √(d : ℝ))).period
  let n := if Even l then l - 1 else 2 * l - 1
  (⌊(GenContFract.of √(d : ℝ)).nums n⌋, ⌊(GenContFract.of √(d : ℝ)).dens n⌋)

/-- The complete quotients `ξ₀ = ⌊√d⌋ + √d`, `ξ_{k+1} = 1 / (ξ_k − ⌊ξ_k⌋)` of the continued
fraction of `⌊√d⌋ + √d`, whose period they traverse (Mathlib's `IntFractPair.stream` records
`⌊ξ_k⌋` and `ξ_k − ⌊ξ_k⌋`). For `d` a square the fractional parts vanish and `ξ_k = 0` for `k ≥ 1`.
See more: Lenstra, *Solving the Pell equation*, MSRI Publ. 44, p. 12, prose.
Catalogue: nt-con-infrastructure. -/
noncomputable def completeQuotient (d : ℤ) : ℕ → ℝ
  | 0 => ⌊√(d : ℝ)⌋ + √(d : ℝ)
  | k + 1 => (Int.fract (completeQuotient d k))⁻¹

/-- Shanks's infrastructure: the embedding of the period of the continued fraction of
`⌊√d⌋ + √d` in the circle group `ℝ / R_d ℤ` of circumference the regulator. The `k`-th step of the
period is the reduced principal ideal `ℤ + ℤ ξ_k = (ξ₁ ⋯ ξ_k) ℤ[√d]`, and it goes to its distance
`δ_k = ∑_{1 ≤ j ≤ k} log ξ_j` from `ℤ[√d]`, the step `k = 0`: the logarithm of that generator.
It is periodic in `k` with period `l` (`l` even) or `2l` (`l` odd). The description of the circle
as the kernel of `Pic⁰ → Pic` of the Arakelov curve of `ℤ[√d]` is not formalised; there the metric of
each ideal would be scaled to degree `0`, which moves its point by half the logarithm of its norm.
See more: Lenstra, *Solving the Pell equation*, MSRI Publ. 44, p. 12, prose.
Catalogue: nt-con-infrastructure. -/
noncomputable def infrastructure (d : ℤ) (k : ℕ) : AddCircle (regulator d) :=
  ((∑ j ∈ Finset.range k, Real.log (completeQuotient d (j + 1)) : ℝ) : AddCircle (regulator d))

end Pell
