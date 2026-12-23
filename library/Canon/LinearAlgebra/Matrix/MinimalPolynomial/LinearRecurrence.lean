import Canon.LinearAlgebra.Endomorphism.FunctionalCalculus
import Canon.LinearAlgebra.Matrix.MinimalPolynomial.Wiedemann
import Mathlib.LinearAlgebra.Dual.Defs

open Polynomial

namespace LinearRecurrence

variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]

/-- **Linearly generated (linear recurring) sequence.** `Ψ` is linearly generated over `R` when for
some `k ≥ 0` and `c_0, …, c_{k-1} ∈ R`, `α_{k+i} = Σ_{j<k} c_j α_{j+i}` for every `i ≥ 0`. With
`k = 0` the recurrence says `α_i = 0`, so the zero sequence is linearly generated.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §18.1, unnumbered.
Catalogue: nt-def-linear-recurring-sequence. -/
def IsLinearlyGenerated (R : Type*) [Semiring R] [Module R V] (Ψ : ℕ → V) : Prop :=
  ∃ (k : ℕ) (c : Fin k → R), ∀ i, Ψ (k + i) = ∑ j : Fin k, c j • Ψ (j + i)

/-- **Star product of a polynomial and a sequence.** For `g = Σ_j a_j X^j` and `Ψ = (α_i)`,
`g ⋆ Ψ = Σ_j a_j α_j`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §18.1, unnumbered.
Catalogue: nt-not-star-product-of-a-polynomial-and-a-sequence. -/
def starProd (g : R[X]) (Ψ : ℕ → V) : V :=
  g.sum fun j a => a • Ψ j

/-- **Generating polynomial of a sequence.** `g` is a generating polynomial for `Ψ` when
`(X^i g) ⋆ Ψ = 0` for every `i ≥ 0`. The zero polynomial generates every sequence.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §18.1, unnumbered
(equation 18.1).
Catalogue: nt-def-generating-polynomial-of-a-sequence. -/
def IsGeneratingPoly (g : R[X]) (Ψ : ℕ → V) : Prop :=
  ∀ i : ℕ, starProd (X ^ i * g) Ψ = 0

/-- **The set `G(Ψ)` of generating polynomials of a sequence.**

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §18.1, unnumbered
(equation 18.1).
Catalogue: nt-def-generating-polynomial-of-a-sequence. -/
def generatingPolys (R : Type*) [Semiring R] [Module R V] (Ψ : ℕ → V) : Set R[X] :=
  {g | IsGeneratingPoly g Ψ}

end LinearRecurrence

namespace LinearRecurrence

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- **Full-rank linearly generated sequence.** `Ψ` has full rank when it has a non-zero generating
polynomial `g` such that `α_0, …, α_{deg g - 1}` are linearly independent. Such a `g` is then an
associate of the minimal polynomial `φ` of `Ψ`: this is Shoup's condition that
`α_0, …, α_{m-1}` be linearly independent for `m = deg φ`. The zero sequence has full rank
(`φ = 1`, `m = 0`).

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §18.3, unnumbered.
Catalogue: nt-def-full-rank-linearly-generated-sequence. -/
def IsFullRank (F : Type*) [Field F] [Module F V] (Ψ : ℕ → V) : Prop :=
  ∃ g : F[X], g ≠ 0 ∧ IsGeneratingPoly g Ψ ∧ LinearIndependent F fun i : Fin g.natDegree => Ψ i

/-- **Projected sequence.** For a projection `π ∈ D_F(V)`, the scalar sequence
`Ψ_π = (π(α_i))_{i ≥ 0}`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §18.3, unnumbered.
Catalogue: nt-con-projected-sequence. -/
def projectedSeq (π : Module.Dual F V) (Ψ : ℕ → V) : ℕ → F :=
  fun i => π (Ψ i)

end LinearRecurrence

namespace Polynomial

variable {F : Type*} [Field F]

/-- **Extended Euclidean algorithm stopped at degree `r*`.** On the triples
`(r_i, s_i, t_i)` of the extended Euclidean algorithm (`r_i = f s_i + h t_i`), started at
`a = (f, 1, 0)`, `b = (h, 0, 1)` and continued by `q = r_{i-1} / r_i`,
`(r, s, t)_{i+1} = (r, s, t)_{i-1} - q (r, s, t)_i`, return the first triple with
`deg r_i < r*`, as in Theorem 17.8; `fuel` bounds the number of triples examined.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §18.2, unnumbered
(algorithm following Theorem 18.2).
See more: Stein, *Modular Forms, a Computational Approach*, Algorithm 7.14.
Catalogue: nt-con-algorithm-computing-the-minimal-polynomial-of-a-scalar-linea. -/
noncomputable def extendedEuclidUntil (rstar : ℕ) :
    ℕ → F[X] × F[X] × F[X] → F[X] × F[X] × F[X] → F[X] × F[X] × F[X]
  | 0, a, _ => a
  | fuel + 1, a, b =>
    if a.1.degree < rstar then a else
      let q := a.1 / b.1
      extendedEuclidUntil rstar fuel b (a.1 - b.1 * q, a.2.1 - b.2.1 * q, a.2.2 - b.2.2 * q)

end Polynomial

namespace LinearRecurrence

variable {F : Type*} [Field F]

/-- **Minimal polynomial of a scalar sequence from its initial segment.** Take a bound `M` on the
degree of the minimal polynomial of the linearly generated sequence `z = (z_i)`, and the terms
`z_0, …, z_{2M-1}`. Run the extended Euclidean algorithm on `f = X^{2M}` and
`h = Σ_{i<2M} z_i X^{2M-1-i}` until the first remainder of degree `< M` (Theorem 17.8 with
`r* = t* = M`). This gives `(r_0, s_0, t_0)`; the output is `t_0 / lc(t_0)`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §18.2, unnumbered
(algorithm following Theorem 18.2).
See more: Stein, *Modular Forms, a Computational Approach*, Algorithm 7.14.
Catalogue: nt-con-algorithm-computing-the-minimal-polynomial-of-a-scalar-linea. -/
noncomputable def minpolyOfInitialSegment (M : ℕ) (z : ℕ → F) : F[X] :=
  let h := ∑ i ∈ Finset.range (2 * M), C (z i) * X ^ (2 * M - 1 - i)
  let t := (extendedEuclidUntil M (2 * M + 2) (X ^ (2 * M), 1, 0) (h, 0, 1)).2.2
  t * C t.leadingCoeff⁻¹

end LinearRecurrence

namespace Module.End

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- **Just-in-time projections.** The projections `z_i = π(α_i)`, `i < n`, of `α_i = τ^i(β)`,
computed by `α ← β`, then `n` times: record `π(α)`, update `α ← τ(α)`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §18.4, unnumbered.
Catalogue: nt-con-just-in-time-evaluation-strategy-for-algorithm-mp-applied-to. -/
def iterateProjections (τ : Module.End F V) (π : Module.Dual F V) : ℕ → V → List F
  | 0, _ => []
  | n + 1, α => π α :: iterateProjections τ π n (τ α)

/-- **Just-in-time evaluation of `g ⋆ Ψ` for `Ψ = (τ^i(β))`.** For `g = Σ_{j ≤ k} a_j X^j`, Horner's
scheme: `ν ← 0`, then for `j` from `k` down to `0`, `ν ← τ(ν) + a_j β`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §18.4, unnumbered.
Catalogue: nt-con-just-in-time-evaluation-strategy-for-algorithm-mp-applied-to. -/
def hornerStar (τ : Module.End F V) (β : V) (g : F[X]) : V :=
  (List.range (g.natDegree + 1)).foldr (fun j ν => τ ν + g.coeff j • β) 0

/-- **Solving `τ(γ) = δ` for bijective `τ`.** With `φ = Σ_{j ≤ m} c_j X^j` the minimal polynomial
of `(τ^i(δ))` returned by Algorithm MP, output `γ = -c_0⁻¹ (c_1 δ + c_2 τ(δ) + ⋯ + c_m τ^{m-1}(δ))`,
evaluated by `hornerStar` on `φ / X` (`Polynomial.divX`).

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §18.4, unnumbered.
Catalogue: nt-con-algorithm-for-solving-when-is-bijective. -/
noncomputable def wiedemannSolve (τ : Module.End F V) (δ : V) (φ : F[X]) : V :=
  -(φ.coeff 0)⁻¹ • hornerStar τ δ φ.divX

/-- **One attempt at a non-zero kernel vector of a non-bijective `τ`.** With `φ = Σ_{j ≤ m} c_j X^j`
the minimal polynomial of `(τ^i(β))`: if `c_0 = 0` output `γ = c_1 β + ⋯ + c_m τ^{m-1}(β)`;
otherwise `β` is bad (`none`) and the algorithm retries with a fresh random `β`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §18.4, unnumbered.
Catalogue: nt-con-algorithm-for-finding-a-non-zero-element-of-ker-when-is-not. -/
noncomputable def wiedemannKernelAttempt [DecidableEq F] (τ : Module.End F V) (β : V)
    (φ : F[X]) : Option V :=
  if φ.coeff 0 = 0 then some (hornerStar τ β φ.divX) else none

end Module.End
