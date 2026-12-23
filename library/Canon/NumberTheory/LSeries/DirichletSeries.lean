import Canon.NumberTheory.ClassFieldTheory.Modulus
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.NumberTheory.LSeries.Basic

noncomputable section

open NumberField IsDedekindDomain Filter Topology
open scoped nonZeroDivisors

/-- `f` has pole order `δ ∈ ℚ` at `s = 1`: for some `n ≥ 1`, `f^n` (given on `Re s > 1`) extends
to a function meromorphic on a neighbourhood of `1` with a pole of order `m ≥ 0` there, and
`δ = m/n`.
Original citation: Milne (2020), Class Field Theory, p. 191.
See more: Sutherland, 18.785 Number theory I, Lecture 21 (Fall 2021), Definitions 21.10 and 21.11.
Catalogue: nt-def-polar-density. -/
def Complex.HasPolarOrderAtOne (f : ℂ → ℂ) (δ : ℚ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ m : ℕ, ∃ g : ℂ → ℂ, ∃ U ∈ 𝓝 (1 : ℂ), MeromorphicOn g U ∧
    (∀ z ∈ U, 1 < z.re → g z = f z ^ n) ∧
    meromorphicOrderAt g 1 = ((-m : ℤ) : WithTop ℤ) ∧ δ = m / n

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- The Euler product `g(s) = Π_{p ∉ S} [(1 - α_1(p)Np^{-s}) ⋯ (1 - α_d(p)Np^{-s})]^{-1}` over the
prime ideals of `𝒪_K` outside the finite set `S`.
Original citation: Milne (2020), Class Field Theory, p. 183.
See more: Conrad, History of class field theory, Definition 6.1; Sharifi, Algebraic Number Theory,
Theorem 7.1.12.
Catalogue: nt-def-euler-product. -/
def eulerProduct {d : ℕ} (S : Finset (HeightOneSpectrum (𝓞 K)))
    (α : HeightOneSpectrum (𝓞 K) → Fin d → ℂ) (s : ℂ) : ℂ :=
  ∏' v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S},
    (∏ i, (1 - α v i * (Ideal.absNorm v.1.asIdeal : ℂ) ^ (-s)))⁻¹

/-- The zeta function `ζ_{K,T}(s) = Π_{p ∈ T} (1 - Np^{-s})^{-1}` of a set `T` of prime ideals.
Original citation: Milne (2020), Class Field Theory, p. 191.
See more: Sutherland, 18.785 Number theory I, Lecture 21 (Fall 2021), Definitions 21.10 and 21.11.
Catalogue: nt-con-partial-zeta-function-k-t-s-over-a-set-of-primes. -/
def partialDedekindZeta (T : Set (HeightOneSpectrum (𝓞 K))) (s : ℂ) : ℂ :=
  ∏' v : T, (1 - (Ideal.absNorm v.1.asIdeal : ℂ) ^ (-s))⁻¹

/-- `T` has polar density `δ`: some `ζ_{K,T}(s)^n`, `n ≥ 1`, extends meromorphically to a
neighbourhood of `s = 1` with a pole of order `m` there, and `δ = m/n`.
Original citation: Milne (2020), Class Field Theory, p. 191.
See more: Sutherland, 18.785 Number theory I, Lecture 21 (Fall 2021), Definitions 21.10 and 21.11.
Catalogue: nt-def-polar-density. -/
def HasPolarDensity (T : Set (HeightOneSpectrum (𝓞 K))) (δ : ℚ) : Prop :=
  Complex.HasPolarOrderAtOne (partialDedekindZeta T) δ

open Classical in
/-- The polar density `δ(T)` of `T`, when `T` has one (and `0` otherwise).
Original citation: Milne (2020), Class Field Theory, p. 191.
See more: Sutherland, 18.785 Number theory I, Lecture 21 (Fall 2021), Definitions 21.10 and 21.11.
Catalogue: nt-def-polar-density. -/
def polarDensity (T : Set (HeightOneSpectrum (𝓞 K))) : ℚ :=
  if h : ∃ δ, HasPolarDensity T δ then h.choose else 0

namespace Modulus

variable (m : Modulus K)

open Classical in
/-- The class in `C_m` of an integral ideal `a` prime to `m` (`a ∈ I^{S(m)}`), and `none` if `a` is
not prime to `m` or is `0`.
Original citation: Milne (2020), Class Field Theory, Example 1.1(c).
See more: Snowden, Math 776: Applications: L-functions and densities, Example 1.4; Raghuram, Notes on
the arithmetic of Hecke L-functions, arXiv:2207.03399; Kopp and Lagarias, Ray class groups and ray
class fields for orders of number fields, arXiv:2212.09177, Definition 5.10.
Catalogue: nt-def-dirichlet-character-2. -/
def rayClass (I : Ideal (𝓞 K)) : Option m.rayClassGroup :=
  if h : ∃ u : idealsAwayFrom K m.finiteSupport,
      ((u : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) = I
  then some (QuotientGroup.mk h.choose) else none

/-- A Dirichlet (Weber) character modulo `m`: a homomorphism `χ : C_m = I^{S(m)}/i(K_{m,1}) → ℂ^×`,
equivalently `χ : I^{S(m)} → ℂ^×` with `i(K_{m,1}) ⊆ ker χ`.
Original citation: Milne (2020), Class Field Theory, Example 1.1(c).
See more: Snowden, Math 776: Applications: L-functions and densities, Example 1.4; Raghuram, Notes on
the arithmetic of Hecke L-functions, arXiv:2207.03399; Kopp and Lagarias, Ray class groups and ray
class fields for orders of number fields, arXiv:2212.09177, Definition 5.10.
Catalogue: nt-def-dirichlet-character-2. -/
abbrev DirichletCharacter : Type _ := m.rayClassGroup →* ℂˣ

namespace DirichletCharacter

variable {m} (χ : m.DirichletCharacter)

/-- The value `χ(a)` at an integral ideal `a`: `χ` of its ray class if `a` is prime to `m`, and `0`
otherwise.
Original citation: Milne (2020), Class Field Theory, Example 1.1(c).
See more: Snowden, Math 776: Applications: L-functions and densities, Example 1.4; Raghuram, Notes on
the arithmetic of Hecke L-functions, arXiv:2207.03399; Kopp and Lagarias, Ray class groups and ray
class fields for orders of number fields, arXiv:2212.09177, Definition 5.10.
Catalogue: nt-def-dirichlet-character-2. -/
def idealValue (I : Ideal (𝓞 K)) : ℂ :=
  (m.rayClass I).elim 0 fun k => (χ k : ℂ)

/-- The `n`-th coefficient `Σ_{Na = n} χ(a)` of `L(s, χ)`, the sum over integral ideals of norm `n`.
Original citation: Milne (2020), Class Field Theory, Example 1.1(c).
See more: Snowden, Math 776: Applications: L-functions and densities, Example 1.4; Raghuram, Notes on
the arithmetic of Hecke L-functions, arXiv:2207.03399; Kopp and Lagarias, Ray class groups and ray
class fields for orders of number fields, arXiv:2212.09177, Definition 5.10.
Catalogue: nt-def-dirichlet-l-series-2. -/
def coeff (n : ℕ) : ℂ :=
  ∑ᶠ (I : Ideal (𝓞 K)) (_ : Ideal.absNorm I = n), χ.idealValue I

/-- The Dirichlet L-series `L(s, χ) = Σ_{(a, m) = 1} χ(a) Na^{-s}`, as the Dirichlet series with
coefficients `χ.coeff`.
Original citation: Milne (2020), Class Field Theory, Example 1.1(c).
See more: Snowden, Math 776: Applications: L-functions and densities, Example 1.4; Raghuram, Notes on
the arithmetic of Hecke L-functions, arXiv:2207.03399; Kopp and Lagarias, Ray class groups and ray
class fields for orders of number fields, arXiv:2212.09177, Definition 5.10.
Catalogue: nt-def-dirichlet-l-series-2. -/
def LSeries (s : ℂ) : ℂ :=
  _root_.LSeries χ.coeff s

end DirichletCharacter

/-- The `n`-th coefficient of `ζ(s, k)`: the number of integral ideals `a` in the class `k`
with `Na = n`.
Original citation: Milne, Class Field Theory, p. 188.
See more: Snowden, Math 776: Applications: L-functions and densities, §3.
Catalogue: nt-def-partial-zeta-function. -/
def partialZetaCoeff (k : m.rayClassGroup) (n : ℕ) : ℕ :=
  Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n ∧ m.rayClass I = some k}

/-- The partial zeta function `ζ(s, k) = Σ_{a ∈ k} Na^{-s}` of a class `k ∈ C_m`, the sum over the
integral ideals in `k`.
Original citation: Milne (2020), Class Field Theory, p. 188.
See more: Snowden, Math 776: Applications: L-functions and densities, §3.
Catalogue: nt-def-partial-zeta-function. -/
def partialZeta (k : m.rayClassGroup) (s : ℂ) : ℂ :=
  _root_.LSeries (fun n => (m.partialZetaCoeff k n : ℂ)) s

end Modulus

end NumberField

end
