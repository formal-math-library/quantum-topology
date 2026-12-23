import Canon.NumberTheory.Automorphic.GodementJacquet
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Topology.Algebra.InfiniteSum.Basic

open Polynomial MeasureTheory Matrix
open scoped WithZero

noncomputable section

namespace PowerSeries

variable {E : Type*} [Field E] {ι : Type*}

/-- The Euler product `∏_{x ∈ |X|} P_x(t^{deg x})⁻¹` of the polynomials `P_x` (constant term
`1`) over closed points `x` of degree `deg x`, as a formal power series in `t`: its
`t^N`-coefficient is that of the finite product over the points of degree `≤ N`.
See more: fgv-whittaker-patterns, §10.2, unnumbered.
Catalogue: rt-def-l-function. -/
def eulerProduct (deg : ι → ℕ) (P : ι → E[X]) : PowerSeries E :=
  mk fun N => coeff N
    (∏ᶠ x ∈ {x | deg x ≤ N}, ((Polynomial.expand E (deg x) (P x) : E[X]) : PowerSeries E)⁻¹)

/-- The L-function `L(Γ¹, Γ², t) = ∏_{x ∈ |X|} det(1 − (γ¹_x ⊗ γ²_x) t^{deg x})⁻¹` of two
collections of semisimple conjugacy classes `γ¹_x ∈ GL_k(E)`, `γ²_x ∈ GL_n(E)`, each given by its
eigenvalue multiset, so that `det(1 − (γ¹_x ⊗ γ²_x) t) = ∏_{α ∈ Γ¹_x, β ∈ Γ²_x} (1 − α β t)`.
See more: fgv-whittaker-patterns, §10.2, unnumbered.
Catalogue: rt-def-l-function. -/
def satakeLFunction (deg : ι → ℕ) (Γ₁ Γ₂ : ι → Multiset E) : PowerSeries E :=
  eulerProduct deg fun x =>
    ((Γ₁ x ×ˢ Γ₂ x).map fun p => (1 : E[X]) - Polynomial.C (p.1 * p.2) * Polynomial.X).prod

/-- The L-function `L(X, F, π'; t) = ∏_{x ∈ |X|} L_x(F, π'; t)` of a Galois representation `F`
twisted by a cuspidal automorphic representation `π'`, from the local polynomials
`P_x = det(1 − t Frob_x, F) = ∏ᵢ (1 − αᵢ t)` and `Q_x = P(π'_x; t) = ∏ⱼ (1 − βⱼ t)`:
`L_x(F, π'; t) = ∏_{i,j} (1 − αᵢ βⱼ t^{deg x})⁻¹`. The `αᵢ` (resp. `βⱼ`) are the roots of the
reversed polynomial, complete because `E` is algebraically closed (`Q̄_ℓ`).
See more: laumon-1987-fourier-weil, p. 190-191, proof of (3.2.2.3), unnumbered.
Catalogue: rt-con-l-function-galois-representation-twisted-automorphic-represe. -/
def twistedLFunction [IsAlgClosed E] (deg : ι → ℕ) (P Q : ι → E[X]) : PowerSeries E :=
  satakeLFunction deg (fun x => (P x).reverse.roots) (fun x => (Q x).reverse.roots)

end PowerSeries

namespace Representation

section Abstract

variable {G S V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]

/-- Deligne's abstract L-function `L(T) = ∏_{v ∈ S} det(1 − T(x_v))⁻¹` of a representation `T`
of `G`, for points `v ∈ S` with Frobenius elements `x_v ∈ G` (the product is independent of the
representative of the conjugacy class). The value is the infinite product in `ℂ`; outside its
domain of absolute convergence (`Re(T) > 1`) it is Mathlib's junk value.
See more: deligne-1980-weil-ii, §2.1.1, unnumbered, following (B'').
Catalogue: rt-con-l-function. -/
def eulerLFunction (T : Representation ℂ G V) (x : S → G) : ℂ :=
  ∏' v, (LinearMap.det (1 - T (x v)))⁻¹

/-- Deligne's `L(T, s) = L(T ω_s)`, with `ω_s(g) = q^{-s deg g}`, so that
`L(T, s) = ∏_{v ∈ S} det(1 − N_v^{-s} T(x_v))⁻¹` with `N_v = q^{deg x_v}`; here
`deg : G →* ℤ` is the degree and `q > 1`.
See more: deligne-1980-weil-ii, §2.1.1, unnumbered, following (B'').
Catalogue: rt-con-l-function. -/
def eulerLFunctionAt (T : Representation ℂ G V) (x : S → G) (deg : G →* Multiplicative ℤ)
    (q : ℝ) (s : ℂ) : ℂ :=
  ∏' v, (LinearMap.det (1 - ((q : ℂ) ^ (-s * ((Multiplicative.toAdd (deg (x v)) : ℤ) : ℂ))) •
    T (x v)))⁻¹

end Abstract

section LocalFactor

variable {n K V : Type*} [Fintype n] [DecidableEq n] [Field K] [Valued K ℤᵐ⁰]
  [MeasurableSpace (Matrix n n K)] [AddCommGroup V] [Module ℂ V]

open scoped Classical in
/-- The local L-factor `L(π_x; t) = 1/P(π_x; t)` of a representation `π_x` of `GL_n(K_x)`, with
`P(π_x; t)` the Godement–Jacquet polynomial (constant term `1`) of any
`GodementJacquetFactors` datum (all data share it). For `π_x` an admissible irreducible local
component of a cuspidal automorphic representation, `deg P ≤ n`; without a datum the factor is
the empty one, `1`.
See more: laumon-1987-fourier-weil, Display (3.1.2.2).
Catalogue: rt-def-local-l-factor-automorphic-representation. -/
def godementJacquetLocalLFactor (ρ : Representation ℂ (GL n K) V) (ψ : AddChar K Circle)
    (μM : Measure (Matrix n n K)) (μ : Measure (GL n K)) : PowerSeries ℂ :=
  if h : Nonempty (GodementJacquetFactors ρ ψ μM μ) then ((h.some.L : ℂ[X]) : PowerSeries ℂ)⁻¹
  else 1

end LocalFactor

section LocalSystem

variable {E : Type*} [Field E] {W V ι : Type*} [Group W] [AddCommGroup V]
  [Module E V] [Module.Free E V] [Module.Finite E V]

/-- `L(π × E, t) := L(Γ_π, Γ_E, t)` for an unramified automorphic representation `π` of
`GL_k(A)` with Satake collection `Γ_π` and a local system `E` on `X`, a representation of
`W = π₁(X)`, with Frobenius elements `Fr_x ∈ W`: `Γ_E(x)` is the eigenvalue multiset of `Fr_x`
on the fibre (the class of `Fr_x | E_x`), complete because `E` is algebraically closed (`Q̄_ℓ`).
See more: fgv-whittaker-patterns, p. 43, unnumbered.
Catalogue: rt-not-l-function-automorphic-representation-against-local-system. -/
def automorphicLFunction [IsAlgClosed E] (deg : ι → ℕ) (Γπ : ι → Multiset Eˣ)
    (ρ : Representation E W V) (frob : ι → W) : PowerSeries E :=
  PowerSeries.satakeLFunction deg (fun x => (Γπ x).map Units.val)
    (fun x => (LinearMap.charpoly (ρ (frob x))).roots)

end LocalSystem

end Representation
