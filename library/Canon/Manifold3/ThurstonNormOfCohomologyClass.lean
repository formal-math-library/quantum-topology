/-
The Thurston norm of a first cohomology class as a least complexity of dual surfaces.
-/
import Canon.Manifold3.ThurstonNormOfHom

/-!
# The Thurston norm of a class in `H¹(N; ℤ)`, as a minimum over dual surfaces

For a 3-manifold `N` and a class `φ ∈ H¹(N; ℤ)` the Thurston norm is
`‖φ‖_T = min {χ₋(S) | S a properly embedded surface in N dual to φ}`, where `χ₋` adds up
`max (-χ) 0` over the components of a compact orientable surface.

This file writes the norm in exactly that shape: it collects the complexities of the surfaces
dual to `φ` into a set and takes its least element.  Surfaces are subsets of `N`; duality to `φ`
is `Manifold3.IsDualSurface`, and the complexity of a compact orientable surface is
`Surface.HasChiMinus`.

## Main definition

* `Manifold3.thurstonNormOfCohomologyClass φ`: the least complexity of a surface dual to `φ`.

It has the same values as `Manifold3.thurstonNormOfHom`, which is written as an iterated
infimum; the tests prove this.
-/

namespace Manifold3

variable {N : Type*} [TopologicalSpace N] {x₀ : N}

/-- The **Thurston norm** `‖φ‖_T` of a class `φ ∈ H¹(N; ℤ)`, in the sources for a compact
connected oriented 3-manifold `N` whose boundary is empty or consists of tori: the least number
`χ₋(S)` among the surfaces `S` in `N` that are dual to `φ`.

The class is given by its values on loops, a homomorphism from `π₁(N, x₀)` to `ℤ`.  A surface is
a subset `S` of `N` with `Manifold3.IsDualSurface φ S` (a two-sided fibre of a map from `N` to
the circle that induces `φ`), and `c` is its complexity when `Surface.HasChiMinus S c` holds,
which also makes `S` a compact orientable surface.  The norm is the infimum, in `ℕ∞`, of the set
of all such `c`; since these are natural numbers the infimum is a minimum as soon as one dual
surface exists.

See more: friedl-vidussi-twisted-alexander-fibered p.1
See more: lackenby-certification-knottedness p.2
See more: friedl-vidussi-twisted-alexander-fibered p.1
Convention: a class of `H¹(N; ℤ)` is a homomorphism `π₁(N, x₀) → ℤ`, written `FundamentalGroup N x₀ →* Multiplicative ℤ`; the value lies in `ℕ∞` and is `⊤` exactly when no subset of `N` is a compact orientable surface dual to `φ`; `N` may be any topological space. -/
noncomputable def thurstonNormOfCohomologyClass
    (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) : ℕ∞ :=
  sInf {m : ℕ∞ | ∃ (S : Set N) (c : ℕ), IsDualSurface φ S ∧ Surface.HasChiMinus S c ∧ m = c}

end Manifold3
