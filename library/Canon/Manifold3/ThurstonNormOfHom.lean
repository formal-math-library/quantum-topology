/-
The Thurston norm of a class in `H¹(N; ℤ) = Hom(π₁(N), ℤ)`.
-/
import Canon.Surface.ChiMinus
import Canon.Topology.FibersOverCircle

/-!
# The Thurston norm of a first cohomology class

Let `N` be a 3-manifold and `φ ∈ H¹(N; ℤ) = Hom(π₁(N), ℤ)`.  The Thurston norm `‖φ‖_T` is the
least complexity `χ₋(S)` of a properly embedded surface `S` in `N` that is dual to `φ`.

Duality is expressed without homology.  A map `f : N → S¹` inducing `φ` on fundamental groups
has, over a point `p` near which it is a product, a fibre `S = f⁻¹(p)` with a product
neighbourhood `U × S`; such a fibre is a two-sided surface whose boundary is its intersection
with the boundary of `N`, and the loops of `N` cross it algebraically `φ` times.  Conversely a
properly embedded oriented surface dual to `φ` is the fibre of the map that sends a product
neighbourhood `S × (-1, 1)` around the circle and the rest of `N` to a point.  That these are the
properly embedded surfaces whose class in `H₂(N, ∂N; ℤ)` is Poincaré–Lefschetz dual to `φ` is the
theorem `Checks.HomologicalDual.isDualSurface_iff_isHomologicalDual`.

## Main definitions

* `Manifold3.IsDualSurface φ S`: the subset `S` of `N` is a fibre, over a point near which the
  map is a product, of a map to the circle that induces `φ`.
* `Manifold3.thurstonNormOfHom φ`: the Thurston norm of `φ`, with values in `ℕ∞`.
-/

namespace Manifold3

variable {N : Type*} [TopologicalSpace N] {x₀ : N}

/-- The subset `S` of the space `N` is a surface dual to the class
`φ : π₁(N, x₀) → ℤ`, for one of its two transverse orientations.

There are a continuous map `f : N → S¹`, a point `p` of the circle and an open set `U` of the
circle containing `p` such that `S` is the fibre `f⁻¹(p)`, the map `f` is a product over `U`
with fibre `S` (a homeomorphism `h` from `f⁻¹(U)` onto `U × S` has `f` as its first component),
and `f` induces `φ` on fundamental groups when `π₁(S¹, f x₀)` is identified with `ℤ` by the
winding number.  The product structure makes `S` two-sided in `N`.  The empty set is allowed:
it is dual to the trivial class.  Nothing is asked of `S` as a space: that it is a compact
surface is part of `Surface.HasChiMinus`.

In a compact connected oriented smooth 3-manifold `N`, with or without boundary, a compact
orientable surface `S` is dual to `φ` in this sense exactly when it is properly embedded and, for
one of its orientations, the image of its fundamental class in `H₂(N, ∂N; ℤ)` is the
Poincaré–Lefschetz dual of `φ`.  This is the theorem
`Checks.HomologicalDual.isDualSurface_iff_isHomologicalDual`. -/
def IsDualSurface (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) (S : Set N) : Prop :=
  ∃ (f : C(N, Circle)) (p : Circle) (U : Set Circle) (h : ↥(f ⁻¹' U) ≃ₜ ↥U × ↥S),
    IsOpen U ∧ p ∈ U ∧ f ⁻¹' {p} = S ∧ (∀ x, ((h x).1 : Circle) = f x) ∧
      ∀ γ : FundamentalGroup N x₀,
        Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) = φ γ

/-- The **Thurston norm** `‖φ‖_T` of a class `φ ∈ H¹(N; ℤ) = Hom(π₁(N, x₀), ℤ)`: the least
complexity `χ₋(S)` of a compact orientable surface `S` in `N` that is dual to `φ`.  The infimum
runs over all subsets `S` with `Manifold3.IsDualSurface φ S` and all numbers `c` with
`Surface.HasChiMinus S c`; as the complexities are natural numbers, it is attained when there
is such a surface.  In a compact connected oriented smooth 3-manifold the norm is the same when the
surfaces are those dual to `φ` in homology:
`Checks.HomologicalDual.thurstonNormOfHom_eq_iInf_isHomologicalDual`.

See more: friedl-vidussi-twisted-alexander-fibered p.1
Convention: the value lies in `ℕ∞` and is `⊤` exactly when no subset of `N` is both dual to `φ` and a compact orientable surface; `N` is any topological space with base point `x₀`, and `Hom(π₁(N), ℤ)` is written `FundamentalGroup N x₀ →* Multiplicative ℤ`. -/
noncomputable def thurstonNormOfHom (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) : ℕ∞ :=
  ⨅ (S : Set N) (c : ℕ) (_ : IsDualSurface φ S) (_ : Surface.HasChiMinus S c), (c : ℕ∞)

end Manifold3
