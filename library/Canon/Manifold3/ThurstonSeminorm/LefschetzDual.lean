/-
The Thurston norm of an integral class through Poincaré–Lefschetz duality.
-/
import Canon.AlgebraicTopology.NegEulerCharacteristic
import Canon.Lemmas.SingularCohomology.Simplex
import Canon.Manifold3.IntegralFirstCohomology
import Canon.Manifold3.ThurstonNormOfHom
import Canon.Manifold3.ThurstonSeminorm.RelativeCapProduct
import Canon.TopManifold.Basic
import Canon.TopManifold.RelativeFundamentalClass
import Canon.TopManifold.Submanifold

/-!
# Surfaces dual to a first cohomology class

A compact oriented manifold `M` of dimension `p + q`, possibly with boundary, has a fundamental class
`[M, ∂M]`, and a class `γ ∈ H^q(M; ℤ)` has a Poincaré–Lefschetz dual `γ ∩ [M, ∂M]` in
`H_p(M, ∂M; ℤ)`.

Let `M` be a compact connected oriented 3-manifold.  A properly embedded surface `S` is dual to a
class `φ` of `H¹(M; ℤ) = Hom(π₁(M), ℤ)` when, for a suitable orientation of `S`, the dual of `φ` is
the image of the fundamental class `[S, ∂S]`.  The Thurston norm of `φ` is the least complexity
`χ₋(S)` of such a surface.

The library defines this norm, as `Manifold3.thurstonNormOfHom φ`, with the surfaces that are fibres
of maps to the circle inducing `φ`.  Those surfaces are named here too, so that the two definitions
can be compared.

## Main definitions

* `ComparisonTheorems.ThurstonNorm.IsPoincareLefschetzDual μ γ y`: the class `y` is `γ ∩ [M, ∂M]`.
* `ComparisonTheorems.ThurstonNorm.IsHomologicalDualSurface μ φ S`: the properly embedded surface `S` is
  dual to `φ`.
* `ComparisonTheorems.ThurstonNorm.homologicalNorm μ φ`: the least complexity of such a surface.
* `ComparisonTheorems.ThurstonNorm.IsFibreDualSurface φ S`: the compact orientable surface `S` is dual to
  `φ` as a fibre of a map to the circle.
-/

open AlgebraicTopology Manifold3 Set TopManifold

universe u

namespace ComparisonTheorems.ThurstonNorm

variable {M : Type u} [TopologicalSpace M] {x₀ : M}

/-- The class `y ∈ H_p(M, ∂M; ℤ)` is the **Poincaré–Lefschetz dual** `γ ∩ [M, ∂M]` of the class
`γ ∈ H^q(M; ℤ)` of a compact manifold `M` of dimension `p + q` with orientation `μ`: the cap product
of `γ` with the relative fundamental class of `M`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.84.
See more: Ranicki, Algebraic and Geometric Surgery, Theorem 4.8; Miller, Lectures on Algebraic Topology
Convention: a relation, since that a fundamental class exists is a theorem; `M` may be any space, and without a fundamental class nothing is dual; an orientation of `M` is one of its interior; in the cap product cochains evaluate on back faces. -/
def IsPoincareLefschetzDual {p q : ℕ} (μ : ROrientation ℤ (p + q) ↥(manifoldBoundary (p + q) M)ᶜ)
    (γ : singularCohomologyB ℤ M ℤ q)
    (y : relativeHomology ℤ (univ : Set M) (manifoldBoundary (p + q) M) (subset_univ _) p) : Prop :=
  ∃ w, IsRelativeFundamentalClass μ w ∧ IsRelativeCapProduct γ w y

/-- The subset `S` of the 3-manifold `M` with orientation `μ` is a properly embedded surface **dual
to** the class `φ ∈ H¹(M; ℤ) = Hom(π₁(M, x₀), ℤ)`: it is a compact locally flat surface with
`S ∩ ∂M = ∂S`, and for a suitable orientation `ν` of `S` the image of the fundamental class
`[S, ∂S]` in `H₂(M, ∂M; ℤ)` is the Poincaré–Lefschetz dual of the class that has the values of `φ` on
the loops at `x₀`.  The surface may be disconnected or empty.

See more: kitayama-survey-thurston-norm p.5
Convention: surfaces are topological and locally flat, which smooth ones are; since the orientation of `S` is free, the other orientation of a connected `M` gives the same surfaces; nothing else is asked of the space `M`. -/
def IsHomologicalDualSurface (μ : ROrientation ℤ 3 ↥(boundary 3 M)ᶜ)
    (φ : IntegralFirstCohomology M x₀) (S : Set M) : Prop :=
  IsCompact S ∧ IsProperSubmanifold 3 2 S ∧
    ∃ (hS : MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(↥S, M)) (boundary 2 ↥S)
        (boundary 3 M))
      (ν : ROrientation ℤ 2 ↥(boundary 2 ↥S)ᶜ)
      (ζ : relativeHomology ℤ (univ : Set ↥S) (boundary 2 ↥S) (subset_univ _) 2)
      (α : singularCocyclesB ℤ M ℤ 1),
      IsRelativeFundamentalClass ν ζ ∧
      (∀ γ : Path x₀ x₀, (α : singularCochain M ℤ 1) (SingularSimplex.ofPath γ) =
        (φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))).toAdd) ∧
      IsPoincareLefschetzDual (p := 2) (q := 1) μ (Submodule.Quotient.mk α)
        ((relativeHomology.map ℤ (⟨Subtype.val, continuous_subtype_val⟩ : C(↥S, M)) (subset_univ _)
          (subset_univ (boundary 3 M)) (mapsTo_univ _ _) hS 2).hom ζ)

/-- The **Thurston norm** `x_M(φ)` of a class `φ ∈ H¹(M; ℤ)` of a compact connected 3-manifold `M`
with orientation `μ`: the least complexity `χ₋(S)` of a properly embedded surface `S` in `M` that is
dual to `φ`.

See more: kitayama-survey-thurston-norm p.5
Convention: the value lies in `ℕ∞` and is `⊤` when there is no such surface, which does not happen for the source's manifolds, though `M` may be any space; otherwise the minimum is attained. -/
noncomputable def homologicalNorm (μ : ROrientation ℤ 3 ↥(boundary 3 M)ᶜ)
    (φ : IntegralFirstCohomology M x₀) : ℕ∞ :=
  ⨅ (S : Set M) (_ : IsHomologicalDualSurface μ φ S), (negEulerCharacteristic ↥S : ℕ∞)

/-- The subset `S` of the 3-manifold `M` is a **compact orientable surface dual to** the class
`φ ∈ H¹(M; ℤ)` as a fibre: it is the inverse image of a point under a map to the circle that induces
`φ` on fundamental groups and is a product near that point.

See more: kitayama-survey-thurston-norm p.5
Convention: a regular value is read topologically, as a point of the circle over a neighbourhood of which the map is a product; the surface is not asked to be properly embedded, which follows; nothing is asked of the space `M`. -/
def IsFibreDualSurface (φ : IntegralFirstCohomology M x₀) (S : Set M) : Prop :=
  CompactSpace ↥S ∧ IsTopologicalManifold 2 ↥S ∧ Nonempty (ROrientation ℤ 2 ↥(boundary 2 ↥S)ᶜ) ∧
    IsDualSurface φ S

end ComparisonTheorems.ThurstonNorm
