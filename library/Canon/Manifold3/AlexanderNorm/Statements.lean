/-
McMullen's theorems comparing the Alexander norm and the Thurston norm.
-/
import Canon.AlgebraicTopology.BettiNumber
import Canon.Analysis.Convex.Polyhedron
import Canon.Manifold.Orientation
import Canon.Manifold3.AlexanderNorm
import Canon.Manifold3.BoundaryTori
import Canon.Manifold3.ThurstonSeminorm
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs

/-!
# The Alexander norm and the Thurston norm: statements

Throughout, `M` is a compact, connected, oriented 3-manifold whose boundary is the union of `k`
tori, empty when `k = 0`.

* `Manifold3.alexanderNorm_le_thurstonSeminorm`: for first Betti number at least two the
  Alexander norm is at most the Thurston norm.
* `Manifold3.alexanderNorm_eq_thurstonSeminorm_of_isFibredFace`: the two agree on the closed cones
  over fibred faces.
* `Manifold3.alexanderNorm_le_thurstonNormOfHom_add`: the bound for first Betti number one.
-/

open scoped Manifold ContDiff

namespace Manifold3

/-- **McMullen's inequality** for first Betti number at least two.  The group `H` of first
homology modulo torsion is free of rank `b₁(M)`, its group ring has unique factorisation, an
Alexander polynomial exists and is unique up to a unit, all representatives give one Alexander
norm, the Thurston norm extends to one seminorm on `H¹(M; ℝ)`, and the Alexander norm is at most
that seminorm.  By `Manifold3.isAlexanderPolynomial_iff_isIdealGCD` the Alexander polynomials are
the greatest common divisors of the first elementary ideal of the homology of the free abelian
covering relative to a fibre.  The first homology of this covering is a finitely generated module
over the group ring of the deck group (`Checks.AlexanderNorm.moduleFinite_homology`), and the units
of this ring are the elements of the group and their negatives (`AddMonoidAlgebra.int_isUnit_iff`).
The seminorm with the integral values is their extension by rays and continuity
(`Checks.ThurstonSeminorm.isThurstonSeminorm_iff_tendsto`).

Catalogue: qt-thm-w-mcmullen-s-inequality-between-the-alexander-and
Convention: orientable is rendered by a given orientation; the Alexander polynomial is the order of the homology of the free abelian cover, the gcd of `E₁` of the relative module giving the same for first Betti number at least two; the continuous extension is the unique seminorm with the integral values.
First proved or stated (we believe): McMullen (2002), The Alexander polynomial of a 3-manifold and the Thurston norm on cohomology. -/
theorem alexanderNorm_le_thurstonSeminorm
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (o : Manifold.Orientation (𝓡∂ 3) M) {k : ℕ} (hbd : Nonempty (BoundaryTori M k)) (x₀ : M)
    (hb : 2 ≤ AlgebraicTopology.bettiNumber 1 M) :
    (Module.Free ℤ (FreeFirstHomology M x₀) ∧ Module.Finite ℤ (FreeFirstHomology M x₀) ∧
      (Module.finrank ℤ (FreeFirstHomology M x₀) : Cardinal) = AlgebraicTopology.bettiNumber 1 M ∧
      UniqueFactorizationMonoid (AddMonoidAlgebra ℤ (FreeFirstHomology M x₀))) ∧
    (∃ Δ, IsAlexanderPolynomial x₀ Δ) ∧
    ∀ Δ, ∀ hΔ : IsAlexanderPolynomial x₀ Δ,
      (∀ Δ', IsAlexanderPolynomial x₀ Δ' ↔ Associated Δ Δ') ∧
      (∀ Δ', ∀ hΔ' : IsAlexanderPolynomial x₀ Δ', alexanderNorm hΔ' = alexanderNorm hΔ) ∧
      ∃ p : Seminorm ℝ (RealFirstCohomology M x₀), IsThurstonSeminorm p ∧
        (∀ q : Seminorm ℝ (RealFirstCohomology M x₀), IsThurstonSeminorm q → q = p) ∧
        ∀ φ : RealFirstCohomology M x₀, alexanderNorm hΔ φ ≤ p φ := sorry

/-- **The Alexander and Thurston norms agree on fibred cones** (McMullen).  For first Betti number
at least two the unit ball of the Thurston seminorm is a convex polyhedron, possibly
non-compact, and on every class `t • ψ` with `t ≥ 0` and `ψ` in a fibred face the Alexander norm
equals the seminorm.  Smooth bundles over the circle and continuous ones with compact surfaces as
fibres induce the same classes (`Manifold3.isSmoothlyFibred_iff_fibersOverCircle`).  The group of
first homology modulo torsion is free of rank `b₁(M)` and its group ring has unique factorisation.
By `Manifold3.isAlexanderPolynomial_iff_isIdealGCD` the Alexander polynomials are the greatest
common divisors of the first elementary ideal of the homology of the free abelian covering relative
to a fibre.  The first homology of this covering is a finitely generated module over the group ring
of the deck group (`Checks.AlexanderNorm.moduleFinite_homology`), and the units of this ring are the
elements of the group and their negatives (`AddMonoidAlgebra.int_isUnit_iff`).

Catalogue: qt-thm-w-mcmullen-alexander-and-thurston-norms-coincide-o
Convention: fibred classes are induced by smooth bundle projections to the circle, the standard meaning for smooth 3-manifolds; the Alexander polynomial is the order of the homology of the free abelian cover, the gcd of `E₁` of the relative module giving the same for first Betti number at least two.
First proved or stated (we believe): McMullen (2002), The Alexander polynomial of a 3-manifold and the Thurston norm on cohomology; Thurston (1986), A norm for the homology of 3-manifolds. -/
theorem alexanderNorm_eq_thurstonSeminorm_of_isFibredFace
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (o : Manifold.Orientation (𝓡∂ 3) M) {k : ℕ} (hbd : Nonempty (BoundaryTori M k)) (x₀ : M)
    (hb : 2 ≤ AlgebraicTopology.bettiNumber 1 M) :
    (Module.Free ℤ (FreeFirstHomology M x₀) ∧ Module.Finite ℤ (FreeFirstHomology M x₀) ∧
      (Module.finrank ℤ (FreeFirstHomology M x₀) : Cardinal) = AlgebraicTopology.bettiNumber 1 M ∧
      UniqueFactorizationMonoid (AddMonoidAlgebra ℤ (FreeFirstHomology M x₀))) ∧
    (∃ Δ, IsAlexanderPolynomial x₀ Δ) ∧
    ∀ Δ, ∀ hΔ : IsAlexanderPolynomial x₀ Δ,
      (∀ Δ', IsAlexanderPolynomial x₀ Δ' ↔ Associated Δ Δ') ∧
      (∀ Δ', ∀ hΔ' : IsAlexanderPolynomial x₀ Δ', alexanderNorm hΔ' = alexanderNorm hΔ) ∧
      ∃ p : Seminorm ℝ (RealFirstCohomology M x₀), IsThurstonSeminorm p ∧
        (∀ q : Seminorm ℝ (RealFirstCohomology M x₀), IsThurstonSeminorm q → q = p) ∧
        IsConvexPolyhedron (p.closedBall 0 1) ∧
        ∀ F : Set (RealFirstCohomology M x₀), IsFibredFace p F →
          ∀ t : ℝ, 0 ≤ t → ∀ ψ ∈ F, alexanderNorm hΔ (t • ψ) = p (t • ψ) := sorry

/-- **McMullen's bound for first Betti number one**: for a generator `φ` of `H¹(M; ℤ)` the
Alexander norm is at most the Thurston norm plus `1 + b₃(M)`, where `b₃(M)` is one for a closed
manifold and zero otherwise.  By `Manifold3.isAlexanderPolynomial_iff_isIdealGCD` the Alexander
polynomials are the greatest common divisors of the first elementary ideal of the homology of the
infinite cyclic covering relative to a fibre.  The first homology of this covering is a finitely
generated module over the group ring of the deck group
(`Checks.AlexanderNorm.moduleFinite_homology`), and the units of this ring are the elements of the
group and their negatives (`AddMonoidAlgebra.int_isUnit_iff`).

Catalogue: qt-thm-w-mcmullen-s-alexander-norm-bound-on-the-thurston
Convention: orientable is rendered by a given orientation; a generator of `H¹(M; ℤ)` is a homomorphism `π₁(M) → ℤ` whose powers give all of them.
First proved or stated (we believe): McMullen (2002), The Alexander polynomial of a 3-manifold and the Thurston norm on cohomology. -/
theorem alexanderNorm_le_thurstonNormOfHom_add
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (o : Manifold.Orientation (𝓡∂ 3) M) {k : ℕ} (hbd : Nonempty (BoundaryTori M k)) (x₀ : M)
    (hb : AlgebraicTopology.bettiNumber 1 M = 1)
    (φ : FundamentalGroup M x₀ →* Multiplicative ℤ) (hφ : Subgroup.zpowers φ = ⊤) :
    (Module.Free ℤ (FreeFirstHomology M x₀) ∧ Module.Finite ℤ (FreeFirstHomology M x₀) ∧
      (Module.finrank ℤ (FreeFirstHomology M x₀) : Cardinal) = AlgebraicTopology.bettiNumber 1 M) ∧
    AlgebraicTopology.bettiNumber 3 M = (if k = 0 then 1 else 0) ∧
    (∃ Δ, IsAlexanderPolynomial x₀ Δ) ∧
    ∀ Δ, ∀ hΔ : IsAlexanderPolynomial x₀ Δ,
      (∀ Δ', IsAlexanderPolynomial x₀ Δ' ↔ Associated Δ Δ') ∧
      (∀ Δ', ∀ hΔ' : IsAlexanderPolynomial x₀ Δ', alexanderNorm hΔ' = alexanderNorm hΔ) ∧
      ∃ m : ℕ, thurstonNormOfHom φ = m ∧
        alexanderNorm hΔ (realClass φ) ≤
          (m : ℝ) + 1 + (AlgebraicTopology.bettiNumber 3 M).toNat := sorry

end Manifold3
