/-
Proofs of Thurston's theorems on the seminorm and on its rational unit ball.
-/
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.Subadditive
import Canon.Manifold3.ThurstonNorm.Proofs.SeminormAssembly
import Canon.Manifold3.ThurstonSeminorm.Statements
import Canon.Manifold3.ThurstonSeminorm.Proofs.SeminormExists

/-!
# The Thurston seminorm and its rational unit ball: proofs

The norm is finite and subadditive, so Thurston's argument on integral sublinear functions gives
the seminorm and its polyhedral ball.
-/

open scoped Manifold ContDiff

namespace Manifold3

/-- **The rational polyhedron.**

Route: Thurston's proof of Theorem 2: a seminorm with integral values on a lattice is the largest of
finitely many integral functionals, `Manifold3.exists_finset_thurstonSeminorm` over
`IntegralSublinear.existsUnique_seminorm`, from the finiteness
`Manifold3.thurstonNormOfHom_ne_top_of_compact` and the triangle inequality
`Manifold3.thurstonNormOfHom_mul_le`. -/
theorem thurstonNormBall_rational_polyhedron_proved
    {N : Type} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [CompactSpace N]
    [ConnectedSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]
    (o : Manifold.Orientation (𝓡∂ 3) N) (x₀ : N) :
    ∃ (S : Finset (RealFirstHomology N x₀)) (hS : S.Nonempty),
      (∀ β ∈ S, β ∈ integralLattice N x₀) ∧
      (∀ φ : FundamentalGroup N x₀ →* Multiplicative ℤ, ∃ m : ℕ, thurstonNormOfHom φ = m ∧
        (m : ℝ) = S.sup' hS fun β => |kroneckerPairing (realClass φ) β|) ∧
      ∃ p : Seminorm ℝ (RealFirstCohomology N x₀),
        (∀ v, p v = S.sup' hS fun β => |kroneckerPairing v β|) ∧
        IsThurstonSeminorm p ∧
        (∀ q : Seminorm ℝ (RealFirstCohomology N x₀), IsThurstonSeminorm q → q = p) ∧
        p.closedBall 0 1 = {v | ∀ β ∈ S, |kroneckerPairing v β| ≤ 1} ∧
        Convex ℝ (p.closedBall 0 1) ∧
        (∀ β ∈ S, ∀ φ : FundamentalGroup N x₀ →* Multiplicative ℤ,
          ∃ c : ℤ, kroneckerPairing (realClass φ) β = c) ∧
        dualUnitBall p = convexHull ℝ
          ((S : Set (RealFirstHomology N x₀)) ∪
            (fun β => -β) '' (S : Set (RealFirstHomology N x₀))) ∧
        Set.extremePoints ℝ (dualUnitBall p) ⊆ integralLattice N x₀ :=
  exists_rational_ball_of_subadditive o x₀ (thurstonNormOfHom_mul_le o)

end Manifold3
