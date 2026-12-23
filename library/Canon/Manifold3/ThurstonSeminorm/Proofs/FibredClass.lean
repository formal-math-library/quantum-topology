/-
Proof of Thurston's theorem that fibred classes lie over top-dimensional faces.
-/
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.Subadditive
import Canon.Manifold3.ThurstonNorm.Proofs.FibredFace
import Canon.Manifold3.ThurstonSeminorm.Statements

/-!
# Fibred classes lie over top-dimensional faces: proof

The classes near a fibred class have maps forward along the same field, and on them the norm is
additive, so it is linear near the class.
-/

open scoped Manifold ContDiff

namespace Manifold3

/-- **Fibred classes lie over top-dimensional faces.**

Route: Thurston's proof of Theorem 3. A fibre minimises the complexity in its class:
`Manifold3.exists_hasEulerChar_fibre`, from the lower bound by covering degree
`Topology.CircleBundle.mul_chiMinusOfType_le_of_isDualSurface` (in place of incompressibility and
uniqueness of fibres); classes near a fibred one fibre transverse to the same field:
`Manifold3.eventually_exists_forward_pow_mul` (forward maps to the circle in place of Tischler's
closed forms); linearity there: `Manifold3.exists_eulerChar_add_of_forward`, the fibre of a sum is
the double sum of two fibres, so Euler characteristics add (departure: no Euler class of the plane
field); linearity in every lattice direction gives the face:
`Seminorm.eq_zero_or_exists_mem_openConeOver`, with the triangle inequality
`Manifold3.thurstonNormOfHom_mul_le`. Departure: the manifold may be reducible with any boundary,
a fibre with sphere or disc components forcing the seminorm to vanish. -/
theorem fibred_mem_openCone_topDimensionalFace_proved
    {N : Type} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [CompactSpace N]
    [ConnectedSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]
    (o : Manifold.Orientation (𝓡∂ 3) N) (x₀ : N) :
    ∃ p : Seminorm ℝ (RealFirstCohomology N x₀), IsThurstonSeminorm p ∧
      (∀ q : Seminorm ℝ (RealFirstCohomology N x₀), IsThurstonSeminorm q → q = p) ∧
      Convex ℝ (p.closedBall 0 1) ∧
      @IsClosed _ (moduleTopology ℝ (RealFirstCohomology N x₀)) (p.closedBall 0 1) ∧
      ∀ φ : FundamentalGroup N x₀ →* Multiplicative ℤ, IsSmoothlyFibred φ →
        p = 0 ∨ ∃ F : Set (RealFirstCohomology N x₀),
          p.IsTopDimensionalFace F ∧ realClass φ ∈ Seminorm.openConeOver F :=
  fibred_mem_openCone_of_subadditive o x₀ (thurstonNormOfHom_mul_le o)

end Manifold3
