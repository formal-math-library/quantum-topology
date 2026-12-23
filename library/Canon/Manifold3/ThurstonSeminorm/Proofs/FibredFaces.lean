/-
Proof of the theorem on fibred faces of the Thurston norm ball.
-/
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.Subadditive
import Canon.Manifold3.ThurstonNorm.Proofs.FibredCone
import Canon.Manifold3.ThurstonNorm.Proofs.ResolutionCore
import Canon.Manifold3.ThurstonSeminorm.Statements

/-!
# Fibred faces: proof

Over a fibred face the norm is linear, so a class there is, up to multiples, a positive
combination of two classes with additive norms, one of them fibred, and the resolutions of their
double sum are fibres.
-/

open scoped Manifold ContDiff

namespace Manifold3

/-- **Fibred faces of the Thurston norm ball.**

Route: the source cites Thurston's Theorems 2 and 5. Theorem 2, the rational unit ball of a
seminorm, is `Manifold3.exists_rational_ball_of_subadditive`, with the triangle inequality
`Manifold3.thurstonNormOfHom_mul_le`. Theorem 5 has two halves. A fibred class lies over a
top-dimensional face, `Manifold3.fibred_mem_openCone_of_subadditive`, as the norm is linear along
it, `Manifold3.eq_zero_or_exists_add_eq_two_mul_of_forward`; departure: this comes from the Euler
characteristics of fibres, which are norm minimising and add up,
`Manifold3.exists_eulerChar_add_of_forward`, not from the Euler class of the planes tangent to them.
And every class over a fibred face is fibred: Thurston puts a least surface of a class in the cone
transverse to a flow across the fibres. Here a class `φ` over a fibred face is reached from the
fibred `φ₀` by `β = mφ - φ₀` and `α = nφ₀`, whose sum has a forward map,
`Manifold3.isSmoothlyFibred_of_mem_openConeOver`; that all positive combinations of `α` and `β`
fibre is `Manifold3.fibersOverCircle_pow_mul_pow_of_norm_add`: a least sheet
`Manifold3.exists_isMinimalPair` has no piece of positive weight,
`Manifold3.IsMinimalPair.isPieceReduced`, the double sum has no null part, so its lifts retract,
`Manifold3.IsMinimalPair.exists_forall_isRetractOf_doubleSum`, the resolutions retract with it,
`Circle.IsTransversePair.isRetractOf_level_of_one_one`, and a band with retracting ends is a
product, `Manifold3.fibersOverCircle_of_band_cover`. A topologically fibred class is smoothly
fibred, `Manifold3.isSmoothlyFibred_of_fibersOverCircle`. Departures: retractions in the universal
cover replace the isotopy of a norm minimising surface to be transverse to the flow; a manifold
fibring in a class of non-zero norm is irreducible, `Manifold3.isIrreducible_of_homeomorph_prod`, so
neither irreducibility nor toral boundary is assumed. -/
theorem fibredFaces_thurstonNormBall_proved
    {N : Type} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [CompactSpace N]
    [ConnectedSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]
    (o : Manifold.Orientation (𝓡∂ 3) N) (x₀ : N) :
    ∃ p : Seminorm ℝ (RealFirstCohomology N x₀), IsThurstonSeminorm p ∧
      (∀ q : Seminorm ℝ (RealFirstCohomology N x₀), IsThurstonSeminorm q → q = p) ∧
      (∀ F : Set (RealFirstCohomology N x₀), IsFibredFace p F →
        ∀ φ : FundamentalGroup N x₀ →* Multiplicative ℤ,
          realClass φ ∈ Seminorm.openConeOver F → IsSmoothlyFibred φ) ∧
      (p ≠ 0 → ∀ φ : FundamentalGroup N x₀ →* Multiplicative ℤ,
        IsSmoothlyFibred φ ↔ ∃ F : Set (RealFirstCohomology N x₀),
          IsFibredFace p F ∧ realClass φ ∈ Seminorm.openConeOver F) := by
  refine fibredFaces_of_subadditive o x₀ (thurstonNormOfHom_mul_le o) fun p hp F hF φ hφ =>
    isSmoothlyFibred_of_mem_openConeOver x₀ (fun α β f G v hf hG hv htan hfv hGv hfw hGw hα hadd a b
      ha hb => fibersOverCircle_pow_mul_pow_of_norm_add o hf hG hv htan hfv hGv hfw hGw hα hadd
        ha hb) hp hF
        hφ

end Manifold3
