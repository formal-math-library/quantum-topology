/-
Geometrisation of closed manifolds from the hyperbolisation of Haken manifolds.
-/
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.AlmostGeometricSupply
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.ClosedTrichotomy

/-!
# Closed manifolds from the hyperbolisation of Haken manifolds

The flow with surgery supplies the almost geometric metrics, so what is left of the trichotomy of
closed manifolds is the hyperbolisation of Haken manifolds bounded by tori.

## Main results

* `Geometrisation.hyperbolic_or_seifertFibration_or_torus_of_haken`: the trichotomy, the input
  of torus decompositions.
-/

open Bundle Set MeasureTheory Function Topology
open scoped Manifold ContDiff
open Manifold3 (IsIrreducible IsPi1Injective SeifertFibration)

noncomputable section

namespace Geometrisation

/-- **The trichotomy of closed manifolds**, from the hyperbolisation of Haken manifolds bounded
by tori: with infinite fundamental group a closed orientable irreducible 3-manifold is
hyperbolic, is Seifert fibred or has a two-sided torus injective on fundamental groups. -/
theorem hyperbolic_or_seifertFibration_or_torus_of_haken
    (hhyp : ∀ (P : Type) [TopologicalSpace P],
      NormalSurfaces.TorusUniqueness.IsToralPiece P → Manifold3.IsOrientableManifold P →
      Manifold3.IsAtoroidal P → Nonempty (Manifold3.SeifertFibration P) ∨
        ∃ S : Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3 P)ᶜ, S.volume ≠ ⊤)
    {N : Type} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [CompactSpace N]
    [ConnectedSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (hor : Manifold.IsOrientableB (𝓡 3) N) (hirr : IsIrreducible N) (x : N)
    (hinf : Infinite (FundamentalGroup N x)) :
    (∃ g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun p : N => TangentSpace (𝓡 3) p),
      Riemannian.IsComplete g ∧ Riemannian.HasConstantCurvature g (-1)) ∨
    Nonempty (SeifertFibration N) ∨
    ∃ c : (Circle × Circle) × ℝ → N, IsOpenEmbedding c ∧
      IsPi1Injective (range fun p => c (p, 0)) :=
  hyperbolic_or_seifertFibration_or_torus_of_supply
    (fun _ _ _ _ _ _ _ _ _ hor' hirr' y hinf' =>
      exists_almostGeometric_supply hor' hirr' y hinf')
    hhyp hor hirr x hinf

end Geometrisation

end
