/-
Hyperbolisation of closed atoroidal 3-manifolds: the proof.
-/
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.Hyperbolisation
import Canon.Manifold3.Geometrisation.Statements
import Canon.Manifold3.Hyperbolisation.Proofs.AtoroidalPiece

/-!
# Geometrisation of closed atoroidal 3-manifolds: the proof
-/

open scoped Manifold ContDiff
open Bundle

universe u

namespace Manifold3

/-- Closed orientable irreducible 3-manifolds with infinite fundamental group and without `ℤ²` in it
are hyperbolic.

Route: Perelman's flow with surgery, then the argument by minimal volume among metrics with
`R ≥ -6`.  `Geometrisation.exists_horizon_solutions` runs the flow, with the canonical
neighbourhoods of `Riemannian.Surgery.exists_eventually_isCanonicalAt`, and
`Geometrisation.exists_supply_of_horizon` turns it into almost geometric metrics of hardly larger
volume.  In `Geometrisation.exists_hyperbolic_of_supply` a thick sequence gives a hyperbolic
metric or less volume (`Geometrisation.exists_hasConstantCurvature_or_volume_lt`), a cusped limit
loses volume (`Geometrisation.exists_metric_of_cusped_limit`), and collapse is excluded by covers
with amenable images and the simplicial volume (`Geometrisation.false_of_collapse`, using
`Additivity.smallBoundaryVolume_eq_tsum_of_isTorusDecomposition` and
`seifert_or_finiteVolume_of_isAtoroidal` for Haken pieces).
Departures: the flow runs on finite horizons in the bubbling-off form, and these covers replace
Perelman's collapsing theorem; `Geometrisation.exists_hyperbolic_of_smallModel` moves the manifold
to the first universe. -/
theorem exists_isComplete_hasConstantCurvature_neg_one_proved {M : Type u} [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (hor : Manifold.IsOrientableB (𝓡 3) M) (hirr : IsIrreducible M) (x : M)
    (hinf : Infinite (FundamentalGroup M x))
    (hab : ¬ ∃ f : Multiplicative (ℤ × ℤ) →* FundamentalGroup M x, Function.Injective f) :
    ∃ g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun p : M => TangentSpace (𝓡 3) p),
      Riemannian.IsComplete g ∧ Riemannian.HasConstantCurvature g (-1) :=
  Geometrisation.exists_isComplete_hasConstantCurvature_of_haken
    seifert_or_finiteVolume_of_isAtoroidal hor hirr x hinf hab

end Manifold3
