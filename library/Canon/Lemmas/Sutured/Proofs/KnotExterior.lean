/-
Every knot of a closed oriented 3-manifold has one exterior with two meridional sutures.
-/
import Canon.Lemmas.GaugeAnalysis.KnotExterior.Exterior
import Canon.Lemmas.Knot.TubeExistenceCompact
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.KnotExteriors

/-!
# The sutured exterior of a knot

Every knot of a closed oriented 3-manifold has an exterior with two meridional sutures. Every other
one is carried to it by a diffeomorphism of the manifold that fixes the knot.

## Main results

* `Sutured.SuturedManifold.exists_isKnotExterior_unique`
-/

open GaugeAnalysis.KnotExterior FurtherProofs.InstantonKnot
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.SuturedManifold

variable {Z : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z] [T2Space Z] [CompactSpace Z]

/-- **Every knot of a closed oriented 3-manifold has an exterior with two meridional sutures, and
only one** up to a diffeomorphism of the manifold that fixes the knot and carries the sutures to
each other. -/
theorem exists_isKnotExterior_unique (K : Knot.Link (𝓡 3) Z 1) (oZ : Manifold.Orientation (𝓡 3) Z) :
    ∃ (T : Knot.Tube K) (hT : T.PreservesOrientation oZ),
      (meridianSutures T oZ hT).IsKnotExterior K Shell.val oZ ∧
        ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
          [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] (o : Manifold.Orientation (𝓡∂ 3) M)
          (γ : SuturedManifold o) (j : M → Z), γ.IsKnotExterior K j oZ →
            ∃ μ e, IsSuturedDiffeo γ (meridianSutures T oZ hT) μ e ∧
              ∃ Ξ : Z ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Z, oZ.Preserves oZ Ξ ∧ (∀ t, Ξ (K 0 t) = K 0 t) ∧
                ∀ x, (μ x).val = Ξ (j x) := by
  obtain ⟨T, hT⟩ := K.exists_tube_of_compactSpace oZ
  have h := isKnotExterior_meridianSutures (K := K) (T := T) hT
  refine ⟨T, hT, h, fun M _ _ _ _ _ o γ j hγ => ?_⟩
  obtain ⟨μ, e, Ξ, h1, h2, h3, h4, -⟩ := exists_isSuturedDiffeo hγ h
  exact ⟨μ, e, h1, Ξ, h2, h3, h4⟩

end Sutured.SuturedManifold

end
