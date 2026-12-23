/-
Every closed connected oriented three-manifold has a marked Heegaard splitting.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Splitting.FramedPair
import Canon.Lemmas.Manifold.SmallOrientedModel
import Canon.Lemmas.SeibergWitten.HalfClassFibre.Proofs.Splitting

/-!
# Marked splittings of three-manifolds

## Main results

* `FarTopology.SkeinFloer.exists_splittingMarking`: a closed connected oriented three-manifold,
  of any universe, has a marked Heegaard splitting.
-/

open scoped Manifold ContDiff

namespace FarTopology.SkeinFloer

/-- **A marked splitting.** -/
theorem exists_splittingMarking {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) :
    ∃ (g : ℕ) (U₀ U₁ : Set M),
      Manifold3.IsHeegaardSplitting g U₀ U₁ ∧ Nonempty (SplittingMarking g U₀ U₁) := by
  obtain ⟨N, _, _, _, oN, Φ, -⟩ := Manifold.exists_type_zero_diffeomorph o
  let e := Φ.toHomeomorph
  have : T2Space N := e.symm.t2Space
  have : CompactSpace N := e.symm.compactSpace
  have : ConnectedSpace N := e.symm.surjective.connectedSpace e.symm.continuous
  obtain ⟨g, H₁, H₂, h⟩ := SeibergWitten.exists_heegaardSplitting_of_orientation oN
  exact ⟨g, _, _, h.image e, nonempty_splittingMarking (h.image e)⟩

end FarTopology.SkeinFloer
