/-
A compact oriented manifold has a model in the lowest universe.
-/
import Canon.Lemmas.Manifold.Orientation.HomeomorphPullback
import Canon.Lemmas.Manifold.SmallCompact
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Logic.Small.Basic

/-!
# Small models of compact oriented manifolds

## Main results

* `Manifold.exists_type_zero_diffeomorph`: a compact oriented manifold of any universe is, by an
  orientation preserving diffeomorphism, the image of a manifold of the lowest universe.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- A compact oriented manifold of any universe is the image of a manifold of the lowest universe
under an orientation preserving diffeomorphism: finitely many charts make its point set small. -/
theorem exists_type_zero_diffeomorph {n : ℕ} {M : Type*} [TopologicalSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (o : Orientation (𝓡 n) M) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N)
      (_ : IsManifold (𝓡 n) ∞ N) (oN : Orientation (𝓡 n) N)
      (Φ : N ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M), oN.Preserves o Φ := by
  have := small_of_compactSpace_chartedSpace (EuclideanSpace ℝ (Fin n)) M
  let eq : Shrink.{0} M ≃ M := (equivShrink.{0} M).symm
  let _ : TopologicalSpace (Shrink.{0} M) := TopologicalSpace.induced eq inferInstance
  let e : Shrink.{0} M ≃ₜ M := eq.toHomeomorphOfIsInducing ⟨rfl⟩
  obtain ⟨_, _, oN, Φ, -, hΦ⟩ := e.exists_orientation_pullback o
  exact ⟨_, _, _, ‹_›, oN, Φ, hΦ⟩

end Manifold

end
