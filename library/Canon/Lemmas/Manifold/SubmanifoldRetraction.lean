/-
Retractions onto compact submanifolds.
-/
import Canon.Lemmas.Manifold.SmoothRetraction
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# A neighbourhood retracts smoothly onto a compact submanifold

A compact manifold without boundary placed by an injective immersion in a compact manifold, which
may have a boundary, is a smooth retract of an open set around it: embed the ambient manifold in
a Euclidean space and take a retraction there.

## Main results

* `Manifold.exists_retraction_of_injective_immersion`
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- **Retraction onto a submanifold.**  For an injective immersion `e` of a nonempty compact
manifold without boundary into a compact manifold there are an open set around the image and a
smooth map on it which is left inverse to `e`. -/
theorem exists_retraction_of_injective_immersion {k : ℕ} {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) Y] [IsManifold (𝓡 k) ∞ Y] [CompactSpace Y]
    [T2Space Y] [Nonempty Y] {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
    [T2Space M] {e : Y → M} (he : ContMDiff (𝓡 k) I ∞ e) (hinj : Injective e)
    (hd : ∀ y, Injective (mfderiv (𝓡 k) I e y)) :
    ∃ (U : Set M) (p : M → Y), IsOpen U ∧ range e ⊆ U ∧ ContMDiffOn I (𝓡 k) ∞ p U ∧
      ∀ y, p (e y) = y := by
  obtain ⟨N, ι, hι, hemb, hdι⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  have hcomp : ∀ y, mfderiv (𝓡 k) (𝓡 N) (ι ∘ e) y =
      (mfderiv I (𝓡 N) ι (e y)).comp (mfderiv (𝓡 k) I e y) := fun y =>
    mfderiv_comp y (hι.mdifferentiableAt (by simp)) (he.mdifferentiableAt (by simp))
  obtain ⟨U, r, hU, hr, hmem, hinv⟩ := exists_smooth_retraction_of_embedding (hι.comp he)
    (hemb.injective.comp hinj) fun y => by
      rw [hcomp]
      exact (hdι (e y)).comp (hd y)
  exact ⟨ι ⁻¹' U, r ∘ ι, hU.preimage hι.continuous, by rintro _ ⟨y, rfl⟩; exact hmem y,
    hr.comp hι.contMDiffOn subset_rfl, hinv⟩

end Manifold
