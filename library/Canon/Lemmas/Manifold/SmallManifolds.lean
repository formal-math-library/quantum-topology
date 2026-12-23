import Canon.Geometry.Manifold.StructuredManifold.Site
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Every smooth manifold is carried by a set of real numbers

The points of a Hausdorff and second countable space can be coded by real numbers.  So asking that
the points of a manifold be real numbers loses no manifold, up to diffeomorphism.

## Main results

* `SmallSmoothManifoldCat.exists_injective_real`: the coding.
* `SmallSmoothManifoldCat.exists_diffeomorph`: the manifold of real numbers.
-/

open scoped Manifold ContDiff

namespace SmallSmoothManifoldCat

/-- The points of a second countable `T₀` space can be coded by real numbers. -/
theorem exists_injective_real (M : Type*) [TopologicalSpace M] [T0Space M]
    [SecondCountableTopology M] : ∃ c : M → ℝ, Function.Injective c := by
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  obtain ⟨f, -, hf⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated M
  obtain ⟨e⟩ : Nonempty ((ℕ → Bool) ≃ ℝ) := Cardinal.eq.1 (by simp [Cardinal.mk_real])
  exact ⟨e ∘ f, e.injective.comp hf⟩

/-- **Every smooth manifold is diffeomorphic to one whose points are real numbers.** -/
theorem exists_diffeomorph {n : ℕ} (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M]
    [SecondCountableTopology M] :
    ∃ N : SmallSmoothManifoldCat, N.dim = n ∧ Nonempty (Diffeomorph (𝓡 N.dim) (𝓡 n) N M ∞) := by
  obtain ⟨c, hc⟩ := exists_injective_real M
  exact ⟨Sanity.ofEmbedding (𝓡 n) n (.refl ℝ _) c hc, rfl, ⟨Sanity.ofEmbedding.diffeo _ _ _ _ _⟩⟩

end SmallSmoothManifoldCat
