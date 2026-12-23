/-
Orientations carried by a diffeomorphism.
-/
import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Manifold.ModelChangeEuclidean

/-!
# Orientations carried by a diffeomorphism

* `Manifold.Orientation.existsUnique_preserves_diffeomorph`: a diffeomorphism of class `C^n`, `n ≥
  1`, carries a given orientation of its source to exactly one orientation of its target.
-/

open scoped Manifold ContDiff Topology
open Module

namespace Manifold

universe u v u' v'

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type v} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' H' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type v'} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- A diffeomorphism of class `C^n`, `n ≥ 1`, carries a given orientation of its source to
exactly one orientation of its target. -/
theorem Orientation.existsUnique_preserves_diffeomorph [FiniteDimensional ℝ E] {n : WithTop ℕ∞}
    (hn : 1 ≤ n) (o : Orientation I M) (Φ : M ≃ₘ^n⟮I, I'⟯ M') :
    ∃! o' : Orientation I' M', o.Preserves o' Φ := by
  refine Orientation.existsUnique_preserves_of_isLocalDiffeomorph hn o Φ.isLocalDiffeomorph
    Φ.surjective fun x y hxy => ⟨id, Φ.injective hxy, Filter.Eventually.of_forall fun _ => rfl,
      mdifferentiableAt_id, o.preservesAt_id x⟩

end Manifold
