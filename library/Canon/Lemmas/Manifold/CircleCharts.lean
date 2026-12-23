import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The charts of the circle

The atlas of the circle consists of the stereographic projections, one from each point, and each
of them misses its pole.

* `Manifold.circle_chart_source_ne_univ`: no chart of the circle is defined on the whole circle.
* `Manifold.circle_trivializationAt_baseSet_ne_univ`: no chart trivialization of the tangent
  bundle of the circle is defined over the whole circle.
-/

open Bundle Set
open scoped Manifold

namespace Manifold

/-- No chart of the atlas of the circle is defined on the whole circle: each is a stereographic
projection, which misses its pole. -/
theorem circle_chart_source_ne_univ :
    ∀ c ∈ atlas (EuclideanSpace ℝ (Fin 1)) Circle, c.source ≠ univ := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  rintro c ⟨v, rfl⟩ h
  have hs : (stereographic' 1 v).source = {v}ᶜ := stereographic'_source v
  have : v ∈ ({v}ᶜ : Set (Metric.sphere (0 : ℂ) 1)) := hs ▸ h ▸ mem_univ v
  exact this rfl

/-- No chart trivialization of the tangent bundle of the circle is defined over the whole
circle. -/
theorem circle_trivializationAt_baseSet_ne_univ (z : Circle) :
    (trivializationAt (EuclideanSpace ℝ (Fin 1))
      (TangentSpace (𝓡 1) : Circle → Type _) z).baseSet ≠ univ := by
  rw [TangentBundle.trivializationAt_baseSet]
  exact circle_chart_source_ne_univ _ (chart_mem_atlas _ z)

end Manifold
