/-
The set that a decomposing surface covers.
-/
import Canon.Sutured.DecomposingSurface

/-!
# The carrier of a decomposing surface

A decomposing surface covers the zero section of its product neighbourhood, a closed set of the
manifold.

## Main results

* `Sutured.DecomposingSurface.carrier_eq_range`
* `Sutured.DecomposingSurface.isClosed_carrier`
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace Sutured.DecomposingSurface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} (S : DecomposingSurface γ)

/-- The surface in the manifold. -/
theorem carrier_eq_range : S.carrier = range fun x => S.tube (x, 0) := by
  ext y
  constructor
  · rintro ⟨⟨x, t⟩, (rfl : t = 0), rfl⟩
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨(x, 0), rfl, rfl⟩

/-- The surface is a closed set. -/
theorem isClosed_carrier : IsClosed S.carrier := by
  rw [carrier_eq_range]
  exact (isCompact_range (S.isDecomposingTube.1.continuous.comp
    (continuous_id.prodMk continuous_const))).isClosed

end Sutured.DecomposingSurface
