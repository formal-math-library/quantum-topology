/-
The topological classification of closed surfaces.
-/
import Canon.Lemmas.Surface.ClosedSurfaceGluing
import Canon.Lemmas.Surface.ClosedTypes.FoldedSphere
import Canon.Lemmas.Surface.ClosedTypes.Reduction

/-!
# The classification of closed surfaces

A compact connected Hausdorff space charted over the plane is a closed orientable surface or a
sphere with crosscaps: it is the image of a compact orientable surface with glued boundary
circles, a tube is a handle or two crosscaps, and next to a crosscap a handle is two crosscaps.
By `Surface.closedType_unique` the type is unique.

* `Surface.exists_closedType`: the classification.
-/

namespace Surface

/-- **Classification of closed surfaces.**  A compact connected Hausdorff space charted over the
plane is orientable of some genus (`b = true`) or non-orientable of some genus (`b = false`). -/
theorem exists_closedType (X : Type*) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ConnectedSpace X] [ChartedSpace ℂ X] :
    ∃ (b : Bool) (g : ℕ), if b then IsOfType X g 0 0 else IsNonorientableOfGenus X g := by
  obtain ⟨g, a, b, h⟩ := exists_isClosedGluing_of_chartedSpace (X := X)
  obtain ⟨g', hg⟩ | ⟨k, hk, hk'⟩ := h.exists_isOfType_or_folds
  · exact ⟨true, g', by simpa using hg⟩
  · exact ⟨false, k, by simpa using hk'.isNonorientableOfGenus hk⟩

end Surface
