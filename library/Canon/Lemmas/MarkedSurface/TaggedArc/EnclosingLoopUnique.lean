/-
There is one loop around an arc and one of its end points on a triangulated surface.
-/
import Canon.Lemmas.MarkedSurface.TaggedArc.LoopDictionary
import Canon.Lemmas.MarkedSurface.TaggedArc.RealisationUnique

/-!
# The loop around an arc is unique

On a compact connected surface that some arcs cut into ideal triangles, two loops enclosing the
same arc and the same end point are equal.
-/

open Set
open scoped Manifold

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) 1 S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {κ : Type*} {A : κ → Arc (𝓡∂ 2) M}

/-- Two loops enclosing one arc and one of its end points are equal. -/
theorem Realisation.isEnclosingLoop_unique (R : Realisation o A) {l l' a : Arc (𝓡∂ 2) M} {b : S}
    (h : l.IsEnclosingLoop a b) (h' : l'.IsEnclosingLoop a b) : l = l' := by
  classical
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, T, -, -, -⟩ := R.exists_isPositiveLift
  have := T.isFareyAction
  obtain ⟨q, hq, hl⟩ := isLoopAround_of_isEnclosingLoop T h
  obtain ⟨q', hq', hl'⟩ := isLoopAround_of_isEnclosingLoop T h'
  obtain rfl := markedPoint_injective T (hq.trans hq'.symm)
  exact arcOrbit_injective T (hl.unique hl')

end MarkedSurface
