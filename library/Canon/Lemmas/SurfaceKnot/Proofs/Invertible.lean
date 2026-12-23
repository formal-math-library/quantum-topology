/-
Invertible surface-knots.
-/
import Canon.Lemmas.SurfaceKnot.SameRange
import Canon.SurfaceKnot.Basic.Proofs.Equivalent

/-!
# Invertible surface-knots

An invertible surface-knot on a connected surface is known, up to equivalence, by its image alone.

## Main results

* `SurfaceKnot.isInvertible_iff_forall_range_eq`
-/

open Set
open scoped Manifold ContDiff

namespace SurfaceKnot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [T2Space M] {K : SurfaceKnot M}

/-- **Invertible surface-knots are those whose orientation does not matter**: on a connected surface
`K` is invertible if and only if all surface-knots with its image are equivalent to it. -/
theorem isInvertible_iff_forall_range_eq [PreconnectedSpace M] :
    K.IsInvertible ↔ ∀ K' : SurfaceKnot M, range K.toFun = range K'.toFun → K.Equivalent K' :=
  ⟨fun h _ hK' => (equivalent_or_reverse_equivalent_of_range_eq hK').elim id h.trans,
    fun h => h K.reverse rfl⟩

end SurfaceKnot
