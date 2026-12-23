/-
The family of the edges of an ideal triangulation: different edges are different arcs.
-/
import Canon.Lemmas.Surface.IdealTriangulation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The edges of an ideal triangulation as a family of arcs

The arcs of different edges of an ideal triangulation are disjoint and not empty, so the edges
are in bijection with their arcs, and a sum over the finite set of the arcs is a sum over the
edges.

## Main results

* `Surface.IdealTriangulation.injective_edgeSet`: different edges have different arcs.
* `Surface.IdealTriangulation.sum_image_edgeSet`: a sum over the set of the arcs of the edges is
  the sum over the edges.
-/

namespace Surface

namespace IdealTriangulation

variable {S F E : Type*} [TopologicalSpace S] (T : IdealTriangulation S F E)

/-- Different edges of an ideal triangulation are different arcs of the surface. -/
theorem injective_edgeSet : Function.Injective T.edgeSet := by
  intro e e' h
  by_contra hne
  have hd := T.edgeSet_disjoint hne
  rw [h, disjoint_self, Set.bot_eq_empty] at hd
  exact (T.edgeSet_nonempty e').ne_empty hd

/-- A sum over the finite set of the arcs of the edges of an ideal triangulation is the sum over
the edges. -/
theorem sum_image_edgeSet [Fintype E] [DecidableEq (Set S)] {M : Type*} [AddCommMonoid M]
    (g : Set S → M) : ∑ a ∈ Finset.univ.image T.edgeSet, g a = ∑ e, g (T.edgeSet e) :=
  Finset.sum_image fun _ _ _ _ h => T.injective_edgeSet h

end IdealTriangulation

end Surface
