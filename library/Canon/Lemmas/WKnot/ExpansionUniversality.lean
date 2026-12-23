import Canon.Lemmas.WKnot.ExpansionWeight
import Canon.Lemmas.WKnot.FiniteType

/-!
# The expansion of long w-knots is a universal finite type invariant

The exponentials of arrows at the crossings of a diagram, `WKnot.LongGaussDiagram.expansion`,
depend on the long w-knot alone, and their linear extension satisfies the universality condition
of Bar-Natan and Dancso, *Finite type invariants of w-knotted objects I*, Theorem 3.10.

* `WKnot.LongGaussDiagram.existsUnique_isExpansion_expansion`: there is exactly one linear map
  with these values on the long w-knots, and it is an expansion.
-/

namespace WKnot.LongGaussDiagram

/-- The linear map `expansionMap` has the expansion of a diagram as its value on the long w-knot
of the diagram. -/
theorem expansionMap_mk (K : LongGaussDiagram) :
    expansionMap (Finsupp.single (LongWKnot.mk K) 1) = LongGaussDiagram.expansion K :=
  ArrowSpace.Completion.ext fun m => Subtype.ext
    ((expansionMap_single_mk K m).trans (K.coe_expansion_apply m).symm)

/-- **The exponentials of arrows at the crossings are a universal finite type invariant**: there is
exactly one linear map on the formal span of long w-knots whose value on the long w-knot of every
diagram is the expansion of the diagram, and this map is an expansion. So on a singular diagram
with `m` semi-virtual crossings it has no terms of degree less than `m`, and its term of degree `m`
is the underlying arrow diagram. -/
theorem existsUnique_isExpansion_expansion :
    ∃! Z : (LongWKnot →₀ ℚ) →ₗ[ℚ] ArrowSpace.Completion, IsExpansion Z ∧
      ∀ K : LongGaussDiagram,
        Z (Finsupp.single (LongWKnot.mk K) 1) = LongGaussDiagram.expansion K := by
  refine ⟨expansionMap, ⟨isExpansion_expansionMap, expansionMap_mk⟩, fun Z hZ => ?_⟩
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  induction x using Quot.ind with
  | _ K => exact (hZ.2 K).trans (expansionMap_mk K).symm

end WKnot.LongGaussDiagram
