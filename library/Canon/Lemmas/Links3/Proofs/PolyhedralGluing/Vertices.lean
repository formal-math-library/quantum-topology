/-
The vertices of patterned cell complexes.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.SplitGraph
import Canon.Lemmas.Links3.Proofs.PolyhedralGluing.PatternedComplex
import Canon.Published3.PolyhedralGluing.Vertex

/-!
# The vertices of patterned cell complexes

The vertices of a patterned cell complex are the vertices of its official gluing of polyhedra.

## Main results

* `Published3.Links.PatternedComplex.vertexEquiv`
* `Published3.Links.PatternedComplex.vertexEquiv_vertexOf`
-/

namespace Published3.Links.PatternedComplex

open NormalSurfaces.Knottedness

variable (C : PatternedComplex)

/-- Two darts start at one vertex of the complex if and only if they do so in the gluing. -/
theorem vertexSetoid_iff (d e : Fin C.size) : C.vertexSetoid d e ↔ (gluing C).startSetoid d e := by
  have h : (fun d e => e = C.rot d ∨ (C.kind d = .glued ∧ e = C.next (C.glue d))) =
      fun d e => e = (gluing C).next ((gluing C).flip d) ∨
        (gluing C).glue d ≠ d ∧ e = (gluing C).next ((gluing C).glue d) :=
    funext₂ fun d e => congrArg₂ Or (congrArg (e = ·) (C.next_flip d).symm)
      (congrArg (· ∧ _) (propext (C.glue_ne_iff d).symm))
  exact iff_of_eq (congrArg (fun r => Relation.EqvGen r d e) h)

/-- **The vertices** of a patterned cell complex are those of the gluing of polyhedra. -/
def vertexEquiv : C.Vertex ≃ (gluing C).Vertex :=
  Quotient.congrRight (vertexSetoid_iff C)

/-- **The vertex at which a dart starts** is the same one. -/
theorem vertexEquiv_vertexOf (d : Fin C.size) :
    vertexEquiv C (C.vertexOf d) = (gluing C).vertexOf d :=
  rfl

end Published3.Links.PatternedComplex
