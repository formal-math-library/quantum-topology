import Canon.Lemmas.Links3.Proofs.PolyhedralGluing.PatternedComplex
import Canon.Lemmas.NormalSurfaces.Knottedness.Cut

/-!
# Patterns in a patterned cell complex are surfaces in a gluing of polyhedra

The certificate of knottedness describes a surface in a patterned cell complex by a pattern: its
points on the edges and its arcs in the regions.  These are the crossings and the arcs of an
official surface in the gluing of polyhedra.

## Main definition

* `Published3.Links.PatternedComplex.surface P`: the pattern `P` as an official surface.
-/

namespace Published3.Links.PatternedComplex

open NormalSurfaces.Knottedness NormalSurfaces.Knottedness.PatternedComplex PolyhedralGluing

variable {C : PatternedComplex} (P : C.Pattern)

/-- A point seen from the other region at the edge is the reversed crossing. -/
theorem reverse_flip (p : Point P.count) :
    Crossing.reverse C.flip P.count_flip p = P.flipPoint p :=
  Point.ext_val (P.fst_flipPoint p).symm <| by
    have h : (p.2.rev : ℕ) = P.count p.1 - (p.2 + 1) := Fin.val_rev _
    rw [P.val_flipPoint]
    exact h.trans (by omega)

/-- A point seen from the glued region is the reversed crossing. -/
theorem reverse_glue {p : Point P.count} (hp : C.kind p.1 = .glued) :
    Crossing.reverse C.glue P.count_glue p = P.gluePoint p :=
  Point.ext_val (P.fst_gluePoint p).symm <| by
    have h : (p.2.rev : ℕ) = P.count p.1 - (p.2 + 1) := Fin.val_rev _
    rw [P.val_gluePoint hp]
    exact h.trans (by omega)

/-- The surface in the gluing of polyhedra given by a pattern of points and arcs. -/
def surface : (gluing C).Surface where
  count := P.count
  arc := P.arc
  count_flip := P.count_flip
  arc_arc := P.arc_arc
  arc_ne := P.arc_ne
  sameCycle_arc := P.sameRegion_arc
  passes_arc := P.between_arc
  count_glue := P.count_glue
  arc_glue p h := by
    have hp : C.kind p.1 = .glued := (C.glue_ne_iff _).1 h
    exact (congrArg P.arc (reverse_glue P hp)).trans <| (P.arc_gluePoint p).trans
      (reverse_glue P ((P.kind_arc p).trans hp)).symm

end Published3.Links.PatternedComplex
