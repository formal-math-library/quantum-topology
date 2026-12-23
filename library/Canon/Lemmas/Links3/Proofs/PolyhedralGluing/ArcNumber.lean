/-
The numbers of the arcs in the regions of a patterned cell complex.
-/
import Canon.Lemmas.Links3.Proofs.PolyhedralGluing.PatternedComplex
import Canon.Lemmas.NormalSurfaces.Knottedness.Noncrossing
import Canon.Published3.PolyhedralGluing.Weight

/-!
# Counting arcs

In the certificate of knottedness disjoint arcs in the regions of a complex are counted by the darts
that they join.  This is the number of arcs from one side of a face to another, for one copy of each
disc of a system of discs.

## Main result

* `Published3.Links.PatternedComplex.arcNumber_eq_arcWeight`
-/

namespace Published3.Links.PatternedComplex

open NormalSurfaces.Knottedness

/-- **The number of arcs from one dart to another.** For the arcs of a system of discs this is the
official number of arcs, every disc being taken once. -/
theorem arcNumber_eq_arcWeight {C : PatternedComplex} (A : (gluing C).DiscSystem)
    (d e : Fin C.size) :
    PatternedComplex.arcNumber (Function.Involutive.toPerm A.arc A.arc_arc) d e =
      A.arcWeight (fun _ => 1) d e :=
  Finset.card_eq_sum_ones _

end Published3.Links.PatternedComplex
