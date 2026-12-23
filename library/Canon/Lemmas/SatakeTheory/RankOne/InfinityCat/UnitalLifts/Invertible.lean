import Canon.InfinityCat.OperadAlgebra
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.OperadicNerveMonoidal
import Canon.Lemmas.InfinityCat.SectionConservative

/-!
# Invertible edges between objects of a set with unital lifts

The objects over `{*}` form a contractible space, so every edge between them over the degenerate
edge is invertible.  In a family of coCartesian edges over a fixed arrow invertibility passes from
the sources to the targets.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory)
open InfinityCat.LocalizationExistence (pairEdge homMk_square)

namespace SatakeTheory.RankOne.InfinityCat

open _root_.InfinityCat

variable {C : SSet.{u}} {P : Set (C _⦋0⦌)}

/-- An edge between objects of `P` that is invertible in `C` is invertible among them. -/
theorem isInvertibleEdge_restrict [Quasicategory C]
    {e : (InfinityCat.fullSubcomplex C P : SSet.{u}) _⦋1⦌}
    (he : C.IsInvertibleEdge e.1) : (InfinityCat.fullSubcomplex C P : SSet.{u}).IsInvertibleEdge
    e :=
  (isInvertibleEdge_iff_edge (Edge.mk' e)).1
    (isInvertibleEdge_fullSubcomplex e ((isInvertibleEdge_iff_edge (Edge.mk' e.1)).2 he))

end SatakeTheory.RankOne.InfinityCat
