import Canon.Bridge.Proofs.Hopf.UniversalInvariant
import Canon.Lemmas.SharedLemmasB.Proofs.RibbonElement
import Canon.Lemmas.Links3.Proofs.Diagram.BottomTangle

/-!
# The universal invariant of bottom tangles

`Canon.universalInvariant` reads the beads of a bottom tangle off a path of directed slices,
`Hopf.universalInvariant` off a word of rows of elementary pieces. A word that draws the path gives
the same element of the tensor power, and every bottom tangle diagram is drawn by a word.

## Main results

* `Published3.Links.UniversalInvariant.universalInvariant_eq_of_draws`
* `Published3.Links.UniversalInvariant.exists_draws_and_universalInvariant_eq`
-/

open scoped TensorProduct
open Diagram Diagram.Sliced

namespace Published3.Links.UniversalInvariant

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H} {v : H} {n : ℕ}

/-- **Universal invariants agree.** If the word `w` draws the bottom tangle diagram `T`, the
universal invariant of `T` for a ribbon Hopf algebra is that of the word. -/
theorem universalInvariant_eq_of_draws (hv : Canon.IsRibbonElement R v)
    {T : Canon.BottomTangleDiagram n} {w : List (List Elementary)} (h : Draws w T.diagram) :
    Canon.universalInvariant hv T = Hopf.universalInvariant k R v w n := by
  have hw : IsBottomTangle w n := (isBottomTangle_iff_of_draws h).2 ⟨T, rfl⟩
  obtain rfl : hw.toDiagram = T := by
    have hd := (draws_iff_toDiagram_eq hw).1 h
    obtain ⟨d, hbij, hpair⟩ := T
    subst hd
    rfl
  exact (SharedLemmasB.isRibbonElement_iff.1 hv).universalInvariant_toDiagram hw

/-- Every bottom tangle diagram is drawn by the word of a bottom tangle, and then the two universal
invariants agree. -/
theorem exists_draws_and_universalInvariant_eq (hv : Canon.IsRibbonElement R v)
    (T : Canon.BottomTangleDiagram n) :
    ∃ w : List (List Elementary), IsBottomTangle w n ∧ Draws w T.diagram ∧
      Canon.universalInvariant hv T = Hopf.universalInvariant k R v w n := by
  obtain ⟨w, h⟩ := exists_draws T.diagram
  exact ⟨w, (isBottomTangle_iff_of_draws h).2 ⟨T, rfl⟩, h, universalInvariant_eq_of_draws hv h⟩

end Published3.Links.UniversalInvariant
