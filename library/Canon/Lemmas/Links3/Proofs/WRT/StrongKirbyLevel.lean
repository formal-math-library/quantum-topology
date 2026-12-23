/-
Two definitions of the levels of the invariant of a simple Lie algebra.
-/
import Canon.Bridge.Proofs.QuantumLie.WRTRootOfLevel
import Canon.Lemmas.SharedLemmasB.Proofs.CartanDatum

/-!
# Two definitions of the levels of the invariant of a simple Lie algebra

The Witten–Reshetikhin–Turaev invariant of a simple Lie algebra is defined at the roots of unity at
which the colour `Ω(ζ)` is a strong Kirby colour.  Some proofs evaluate the link invariants on
diagrams of framed links in space, with modules of Lusztig's form; the official levels are defined
through closures of braid words and modules of the generic quantum group.

## Main results

* `Published3.Links.StrongKirbyLevel.isWRTRoot_toOther_iff`: the levels are the same.
-/

namespace Published3.Links.StrongKirbyLevel

/-- **The levels of the invariant.**  For every Cartan datum the roots of unity at which the proofs
define the invariant are the official strong Kirby levels. -/
theorem isWRTRoot_toOther_iff {I : Type*} [Fintype I] [DecidableEq I]
    (C : QuantumGroup.CartanDatum I) (ζ : ℂˣ) :
    C.toOther.IsWRTRoot ζ ↔ WRT.Lie.IsStrongKirbyLevel C (ζ : ℂ) :=
  ⟨fun h => WRT.Lie.isStrongKirbyLevel_of_isWRTRoot
    ((SharedLemmasB.isSimple_iff_toOther C).2 ⟨h.2.2.1, h.2.2.exists_d_eq_one⟩) h,
    WRT.Lie.IsStrongKirbyLevel.isWRTRoot⟩

end Published3.Links.StrongKirbyLevel
