/-
The universal invariant of bottom tangles for the quantum group over series in a square root.
-/
import Canon.Bridge.Proofs.QuantumGroup.Formal.RMatrix
import Canon.Bridge.Proofs.QuantumGroup.Formal.TangleInvariant
import Canon.Lemmas.Links3.Proofs.Diagram.BottomTangle
import Canon.QuantumGroup.UhSqrtInvariant

/-!
# The universal invariant of bottom tangles over `√h`

`Canon.FormalQuantumGroup.rootUniversalInvariant` is the universal invariant of a bottom tangle
diagram in a completed tensor power that is presented by series over a free algebra.
`QuantumGroup.UhSqrt.universalInvariant` is that of a word of rows of elementary pieces, in the
completion of the tensor power of `U_√h`.  For a Cartan datum with simple Lie algebra the two powers
are isomorphic, and the invariants of a diagram and of a word that draws it correspond.

## Main results

* `Published3.Links.RootUniversalInvariant.power_universalInvariant`: the two invariants agree.
* `Published3.Links.RootUniversalInvariant.exists_power_universalInvariant_eq`: every diagram is
  drawn by a word.
-/

namespace Published3.Links.RootUniversalInvariant

open Canon.FormalQuantumGroup Bridge.UhFormal Diagram.Sliced

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]
  {C : QuantumGroup.CartanDatum I} (hC : C.IsFiniteType) (w : {w : List I // C.IsLongestWord w})
  (h : IsStandardData C.toOther (scaling k C) w) {n : ℕ}

/-- **The universal invariants agree.**  Under the isomorphism `Bridge.UhFormal.power` of the two
completed tensor powers, the universal invariant of a word that draws the diagram `T` is that of
`T`. -/
theorem power_universalInvariant {T : Canon.BottomTangleDiagram n}
    {d : List (List Diagram.Elementary)} (hd : Draws d T.diagram) :
    power k C n (QuantumGroup.UhSqrt.universalInvariant k C hC w d n) =
      Canon.FormalQuantumGroup.rootUniversalInvariant C.toOther (scaling k C) w h T := by
  have hT : IsBottomTangle d n := (isBottomTangle_iff_of_draws hd).2 ⟨T, rfl⟩
  obtain rfl : hT.toDiagram = T := by
    have h := (draws_iff_toDiagram_eq hT).1 hd
    obtain ⟨D, hbij, hpair⟩ := T
    subst h
    rfl
  exact power_bottomTangleInvariant_rootK h (square_rMatrixOp hC h) w.2 hT

/-- Every bottom tangle diagram is drawn by a word, whose universal invariant then corresponds to
that of the diagram. -/
theorem exists_power_universalInvariant_eq (T : Canon.BottomTangleDiagram n) :
    ∃ d : List (List Diagram.Elementary), IsBottomTangle d n ∧ Draws d T.diagram ∧
      power k C n (QuantumGroup.UhSqrt.universalInvariant k C hC w d n) =
        Canon.FormalQuantumGroup.rootUniversalInvariant C.toOther (scaling k C) w h T := by
  obtain ⟨d, hd⟩ := exists_draws T.diagram
  exact ⟨d, (isBottomTangle_iff_of_draws hd).2 ⟨T, rfl⟩, hd, power_universalInvariant hC w h hd⟩

end Published3.Links.RootUniversalInvariant
