import Canon.Other.Proofs.FiniteType.Goussarov.BrunnianMove
import Canon.Other.Proofs.FiniteType.Goussarov.NEquivalence
import Canon.Other.Proofs.Lemmas.FiniteType.BandCalculus.Fold
import Canon.Other.Proofs.Lemmas.FiniteType.BandCalculus.Trees
import Mathlib.Logic.Relation

/-!
# Proof of the theorem of Goussarov and Habiro
-/

namespace Canon

/-- Two knots take the same values on every Vassiliev invariant of order at most `n` exactly when
moves `Mₙ` and their inverses lead from one to the other.

Route: the source derives the theorem from Theorem 12.6.2, here `GammaEquiv.of_isNEquivalent`,
and an exercise that moves `Mₙ` generate `γₙ₊₁`-equivalence, and proves directly that moves keep
the invariants, here `isNEquivalent_of_eqvGen_brunnianMove`. The exercise is proved on sliced
words: deep commutators of pure braids are removable by boxes of the Brunnian braid, and removing
a box is a move (`isNEquivalent_iff_eqvGen_brunnianMove_of_removable`). Departure: removability is
reduced to the braids of trees by folding (`BraidGroup.mem_of_mem_lowerCentralSeries` with
`SlicedTangle.isFoldClosed_removableBraids`), and these are reached from the Brunnian braid by
doubling the last strand and sliding along patterns
(`SlicedTangle.inclusion_treeWord_mem_removableBraids`). -/
theorem isNEquivalent_iff_brunnianMove_proved (n : ℕ) (K K' : Knot) :
    IsNEquivalent n K K' ↔ Relation.EqvGen (BrunnianMove n) K.type K'.type :=
  isNEquivalent_iff_eqvGen_brunnianMove_of_removable (fun _ _ hg =>
    BraidGroup.mem_of_mem_lowerCentralSeries (SlicedTangle.isFoldClosed_removableBraids n _)
      (fun _ h _ hx => SlicedTangle.inclusion_treeWord_mem_removableBraids h hx) hg) K K'

end Canon
