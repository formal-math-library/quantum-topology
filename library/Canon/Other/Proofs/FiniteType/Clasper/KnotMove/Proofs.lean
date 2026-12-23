import Canon.Other.Proofs.Braid.Closure
import Canon.Other.Proofs.FiniteType.Clasper.KnotMove
import Canon.Other.Proofs.FiniteType.Goussarov.NEquivalence
import Canon.Other.Proofs.FiniteType.Goussarov.BrunnianMove.Proofs
import Canon.Other.Proofs.Lemmas.FiniteType.BraidClosure.Equivalence
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.BrunnianSimpleMove
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.CkMoveVassiliev
import Mathlib.GroupTheory.Nilpotent

/-!
# Vassiliev equivalence of knots, pure braid commutators and claspers: proofs
-/

namespace Canon

open BraidGroup

/-- For knots, having the same invariants of order at most `k`, being joined by commutator moves
of depth `k + 1` of braid closures and being joined by simple `C_{k+1}`-moves are equivalent.

Route: the invariants and the braid commutators are compared by
`isNEquivalent_iff_reflTransGen_braidCommutator`: the class of a knot up to commutator moves is
itself an invariant of order at most `k`. A simple move keeps the invariants by
`isNEquivalent_of_reflTransGen`. Departure: instead of clasper calculus, equivalent knots are
joined by moves `Mₖ` by `isNEquivalent_iff_brunnianMove_proved`, and a move `Mₖ` is surgery on a
simple tree of degree `k + 1` in both directions by `BrunnianMove.isSimpleCkMove`, by growing the
tree leaf by leaf in a standard position. -/
theorem isNEquivalent_iff_braidCommutator_iff_simpleCkMove_proved (k : ℕ) (K K' : Knot) :
    [IsNEquivalent k K K',
      Relation.ReflTransGen
        (fun k₁ k₂ : KnotType => ∃ (K₁ K₂ : Knot) (n : ℕ) (β : BraidGroup n)
          (c : pureBraidGroup n), K₁.type = k₁ ∧ K₂.type = k₂ ∧ 1 ≤ n ∧
            c ∈ (⊤ : Subgroup (pureBraidGroup n)).lowerCentralSeries k ∧
            ((IsClosure β K₁.1 ∧ IsClosure (β * (c : BraidGroup n)) K₂.1) ∨
              (IsClosure β K₂.1 ∧ IsClosure (β * (c : BraidGroup n)) K₁.1)))
        K.type K'.type,
      Relation.ReflTransGen (IsSimpleCkMove (k + 1)) K.type K'.type].TFAE := by
  tfae_have 1 ↔ 2 := isNEquivalent_iff_reflTransGen_braidCommutator
  tfae_have 1 → 3 := fun h => (reflTransGen_isSimpleCkMove_of_eqvGen
    ((isNEquivalent_iff_brunnianMove_proved k K K').1 h)).1
  tfae_have 3 → 1 := isNEquivalent_of_reflTransGen
  tfae_finish

end Canon
