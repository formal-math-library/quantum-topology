/-
The elements up to sign of the Floer homology over the integers are those of the group of one pair.
-/
import Canon.Lemmas.StatementNotions.SignedFloerLimit.Proofs.MoveLoops

/-!
# The group of one pair, up to sign

`StatementNotions.SignedFloerLimit X s` is made from the Floer groups over the integers of all pairs
with all systems of orientations, by the moves between them.  It is the group of any one pair modulo
signs, when the system of this pair is canonical or moves join it to a canonical one: each element
is represented there, and two elements are the same exactly when they are equal or opposite.  For
composites of moves from such a pair to itself are the identity or its negative.

## Main results

* `StatementNotions.SignedFloerLimit.surjective_of_of_mem_reached`,
  `StatementNotions.SignedFloerLimit.of_eq_of_iff_of_mem_reached`: the limit is the group of one pair
  modulo signs.
* `StatementNotions.SignedFloerLimit.eq_refl_or_eq_neg_of_mem_reached`: composites of moves are unique
  up to sign.
-/

open FloerAnalysis
open scoped Polynomial

namespace StatementNotions.SignedFloerLimit

variable {X : BasedThreeManifold} {s : X.SpinClass} {n : FloerVertex X .hat s}
  {o : n.diagram.Orientations}
  (h : ⟨n, o⟩ ∈ reached
    (A := fun p : (n : FloerVertex X .hat s) × n.diagram.Orientations => integralGroup p.1 p.2)
    (fun p q => IsSignedStepMap p.1 q.1 p.2 q.2) {p | p.1.diagram.IsCanonicalOrientation p.2 s})
include h

/-- **The group of one pair has all elements up to sign** of the Floer homology over the integers:
let `n` be a Heegaard pair with a system of orientations `o` to which moves lead from a canonical
one.  Every element is then represented by an element of its group. -/
theorem surjective_of_of_mem_reached : Function.Surjective (of n o) :=
  surjective_of_hasAbsoluteClass hasAbsoluteClass h

/-- **Only the sign is forgotten**: two elements of the group of such a pair are the same exactly
when they are equal or opposite. -/
theorem of_eq_of_iff_of_mem_reached {x y : integralGroup n o} :
    of n o x = of n o y ↔ y = x ∨ y = -x :=
  of_eq_of_iff_of_hasAbsoluteClass hasAbsoluteClass h

/-- **Composites of moves are unique up to sign**: from such a pair to itself each is the identity
or its negative. -/
theorem eq_refl_or_eq_neg_of_mem_reached {F : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n o}
    (hF : IsComposite
      (A := fun p : (n : FloerVertex X .hat s) × n.diagram.Orientations => integralGroup p.1 p.2)
      (fun p q => IsSignedStepMap p.1 q.1 p.2 q.2) ⟨n, o⟩ ⟨n, o⟩ F) :
    F = .refl _ _ ∨ F = .neg _ :=
  hF.eq_refl_or_eq_neg_of_hasAbsoluteClass hasAbsoluteClass h

end StatementNotions.SignedFloerLimit
