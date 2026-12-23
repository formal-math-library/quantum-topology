import Canon.Other.Proofs.FiniteType.Goussarov.NEquivalence
import Canon.Other.Proofs.Lemmas.FiniteType.Layered.SingularKnot

/-!
# Moves Mₙ keep the invariants of order at most n

Knots joined by moves `Mₙ` and their inverses are `n`-equivalent.

## Main results

* `Canon.isNEquivalent_of_eqvGen_brunnianMove`
-/

noncomputable section

namespace Canon

/-- Knots joined by moves `Mₙ` and their inverses are `n`-equivalent. -/
theorem isNEquivalent_of_eqvGen_brunnianMove {n : ℕ} {K K' : Knot}
    (h : Relation.EqvGen (BrunnianMove n) K.type K'.type) : IsNEquivalent n K K' := by
  intro A _ v hv
  generalize K.type = k, K'.type = k' at h ⊢
  induction h with
  | rel _ _ h => exact BraidWord.apply_eq_of_brunnianMove hv h
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

end Canon
