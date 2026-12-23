import Canon.Lemmas.MainEquivalence.Commutators.Proofs.JoinedCrystals
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Diagram.SignSteps

/-!
# Two steps with their own labels at two images of a point

Two colours with one label each are joined at different labels.  Each of them has one step, and the
two labels are placed at two images of a point of a curve, which may meet.

## Main definitions

* `SatakeTheory.MainEquivalence.labelledJoinAt`: the steps of the join.
-/

noncomputable section

universe u w

open CategoryTheory

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {K R : CommAlgCat.{u} k} {c : K} {τ : Fin 2 → (K ⟶ R)}

/-- Two steps joined at two images of a point, in a given order. -/
def labelledJoinAt (hτ : SpacedSteps.IsPair c τ) (o : Equiv.Perm (Fin 2)) :
    SpacedSteps.{u, w} c where
  operation := labelledJoin o
  algebra := R
  place := τ
  isUnit_sub _ _ h := (h trivial).elim
  sub_mem := hτ
  multiplicity (b : Fin 2) (j : Fin 2) := if b = j then 1 else 0
  reaches (b : Fin 2) (j : Fin 2) h := by
    obtain rfl : b = j := by by_contra hb; exact h (if_neg hb)
    match b with
    | 0 => exact ⟨rfl, 0, rfl⟩
    | 1 => exact ⟨rfl, 0, rfl⟩

end SatakeTheory.MainEquivalence

end
