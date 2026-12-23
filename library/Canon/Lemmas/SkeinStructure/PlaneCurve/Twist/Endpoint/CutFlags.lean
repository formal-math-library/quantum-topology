/-
Flags of subspaces adapted to an operator and a covector.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.GoodPair

/-!
# Flags with a cut

The flags with given dimensions, either invariant under an operator or moved by it one step down,
whose member at the cut is killed by a covector.

## Main definitions

* `SkeinStructure.PlaneCurve.cutFlags`.
-/

open Set Module

noncomputable section

namespace SkeinStructure.PlaneCurve

/-- The flags of dimensions `d`, with members `F i`, such that `a` maps `F i` into `F i`, or into
the earlier member (into `⊥` at the start) if `strict`, and `η` kills `F r`. -/
def cutFlags {ι : Type} (strict : Bool) {m : ℕ} (d : Fin (m + 1) → ℕ) (r : Fin (m + 1))
    (a : End ℂ (ι → ℂ)) (η : Dual ℂ (ι → ℂ)) :
    Set (Submodule ℂ (Fin (m + 1) × ι → ℂ)) :=
  {P | ∃ F : Fin (m + 1) → Submodule ℂ (ι → ℂ), P = tupleSubspace F ∧ Monotone F ∧
    F (Fin.last m) = ⊤ ∧ (∀ i, finrank ℂ (F i) = d i) ∧
    (∀ i, (F i).map a ≤ if strict then ⨆ j : Fin (m + 1), ⨆ _ : j < i, F j else F i) ∧
    F r ≤ LinearMap.ker η}

end SkeinStructure.PlaneCurve

end
