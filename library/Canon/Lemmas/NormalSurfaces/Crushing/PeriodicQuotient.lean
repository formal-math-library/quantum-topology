/-
Quotients by free periodic maps.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.CoveringBasic
import Mathlib.Data.ZMod.Basic

/-!
# Quotients by free periodic maps

A map of period `p` without shorter periods generates a free action of the cyclic group of order
`p`.  The quotient of a connected compact Hausdorff space by it has a connected covering with that
group, so it has no potentials for the group; in particular no such quotient passes the checks
that precede a crushing step.

## Main results

* `NormalSurfaces.not_hasPotentials_of_periodic`.
-/

open Function

namespace NormalSurfaces

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] [CompactSpace E] [T2Space E]
  [PreconnectedSpace E] [Nonempty E] [T2Space X]

/-- **A Hausdorff quotient by a free map of period `p > 1` has no potentials for the cyclic group
of order `p`.** -/
theorem not_hasPotentials_of_periodic {p : ℕ} [NeZero p] (hp : 1 < p) {T : E → E}
    (hT : Continuous T) (hper : T^[p] = id) (hfree : ∀ k, 0 < k → k < p → ∀ e, T^[k] e ≠ e)
    {q : E → X} (hq : Continuous q) (hsurj : Surjective q)
    (horbit : ∀ a b, q a = q b ↔ ∃ k, T^[k] a = b) :
    ¬ HasPotentials (Multiplicative (ZMod p)) X := by
  have hmod : ∀ k, T^[k % p] = T^[k] := fun k => by
    conv_rhs => rw [← Nat.mod_add_div k p, iterate_add, iterate_mul, hper, iterate_id, comp_id]
  have : Fact (1 < p) := ⟨hp⟩
  let _ : MulAction (Multiplicative (ZMod p)) E :=
    { smul := fun a e => T^[a.toAdd.val] e
      one_smul := fun e => show T^[(0 : ZMod p).val] e = e by simp
      mul_smul := fun a b e => 
        show T^[(a.toAdd + b.toAdd).val] e = T^[a.toAdd.val] (T^[b.toAdd.val] e)
        by rw [ZMod.val_add, hmod, iterate_add_apply] }
  have hsmul : ∀ (a : Multiplicative (ZMod p)) (e : E), a • e = T^[a.toAdd.val] e :=
    fun _ _ => rfl
  have : ContinuousConstSMul (Multiplicative (ZMod p)) E := ⟨fun a => hT.iterate _⟩
  have : IsCancelSMul (Multiplicative (ZMod p)) E :=
    isCancelSMul_iff_eq_one_of_smul_eq.2 fun a e h => by
      by_contra ha
      have h0 : a.toAdd.val ≠ 0 := fun h0 => ha (Multiplicative.toAdd.injective
        (ZMod.val_injective _ (h0.trans ZMod.val_zero.symm)))
      exact hfree _ (Nat.pos_of_ne_zero h0) (ZMod.val_lt _) e h
  have horb : ∀ {e₁ e₂ : E}, q e₁ = q e₂ ↔ e₁ ∈ MulAction.orbit (Multiplicative (ZMod p)) e₂ := by
    intro a b
    rw [eq_comm, horbit]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨Multiplicative.ofAdd (k : ZMod p), by
        show _ • b = a
        rw [hsmul, toAdd_ofAdd, ZMod.val_natCast, hmod, hk]⟩
    · rintro ⟨c, hc⟩
      exact ⟨_, hc⟩
  have : ProperlyDiscontinuousSMul (Multiplicative (ZMod p)) E :=
    have : Finite (Multiplicative (ZMod p)) := Finite.of_equiv _ Multiplicative.ofAdd
    ⟨fun _ _ => Set.toFinite _⟩
  exact not_hasPotentials_of_covering
    ((hq.isClosedMap.isQuotientMap hq hsurj).isQuotientCoveringMap_of_properlyDiscontinuousSMul
      horb)

end NormalSurfaces
