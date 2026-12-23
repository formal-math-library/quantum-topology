/-
The invariant form on the weights of `sl₂`.
-/
import Canon.Lemmas.QuantumInvariant.WeightForm
import Canon.Lemmas.Tilting.RankOneMonoidal
import Mathlib.Tactic.Linarith

/-!
# The invariant form on the weights of `sl₂`

The weights of `sl₂` are the integers and the root is `2`.

* `Published3.QuantumGroup.slTwoForm k`: the form with `(m, n) = m n / 2`.
* `Published3.QuantumGroup.twoRho_slTwo`: the root is the sum of the positive roots.
-/

universe u

namespace Published3.QuantumGroup

open _root_.QuantumGroup

variable (k : Type u) [CommRing k] [Invertible (2 : k)]

/-- The form on the weights of `sl₂` for which the root has the square length two. -/
noncomputable def slTwoForm : ℤ →+ ℤ →+ k :=
  AddMonoidHom.mk' (fun m => AddMonoidHom.mk' (fun n => ⅟2 * m * n) fun a b => by push_cast; ring)
    fun a b => AddMonoidHom.ext fun n => by
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply]
      push_cast
      ring

/-- The value of the form at two weights. -/
theorem slTwoForm_apply (m n : ℤ) : slTwoForm k m n = ⅟2 * m * n := rfl

/-- The root of `sl₂` is the sum of its positive roots. -/
theorem twoRho_slTwo : (CartanDatum.rankOne 1 Nat.one_pos).twoRho = Finsupp.single () 1 := by
  have h := (Tilting.isFiniteType_of_unique
    (CartanDatum.rankOne 1 Nat.one_pos)).toWeight_twoRho_apply ()
  ext
  rw [CartanDatum.toWeight, Fintype.sum_unique, Pi.smul_apply, smul_eq_mul] at h
  have h1 : (CartanDatum.rankOne 1 Nat.one_pos).twoRho () * 2 = 2 := h
  rw [Finsupp.single_eq_same]
  linarith

end Published3.QuantumGroup
