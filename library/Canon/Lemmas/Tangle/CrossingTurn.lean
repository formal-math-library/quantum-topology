/-
The turn about a crossing of a tangle code.
-/
import Canon.Lemmas.Tangle.Pieces

/-!
# The turn about a crossing of a tangle code

## Main results

* `TangleB.RawPD.sameCycle_rotPerm_inl`
-/

open Equiv

namespace TangleB

namespace RawPD

variable {a b : ℕ} (D : RawPD a b)

/-- The turn about a crossing brings the dart `(c, 0)` to every dart at `c`. -/
theorem sameCycle_rotPerm_inl (c : D.Crossing) (i : ZMod 4) :
    D.rotPerm.SameCycle (Sum.inl (c, 0)) (Sum.inl (c, i)) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, ((n : ℕ) : ZMod 4) = i :=
    ⟨i.val, ZMod.natCast_zmod_val i⟩
  refine ⟨n, ?_⟩
  rw [zpow_natCast]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, ih, rotPerm_apply_inl, Nat.cast_succ]

end RawPD

end TangleB
