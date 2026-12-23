/-
The centres of the strands of a cable, numbered from the other side.
-/
import Canon.Skein.CableCentre
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The strands of a cable from the other side
-/

namespace Skein

/-- Numbered from the other side, the centres of the strands of a cable are the opposite ones. -/
theorem cableCentre_rev {n : ℕ} (k : Fin n) : cableCentre n k.rev = -cableCentre n k := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k.pos.ne'
  rw [cableCentre, cableCentre, Fin.val_rev, Nat.cast_sub k.2]
  push_cast
  field_simp
  ring

end Skein
