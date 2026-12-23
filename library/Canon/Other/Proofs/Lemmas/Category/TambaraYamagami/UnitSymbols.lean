import Canon.Other.Proofs.Category.FusionSymbols
import Mathlib.Algebra.Field.Basic

/-!
# Consequences of the pentagon equation at the unit

In a system of 6j-symbols over a field a block with a single entry is non-zero, and the symbols
with the unit as first or last argument are equal to one.
-/

universe v u

namespace Canon.FusionSymbols

variable {k : Type v} [Field k] {L : Type u} (S : FusionSymbols k L)

/-- A 6j-symbol that is alone in its row does not vanish. -/
theorem F_ne_zero_of_unique {x y z w p q : L} (hp : p ∈ S.fusion x y) (hw : w ∈ S.fusion p z)
    (hq : q ∈ S.fusion y z) (huniq : ∀ q' ∈ S.fusion y z, w ∈ S.fusion x q' → q' = q) :
    S.F x y z w p q ≠ 0 := by
  intro h
  have hsum := S.sum_F_mul_Finv hp hw hp hw
  rw [Finset.sum_eq_single_of_mem q hq fun q' hq' hne => by
    rw [S.F_eq_zero _ _ _ _ _ _ fun e => hne (huniq q' hq' e.2.2.2), zero_mul], h, zero_mul,
    if_pos rfl] at hsum
  exact zero_ne_one hsum

/-- The symbols with the unit as first argument are one. -/
theorem F_unit_first {y z w : L} (hw : w ∈ S.fusion y z) : S.F S.unit y z w y w = 1 := by
  have hp := S.pentagon S.unit S.unit y z w S.unit y w w
  rw [S.F_unit _ _ _ (by simp [S.unit_fusion]), S.unit_fusion, Finset.sum_singleton,
    S.F_unit _ _ _ (by simp [S.unit_fusion])] at hp
  have h0 : S.F S.unit y z w y w ≠ 0 := S.F_ne_zero_of_unique (by simp [S.unit_fusion]) hw hw
    fun q' _ h => by simpa [S.unit_fusion, eq_comm] using h
  field_simp at hp
  exact hp.symm

/-- The symbols with the unit as last argument are one. -/
theorem F_unit_last {x y w : L} (hw : w ∈ S.fusion x y) : S.F x y S.unit w w y = 1 := by
  have hp := S.pentagon x y S.unit S.unit w w w S.unit y
  rw [S.fusion_unit, Finset.sum_singleton,
    S.F_unit w S.unit w (by simp [S.fusion_unit]),
    S.F_unit y S.unit y (by simp [S.fusion_unit])] at hp
  have h0 : S.F x y S.unit w w y ≠ 0 := S.F_ne_zero_of_unique hw (by simp [S.fusion_unit])
    (by simp [S.fusion_unit]) fun q' h _ => by simpa [S.fusion_unit] using h
  field_simp at hp
  exact hp.symm

end Canon.FusionSymbols
