/-
The two halves of the unit interval, `t ↦ t / 2` and `t ↦ t / 2 + 1 / 2`, and the concatenation
of two paths on them.  Used for the stacking product of relative graphs and by the tests of the
graph algebras.
-/
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Path

open unitInterval

noncomputable section

namespace Skein

/-- The point `t / 2` of the unit interval. -/
def lowerHalf (t : I) : I := Set.projIcc 0 1 zero_le_one ((t : ℝ) / 2)

/-- The point `t / 2 + 1 / 2` of the unit interval. -/
def upperHalf (t : I) : I := Set.projIcc 0 1 zero_le_one ((t : ℝ) / 2 + 1 / 2)

/-- The point `lowerHalf t` of the unit interval is `t / 2`. -/
theorem coe_lowerHalf (t : I) : (lowerHalf t : ℝ) = (t : ℝ) / 2 := by
  rw [lowerHalf, Set.coe_projIcc, min_eq_right (by linarith [t.2.2]),
    max_eq_right (by linarith [t.2.1])]

/-- The point `upperHalf t` of the unit interval is `t / 2 + 1 / 2`. -/
theorem coe_upperHalf (t : I) : (upperHalf t : ℝ) = (t : ℝ) / 2 + 1 / 2 := by
  rw [upperHalf, Set.coe_projIcc, min_eq_right (by linarith [t.2.2]),
    max_eq_right (by linarith [t.2.1])]

/-- The map `lowerHalf` is strictly increasing. -/
theorem strictMono_lowerHalf : StrictMono lowerHalf := fun t t' h ↦ Subtype.coe_lt_coe.1 (by
  rw [coe_lowerHalf, coe_lowerHalf]
  linarith [Subtype.coe_lt_coe.2 h])

/-- The map `upperHalf` is strictly increasing. -/
theorem strictMono_upperHalf : StrictMono upperHalf := fun t t' h ↦ Subtype.coe_lt_coe.1 (by
  rw [coe_upperHalf, coe_upperHalf]
  linarith [Subtype.coe_lt_coe.2 h])

/-- The map `lowerHalf` is continuous. -/
theorem continuous_lowerHalf : Continuous lowerHalf :=
  continuous_projIcc.comp (continuous_subtype_val.div_const 2)

/-- The map `upperHalf` is continuous. -/
theorem continuous_upperHalf : Continuous upperHalf :=
  continuous_projIcc.comp ((continuous_subtype_val.div_const 2).add continuous_const)

/-- The map `lowerHalf` sends `0` to `0`. -/
theorem lowerHalf_zero : lowerHalf 0 = 0 := Subtype.ext (by
  rw [coe_lowerHalf]
  norm_num)

/-- The map `upperHalf` sends `1` to `1`. -/
theorem upperHalf_one : upperHalf 1 = 1 := Subtype.ext (by
  rw [coe_upperHalf]
  norm_num)

/-- The point `lowerHalf 1` is the point `upperHalf 0`. -/
theorem lowerHalf_one : lowerHalf 1 = upperHalf 0 := Subtype.ext (by
  rw [coe_lowerHalf, coe_upperHalf]
  norm_num)

/-- Every point of `[0, 1/2]` is a point `t / 2`. -/
theorem exists_lowerHalf_eq {s : I} (h : (s : ℝ) ≤ 1 / 2) : ∃ t, lowerHalf t = s :=
  ⟨⟨2 * s, by constructor <;> linarith [s.2.1]⟩, Subtype.ext (by
    rw [coe_lowerHalf]
    ring)⟩

/-- Every point of `[1/2, 1]` is a point `t / 2 + 1 / 2`. -/
theorem exists_upperHalf_eq {s : I} (h : 1 / 2 ≤ (s : ℝ)) : ∃ t, upperHalf t = s :=
  ⟨⟨2 * s - 1, by constructor <;> linarith [s.2.2]⟩, Subtype.ext (by
    rw [coe_upperHalf]
    ring)⟩

/-- The two halves of the unit interval meet only in the point `1 / 2`. -/
theorem lowerHalf_eq_upperHalf {t t' : I} (h : lowerHalf t = upperHalf t') : t = 1 ∧ t' = 0 := by
  have h' := congrArg Subtype.val h
  rw [coe_lowerHalf, coe_upperHalf] at h'
  have h1 : (t : ℝ) = 1 := by linarith [t.2.2, t'.2.1]
  have h0 : (t' : ℝ) = 0 := by linarith [t.2.2, t'.2.1]
  exact ⟨Subtype.ext h1, Subtype.ext h0⟩

variable {X : Type*} [TopologicalSpace X]

/-- The first half of a concatenation of paths is the first path. -/
theorem trans_lowerHalf {x y z : X} (γ : Path x y) (γ' : Path y z) (t : I) :
    (γ.trans γ') (lowerHalf t) = γ t := by
  rw [Path.trans_apply, dif_pos (by rw [coe_lowerHalf]; linarith [t.2.2])]
  exact congrArg γ (Subtype.ext (by
    change 2 * (lowerHalf t : ℝ) = t
    rw [coe_lowerHalf]
    ring))

/-- The second half of a concatenation of paths is the second path. -/
theorem trans_upperHalf {x y z : X} (γ : Path x y) (γ' : Path y z) (t : I) :
    (γ.trans γ') (upperHalf t) = γ' t := by
  rw [Path.trans_apply]
  by_cases h : ((upperHalf t : I) : ℝ) ≤ 1 / 2
  · rw [dif_pos h]
    have key : ∀ s : I, (s : ℝ) = 1 → γ s = y := fun s hs ↦ by
      rw [show s = 1 from Subtype.ext hs, γ.target]
    rw [coe_upperHalf] at h
    have h0 : (t : ℝ) ≤ 0 := by linarith
    have ht : t = 0 := Subtype.ext (le_antisymm h0 t.2.1)
    rw [key _ (by
      change 2 * (upperHalf t : ℝ) = 1
      rw [coe_upperHalf]
      linarith [t.2.1]), ht, γ'.source]
  · rw [dif_neg h]
    exact congrArg γ' (Subtype.ext (by
      change 2 * (upperHalf t : ℝ) - 1 = t
      rw [coe_upperHalf]
      ring))

end Skein

end
