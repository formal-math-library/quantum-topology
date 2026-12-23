/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TangleSkeleton.Strands
import Canon.Lemmas.Knot.TangleCrossing

/-!
# Vertical strands, and a crossing with a strand on its left

* `Tangle.verticalStrands n`: the strands `s ↦ (k + 1, 0, s)` for `k < n`.
* `Tangle.crossingRightOfStrand`: the strand `s ↦ (1, 0, s)` and, on its right, the strands
  `s ↦ (2 + s, 0, s)` and `s ↦ (3 - s, s (1 - s), s)`, which cross once.
-/

open Set
open scoped ContDiff

namespace Tangle

/-- The vertical strands `s ↦ (k + 1, 0, s)`, for `k < n`. -/
noncomputable def verticalStrands (n : ℕ) : Strands n where
  perm := 1
  x k _ := (k : ℕ) + 1
  y _ _ := 0
  z s := s
  contDiff_x _ := contDiff_const
  contDiff_y _ := contDiff_const
  contDiff_z := contDiff_id
  x_zero _ := rfl
  x_one _ := rfl
  y_zero _ := rfl
  y_one _ := rfl
  z_zero := rfl
  z_one := rfl
  mem k s hs := by
    have hk : ((k : ℕ) : ℝ) < n := by exact_mod_cast k.isLt
    exact ⟨⟨by positivity, by linarith⟩, ⟨by norm_num, by norm_num⟩, hs⟩
  regular _ s _ := Or.inr (Or.inr (by simp))
  injective k l s _ t _ hx _ hz := by
    obtain rfl : s = t := hz
    exact ⟨Fin.ext (Nat.cast_injective (R := ℝ) (by linarith)), rfl⟩

variable (n : ℕ)

/-- The vertical strands lie in the plane of the picture. -/
theorem verticalStrands_flat (p : (TangleSkeleton.permStrands (verticalStrands n).perm).Point) :
    (verticalStrands n).toTangle.toFun p 1 = 0 := by
  obtain ⟨k, s, rfl⟩ := (verticalStrands n).exists_eq_inr p
  rfl

/-- The velocity of a vertical strand is `(0, 0, 1)`. -/
theorem verticalStrands_deriv (k : Fin n) (s : ℝ) :
    deriv ((verticalStrands n).toTangle.arc k) s = !₂[0, 0, 1] := by
  rw [Strands.deriv_toTangle_arc]
  simp [verticalStrands]

/-- The crossing of the strands `s ↦ (2 + s, 0, s)` and `s ↦ (3 - s, s (1 - s), s)` with the
vertical strand `s ↦ (1, 0, s)` on its left; the strand rising to the right is in front. -/
noncomputable def crossingRightOfStrand : Strands 3 where
  perm := Equiv.swap 1 2
  x := ![fun _ => 1, fun s => 2 + s, fun s => 3 - s]
  y := ![fun _ => 0, fun _ => 0, fun s => s * (1 - s)]
  z s := s
  contDiff_x k := by
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;> fun_prop
  contDiff_y k := by
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;> fun_prop
  contDiff_z := contDiff_id
  x_zero k := by fin_cases k <;> norm_num
  x_one k := by fin_cases k <;> simp [Equiv.swap_apply_def] <;> norm_num
  y_zero k := by fin_cases k <;> norm_num
  y_one k := by fin_cases k <;> norm_num
  z_zero := rfl
  z_one := rfl
  mem k s hs := by
    obtain ⟨h0, h1⟩ := hs
    have hq : 0 ≤ s * (1 - s) := (mul_pos h0 (sub_pos.2 h1)).le
    have hq' : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
    refine ⟨?_, ?_, h0, h1⟩ <;> fin_cases k <;> constructor <;> norm_num <;> linarith
  regular _ s _ := Or.inr (Or.inr (by simp))
  injective k l s hs t _ hx hy hz := by
    obtain rfl : s = t := hz
    refine ⟨?_, rfl⟩
    obtain ⟨h0, h1⟩ := hs
    by_contra hne
    fin_cases k <;> fin_cases l <;> simp at hne hx hy <;>
      first
        | linarith
        | (rcases hy with hy | hy <;> linarith)

/-- The velocities of the crossing with a strand on its left. -/
theorem deriv_crossingRightOfStrand (k : Fin 3) (s : ℝ) :
    deriv (crossingRightOfStrand.toTangle.arc k) s =
      !₂[![(0 : ℝ), 1, -1] k, ![(0 : ℝ), 0, 1 - 2 * s] k, 1] := by
  rw [Strands.deriv_toTangle_arc]
  have hq : HasDerivAt (fun s : ℝ => s * (1 - s)) (1 - 2 * s) s :=
    ((hasDerivAt_id' s).mul ((hasDerivAt_id' s).const_sub 1)).congr_deriv (by ring)
  have hz : deriv crossingRightOfStrand.z s = 1 := (hasDerivAt_id' s).deriv
  rw [hz]
  fin_cases k <;> simp [crossingRightOfStrand, hq.deriv]

end Tangle
