/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TangleSkeleton.Strands

/-!
# A strand with a horizontal inflection in its picture

`Tangle.inflectedStrand` is the strand `s ↦ (1 + (2 s - 1) s (1 - s), 0, 1/2 + 4 (s - 1/2)³)`. Its
picture is the graph of a continuous function of the height, which is not differentiable at
height `1/2`: a homeomorphism of the plane keeping each horizontal line straightens it, a
diffeomorphism cannot.

## Main results

* `Tangle.inflectedStrand_deriv_half`: the velocity `(1/2, 0, 0)` at the middle.
* `Tangle.exists_continuous_straightening`: the homeomorphism.
-/

open Function Set
open scoped ContDiff

noncomputable section

namespace Tangle

/-- The strand with a horizontal inflection. -/
def inflectedStrand : Strands 1 where
  perm := 1
  x _ s := 1 + (2 * s - 1) * (s * (1 - s))
  y _ _ := 0
  z s := 1 / 2 + 4 * (s - 1 / 2) ^ 3
  contDiff_x _ := by fun_prop
  contDiff_y _ := contDiff_const
  contDiff_z := by fun_prop
  x_zero k := by simp [Fin.val_eq_zero]
  x_one k := by simp [Fin.val_eq_zero]
  y_zero _ := rfl
  y_one _ := rfl
  z_zero := by norm_num
  z_one := by norm_num
  mem k s hs := by
    obtain ⟨h0, h1⟩ := hs
    have hq : 0 < s * (1 - s) := mul_pos h0 (sub_pos.2 h1)
    have hq' : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
    refine ⟨?_, by norm_num, ?_⟩
    · have h2 : |(2 * s - 1) * (s * (1 - s))| ≤ 1 * (1 / 4) := by
        rw [abs_mul, abs_of_pos hq]
        exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) hq' hq.le zero_le_one
      rw [abs_le] at h2
      constructor <;> push_cast <;> linarith [h2.1, h2.2]
    · constructor <;> nlinarith [sq_nonneg (s - 1 / 2), sq_nonneg s, sq_nonneg (1 - s),
        mul_pos h0 (sub_pos.2 h1)]
  regular _ s _ := by
    by_cases h : s = 1 / 2
    · subst h
      left
      have hx : HasDerivAt (fun s : ℝ => 1 + (2 * s - 1) * (s * (1 - s))) (1 / 2) (1 / 2) :=
        ((((hasDerivAt_id' (1 / 2 : ℝ)).const_mul 2).sub_const 1).mul
          ((hasDerivAt_id' (1 / 2 : ℝ)).mul ((hasDerivAt_id' (1 / 2 : ℝ)).const_sub 1))
          |>.const_add 1).congr_deriv (by norm_num)
      rw [hx.deriv]
      norm_num
    · right; right
      rw [(hasDerivAt_cubicHeight s).deriv]
      have : s - 1 / 2 ≠ 0 := sub_ne_zero.2 h
      positivity
  injective k l s _ t _ _ _ hz := by
    refine ⟨Subsingleton.elim k l, ?_⟩
    have h3 : (s - 1 / 2) ^ 3 = (t - 1 / 2) ^ 3 := by linarith
    have := (Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)).injective h3
    linarith

/-- The velocity of the inflected strand at its middle is horizontal. -/
theorem inflectedStrand_deriv_half (k : Fin 1) :
    deriv (inflectedStrand.toTangle.arc k) (1 / 2) 2 = 0 := by
  rw [Strands.deriv_toTangle_arc]
  show deriv (fun s : ℝ => 1 / 2 + 4 * (s - 1 / 2) ^ 3) (1 / 2) = 0
  rw [(hasDerivAt_cubicHeight _).deriv]
  norm_num

/-- The velocities of the inflected strand have no component along the viewer. -/
theorem inflectedStrand_deriv_one (k : Fin 1) (s : ℝ) :
    deriv (inflectedStrand.toTangle.arc k) s 1 = 0 := by
  rw [Strands.deriv_toTangle_arc]
  show deriv (fun _ : ℝ => (0 : ℝ)) s = 0
  exact deriv_const s 0

/-- A continuous, increasing `u` undoes the height of the inflected strand; shifting each line by
the offset of the strand there carries the straight strand onto it. -/
theorem exists_continuous_straightening :
    ∃ u : ℝ → ℝ, Continuous u ∧ StrictMono u ∧ u 0 = 0 ∧ u 1 = 1 ∧
      ∀ t, inflectedStrand.z (u t) = t := by
  have hmono : StrictMono fun s : ℝ => 1 / 2 + 4 * (s - 1 / 2) ^ 3 := fun a b h => by
    have := Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)
      (show a - 1 / 2 < b - 1 / 2 by linarith)
    show 1 / 2 + 4 * (a - 1 / 2) ^ 3 < 1 / 2 + 4 * (b - 1 / 2) ^ 3
    linarith
  have hsurj : Surjective fun s : ℝ => 1 / 2 + 4 * (s - 1 / 2) ^ 3 := by
    intro y
    have ha : (fun s : ℝ => 1 / 2 + 4 * (s - 1 / 2) ^ 3) (-|y| - 1) ≤ y := by
      nlinarith [abs_nonneg y, neg_abs_le y, sq_nonneg (|y| + 3 / 2),
        mul_nonneg (abs_nonneg y) (sq_nonneg (|y| + 3 / 2))]
    have hb : y ≤ (fun s : ℝ => 1 / 2 + 4 * (s - 1 / 2) ^ 3) (|y| + 2) := by
      nlinarith [abs_nonneg y, le_abs_self y, sq_nonneg (|y| + 3 / 2),
        mul_nonneg (abs_nonneg y) (sq_nonneg (|y| + 3 / 2))]
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc (by linarith [abs_nonneg y])
      (f := fun s : ℝ => 1 / 2 + 4 * (s - 1 / 2) ^ 3) (Continuous.continuousOn (by fun_prop))
      ⟨ha, hb⟩
    exact ⟨x, hx⟩
  let e := StrictMono.orderIsoOfSurjective _ hmono hsurj
  have he : ∀ t, inflectedStrand.z (e.symm t) = t := e.apply_symm_apply
  exact ⟨e.symm, e.symm.continuous, e.symm.strictMono,
    hmono.injective ((he 0).trans inflectedStrand.z_zero.symm),
    hmono.injective ((he 1).trans inflectedStrand.z_one.symm), he⟩

end Tangle
