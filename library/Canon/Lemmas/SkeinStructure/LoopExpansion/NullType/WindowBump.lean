/-
The profile of the window as the profile of a confined lift.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.WindowModel
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.WindowStates

/-!
# The profile of the window

The profile of the window confines the lifts of the trivial states: it is `0` at the far parts of
the slots and `1` at the two crossings of the cores at the slots `0` and `2`, which lie on the
axis of the lens at the two roots of `H ^ 2 - H - 3`.  So the cores lifted in the window are the
end of the linear change of depth from the layers.

## Main definitions

* `SkeinStructure.NullType.windowBump`: the profile.

## Main results

* `SkeinStructure.NullType.isWindowBump_windowBump`.
* `SkeinStructure.NullType.blendCore_windowBump_one`.
-/

open Set Real
open scoped ContDiff

noncomputable section

namespace SkeinStructure.NullType

open Clasper

/-- The profile of the window. -/
def windowBump (z : ℂ) : ℝ := bandBump (windowHeight z) * discBump z

/-- The crossings of the cores at the slots `0` and `2` lie on the axis of the lens, at the two
roots of `H ^ 2 - H - 3`. -/
theorem windowTurn_crossing {t t' : ℝ}
    (h : slotDir 0 * (stdTube (t, 0)).2 = slotDir 2 * (stdTube (t', 0)).2) :
    (windowTurn (slotDir 0 * (stdTube (t, 0)).2)).im = 0 ∧
      (windowTurn (slotDir 0 * (stdTube (t, 0)).2)).re ^ 2 -
        (windowTurn (slotDir 0 * (stdTube (t, 0)).2)).re - 3 = 0 := by
  have hr : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have e : ∀ (k : Fin 3) (s : ℝ), ‖slotDir k * (stdTube (s, 0)).2 - slotDir k‖ ^ 2 = 4 :=
    fun k s => by
      rw [← mul_sub_one, norm_mul, norm_slotDir, one_mul]
      simp [stdTube]
      norm_num
  have h0 := e 0 t
  have h2 := e 2 t'
  rw [← h] at h2
  generalize slotDir 0 * (stdTube (t, 0)).2 = z at h0 h2 ⊢
  rw [Complex.sq_norm, Complex.normSq_apply] at h0 h2
  simp [slotDir_eq_cases] at h0 h2
  obtain ⟨hre, him⟩ := windowTurn_coords z
  have hy : z.im = -Real.sqrt 3 * z.re := by
    have h3 : Real.sqrt 3 * (z.im + Real.sqrt 3 * z.re) = 0 := by
      linear_combination h2 - h0 + (z.re - 1 / 4) * hr
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact absurd h4 (Real.sqrt_pos.2 (by norm_num)).ne'
    · linarith
  rw [hy] at h0
  rw [hre, him, hy]
  refine ⟨by ring, ?_⟩
  have e' : z.re / 2 - Real.sqrt 3 / 2 * (-Real.sqrt 3 * z.re) = 2 * z.re := by
    linear_combination (z.re / 2) * hr
  rw [e']
  linear_combination h0 - (z.re * z.re) * hr

/-- **The profile of the window confines the lifts of the trivial states.** -/
theorem isWindowBump_windowBump : IsWindowBump windowBump where
  smooth := by
    have hn : ContDiff ℝ ∞ fun z : ℂ => Complex.normSq (z - lensCentre) := by
      simp only [Complex.normSq_eq_norm_sq]
      exact (contDiff_id.sub contDiff_const).norm_sq ℝ
    exact ((smoothTransition.contDiff.comp
      (contDiff_const.mul (contDiff_windowHeight.add contDiff_const))).mul
      (smoothTransition.contDiff.comp
        (contDiff_const.mul (contDiff_const.sub contDiff_windowHeight)))).mul
      (smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub hn)))
  mem_Icc z := by
    simp only [windowBump, bandBump, discBump]
    exact ⟨mul_nonneg (mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _))
        (smoothTransition.nonneg _),
      mul_le_one₀ (mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _)
        (smoothTransition.le_one _)) (smoothTransition.nonneg _) (smoothTransition.le_one _)⟩
  eq_zero k z h := by
    have e := congrArg Prod.fst (windowLift_of_not_inWindow 0 1 (p := ((0 : ℝ), z))
      (not_inWindow_of_le h))
    simp only [windowLift, layer, zero_add, Matrix.cons_val_zero] at e
    simp only [windowBump]
    linarith
  half_le t t' h := by
    obtain ⟨him, hre⟩ := windowTurn_crossing h
    generalize slotDir 0 * (stdTube (t, 0)).2 = z at him hre ⊢
    have hH : windowHeight z = (windowTurn z).re := by simp [windowHeight, windowShear, him]
    generalize hX : (windowTurn z).re = X at hre hH
    have h1 : -(131 / 100) ≤ X ∧ X ≤ 231 / 100 := ⟨by nlinarith, by nlinarith⟩
    have hd : ‖z - lensCentre‖ ≤ 37 / 20 := by
      rw [← norm_windowTurn_sub, ← pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero,
        Complex.sq_norm, Complex.normSq_apply]
      simp [him, hX]
      nlinarith
    have e := congrArg Prod.fst (windowLift_eq 0 1 (p := ((0 : ℝ), z)) hd (by rw [hH]; exact h1))
    simp only [windowLift, layer, zero_add, Matrix.cons_val_zero] at e
    simp only [windowBump]
    linarith

/-- The cores lifted in the window are the end of the change of depth. -/
theorem blendCore_windowBump_one (k : Fin 3) (t : ℝ) :
    blendCore windowBump 1 k t = windowLift k 1 (slotRot k (stdTube (t, 0))) := by
  rw [blendCore_one, windowLift]
  simp [windowBump, mul_assoc]

end SkeinStructure.NullType

end
