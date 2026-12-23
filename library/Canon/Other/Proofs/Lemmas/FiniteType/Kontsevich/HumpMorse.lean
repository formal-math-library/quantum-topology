import Canon.Other.Proofs.FiniteType.Kontsevich.MorseKnot
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The height on the hump

The hump is a Morse knot with four critical points of the height.
-/

noncomputable section

open Real Set

namespace Canon.Kontsevich

lemma deriv_height_hump : deriv (height ∘ humpCurve) =
    fun s => cos (2 * π * s) * (1 - 2 * sin (2 * π * s)) * (2 * π) :=
  funext fun s => (hasDerivAt_humpCurve s).2.deriv

lemma deriv2_height_hump (s : ℝ) : deriv (deriv (height ∘ humpCurve)) s =
    (-sin (2 * π * s) * (1 - 2 * sin (2 * π * s)) - 2 * cos (2 * π * s) ^ 2) * (2 * π) ^ 2 := by
  rw [deriv_height_hump]
  have ha : HasDerivAt (fun u : ℝ => 2 * π * u) (2 * π) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * π)
  exact ((ha.cos.mul ((ha.sin.const_mul 2).const_sub 1)).mul_const (2 * π)).congr_deriv
    (by ring) |>.deriv

/-- The hump is a Morse knot. -/
theorem isMorse_hump : hump.1.IsMorse := by
  intro i s h
  change deriv (height ∘ humpCurve) s = 0 at h
  rw [deriv_height_hump] at h
  show deriv (deriv (height ∘ humpCurve)) s ≠ 0
  rw [deriv2_height_hump]
  have hpi : (2 * π) ≠ 0 := by positivity
  have := sin_sq_add_cos_sq (2 * π * s)
  rcases mul_eq_zero.1 h with h1 | h1
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · refine mul_ne_zero ?_ (pow_ne_zero 2 hpi)
      rw [h2] at this ⊢
      intro h3
      rcases mul_eq_zero.1 (show sin (2 * π * s) * (1 - 2 * sin (2 * π * s)) = 0 by linarith)
        with h4 | h4 <;> nlinarith
    · refine mul_ne_zero ?_ (pow_ne_zero 2 hpi)
      rw [h2]; nlinarith
  · exact absurd h1 hpi

/-- The critical points of the hump lie at `s = 1/12, 1/4, 5/12, 3/4`. -/
lemma criticalPoints_hump : {s ∈ Ico (0 : ℝ) 1 | deriv (height ∘ hump.curve) s = 0} =
    {(1 / 12 : ℝ), 1 / 4, 5 / 12, 3 / 4} := by
  change {s ∈ Ico (0 : ℝ) 1 | deriv (height ∘ humpCurve) s = 0} = _
  rw [deriv_height_hump]
  ext s
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, mem_Ico]
  constructor
  · rintro ⟨⟨h0, h1⟩, h⟩
    rcases mul_eq_zero.1 h with h2 | h2
    swap
    · exact absurd h2 (by positivity)
    rcases mul_eq_zero.1 h2 with h3 | h3
    · obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 h3
      have hs : s = (2 * (k : ℝ) + 1) / 4 := by field_simp at hk; linarith
      have hk1 : (-1 : ℝ) < k := by linarith
      have hk2 : (k : ℝ) < 2 := by linarith
      have hk1' : (-1 : ℤ) < k := by exact_mod_cast hk1
      have hk2' : k < (2 : ℤ) := by exact_mod_cast hk2
      interval_cases k <;> norm_num [hs]
    · have h4 : sin (2 * π * s) = sin (π / 6) := by rw [sin_pi_div_six]; linarith
      obtain ⟨k, hk | hk⟩ := Real.sin_eq_sin_iff.1 h4.symm
      · have hs : s = (k : ℝ) + 1 / 12 := by field_simp at hk; linarith
        have hk1 : (-1 : ℝ) < k := by linarith
        have hk2 : (k : ℝ) < 1 := by linarith
        have hk1' : (-1 : ℤ) < k := by exact_mod_cast hk1
        have hk2' : k < (1 : ℤ) := by exact_mod_cast hk2
        interval_cases k; norm_num [hs]
      · have hs : s = (k : ℝ) + 5 / 12 := by field_simp at hk; linarith
        have hk1 : (-1 : ℝ) < k := by linarith
        have hk2 : (k : ℝ) < 1 := by linarith
        have hk1' : (-1 : ℤ) < k := by exact_mod_cast hk1
        have hk2' : k < (1 : ℤ) := by exact_mod_cast hk2
        interval_cases k; norm_num [hs]
  · rintro (rfl | rfl | rfl | rfl) <;> refine ⟨by norm_num, ?_⟩
    · rw [show 2 * π * (1 / 12) = π / 6 by ring, sin_pi_div_six]; ring
    · rw [show 2 * π * (1 / 4) = π / 2 by ring, cos_pi_div_two]; ring
    · rw [show 2 * π * (5 / 12) = π - π / 6 by ring, sin_pi_sub, sin_pi_div_six]; ring
    · rw [show 2 * π * (3 / 4) = π / 2 + π by ring, cos_add_pi, cos_pi_div_two]; ring

/-- The height has four critical points on the hump. -/
theorem numCriticalPoints_hump : hump.numCriticalPoints = 4 := by
  rw [Knot.numCriticalPoints, criticalPoints_hump, Set.ncard_eq_toFinset_card']
  norm_num

end Canon.Kontsevich
