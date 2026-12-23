/-
From one phase to the conjugate of the other in time.
-/
import Canon.Lemmas.Sutured.CountedSpinc.BandPhase

/-!
# Interpolation of phases

Two functions with the same zeros whose product has a real argument are joined, in time, by
functions with those zeros: the first at early times, the conjugate of the second at late ones.

## Main result

* `Sutured.CountedSpinc.exists_interpolation`.
-/

open Set Filter Topology ComplexConjugate

noncomputable section

namespace Sutured.CountedSpinc

variable {S : Type*} [TopologicalSpace S]

/-- The interpolation from `FA` to the conjugate of `FB` along an argument `N` of their product. -/
theorem exists_interpolation {FA FB : S → ℂ} {N : S → ℝ} (hA : Continuous FA) (hB : Continuous FB)
    (hzero : ∀ p, FA p = 0 ↔ FB p = 0) (hN : ContinuousOn N {p | FA p * FB p ≠ 0})
    (hturns : ∀ p, FA p * FB p ≠ 0 → (‖FA p * FB p‖ : ℂ) * turns (N p) = FA p * FB p) {K : Set S}
    (hK : ∀ p ∉ K, FA p = 1 ∧ FB p = 1 ∧ N p = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ × S → ℂ, Continuous A ∧ (∀ t p, A (t, p) = 0 ↔ FA p = 0) ∧
      (∀ t p, t ≤ -ε → A (t, p) = FA p) ∧ (∀ t p, ε ≤ t → A (t, p) = conj (FB p)) ∧
      ∀ t p, p ∉ K → A (t, p) = 1 := by
  classical
  set l : ℝ → ℝ := fun t => ramp (t / (2 * ε)) with hl
  have hlc : Continuous l := continuous_ramp.comp (by fun_prop)
  set m : ℝ × S → ℝ := fun x => (1 - l x.1) * ‖FA x.2‖ + l x.1 * ‖FB x.2‖ with hm
  have hmc : Continuous m := by
    have := hlc
    fun_prop
  set A : ℝ × S → ℂ := fun x => (m x : ℂ) * (turns (-(l x.1) * N x.2) * (FA x.2 / ‖FA x.2‖))
    with hAdef
  have hne : ∀ p, FA p ≠ 0 → FA p * FB p ≠ 0 := fun p h =>
    mul_ne_zero h fun e => h ((hzero p).2 e)
  have hm0 : ∀ x, m x = 0 ↔ FA x.2 = 0 := fun x => by
    refine ⟨fun h => ?_, fun h => by simp [hm, h, (hzero x.2).1 h]⟩
    by_contra hne'
    have h1 := norm_pos_iff.2 hne'
    have h2 : 0 < ‖FB x.2‖ := norm_pos_iff.2 fun e => hne' ((hzero x.2).2 e)
    obtain ⟨hl0, hl1⟩ := ramp_mem (x.1 / (2 * ε))
    simp only [hm, hl] at h
    rcases hl1.lt_or_eq with hlt | heq
    · nlinarith [mul_pos (sub_pos.2 hlt) h1, mul_nonneg hl0 h2.le]
    · rw [heq] at h; linarith

  have hbound : ∀ x, ‖A x‖ ≤ |m x| := fun x => by
    simp only [hAdef, norm_mul, norm_turns, one_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_norm]
    exact mul_le_of_le_one_right (abs_nonneg _) (div_self_le_one _)
  refine ⟨A, continuous_iff_continuousAt.2 fun x => ?_, fun t p => ?_, fun t p ht => ?_,
    fun t p ht => ?_, fun t p hp => ?_⟩
  · by_cases hx : FA x.2 = 0
    · have h0 : A x = 0 := by simp [hAdef, (hm0 x).2 hx]
      rw [ContinuousAt, h0]
      refine squeeze_zero_norm hbound ?_
      have := (hmc.abs).tendsto x
      rwa [(hm0 x).2 hx, abs_zero] at this
    · have hopen : IsOpen {p | FA p * FB p ≠ 0} := (hA.mul hB).isOpen_preimage _ isOpen_compl_singleton
      have hNx : ContinuousAt (fun y : ℝ × S => N y.2) x :=
        (hN.continuousAt (hopen.mem_nhds (hne _ hx))).comp continuousAt_snd
      exact (Complex.continuous_ofReal.comp hmc).continuousAt.mul
        (((continuous_turns.continuousAt).comp
          ((hlc.comp continuous_fst).neg.continuousAt.mul hNx)).mul
          ((hA.comp continuous_snd).continuousAt.div
            (Complex.continuous_ofReal.comp (hA.comp continuous_snd).norm).continuousAt
            (by simpa using hx)))
  · constructor
    · intro h
      by_contra hp
      simp [hAdef, turns_ne_zero, hp, hm0] at h
    · intro h
      simp [hAdef, h]
  · have hl0 : l t = 0 := ramp_of_le (by rw [div_le_iff₀ (by linarith)]; linarith)
    rcases eq_or_ne (FA p) 0 with h | h
    · simp [hAdef, h]
    · simp only [hAdef, hm, hl0, sub_zero, one_mul, zero_mul, add_zero, neg_zero, turns_zero]
      rw [mul_div_cancel₀]
      simpa using h
  · have hl1 : l t = 1 := ramp_of_ge (by rw [le_div_iff₀ (by linarith)]; linarith)
    rcases eq_or_ne (FA p) 0 with h | h
    · simp [hAdef, h, (hzero p).1 h]
    · have ht' := hturns p (hne p h)
      simp only [hAdef, hm, hl1, sub_self, zero_mul, zero_add, one_mul, neg_mul]
      rw [← conj_turns]
      have hA0 : (‖FA p‖ : ℂ) ≠ 0 := by simpa using h
      have hB0 : FB p ≠ 0 := fun e => h ((hzero p).2 e)
      rw [norm_mul, Complex.ofReal_mul] at ht'
      have hc := congrArg conj ht'
      simp only [map_mul, Complex.conj_ofReal] at hc
      field_simp
      refine mul_left_cancel₀ hA0 ?_
      linear_combination (FA p) * hc + conj (FB p) * Complex.mul_conj' (FA p)
  · obtain ⟨h1, h2, h3⟩ := hK p hp
    simp [hAdef, hm, h1, h2, h3, turns_zero]

end Sutured.CountedSpinc
