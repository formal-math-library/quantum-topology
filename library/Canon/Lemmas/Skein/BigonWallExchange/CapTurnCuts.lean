/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The cuts of the window of a cap

A smooth monotone or antitone reparametrisation `ρ` of a window `[t₀, t₁]` onto the cap parameters
`[-9/10, 9/10]`, with nowhere vanishing derivative on the window, is strictly monotone after
multiplication by a sign, and the window is cut at the parameters `∓p`, `∓3/4`, `±3/4`, `±p`.

## Main statements

* `Skein.Bigon.exists_capWindow_cuts`: the sign and the four cuts of the window.
-/

open scoped ContDiff
open Set

namespace Skein.Bigon

/-- **The cuts of the window of a cap.**  Let `ρ` be smooth with nowhere vanishing derivative on
`[t₀, t₁]`, and monotone from `-9/10` to `9/10` or antitone from `9/10` to `-9/10`.  Then for the
sign `c = ±1` (`o = true` for `+1`) of its direction, `c * ρ` is strictly increasing with
positive derivative on the window, from `-9/10` to `9/10`, and takes the values `-p o`, `-3/4`,
`3/4`, `p (!o)` at points `x₁ < z₁ < z₂ < x₂` inside the window, for any `p` with values in
`(3/4, 9/10)`. -/
theorem exists_capWindow_cuts {ρ : ℝ → ℝ} {t₀ t₁ : ℝ} (hρ : ContDiff ℝ ∞ ρ) (ht : t₀ < t₁)
    (hρ' : ∀ t ∈ Icc t₀ t₁, deriv ρ t ≠ 0)
    (hends : (Monotone ρ ∧ ρ t₀ = -(9 / 10) ∧ ρ t₁ = 9 / 10) ∨
      (Antitone ρ ∧ ρ t₀ = 9 / 10 ∧ ρ t₁ = -(9 / 10)))
    {p : Bool → ℝ} (hp : ∀ bb, 3 / 4 < p bb ∧ p bb < 9 / 10) :
    ∃ (o : Bool) (x₁ z₁ z₂ x₂ : ℝ), t₀ < x₁ ∧ x₁ < z₁ ∧ z₁ < z₂ ∧ z₂ < x₂ ∧ x₂ < t₁ ∧
      StrictMonoOn (fun x => cond o 1 (-1) * ρ x) (Icc t₀ t₁) ∧
      (∀ x ∈ Icc t₀ t₁, 0 < cond o 1 (-1) * deriv ρ x) ∧
      cond o 1 (-1) * ρ t₀ = -(9 / 10) ∧ cond o 1 (-1) * ρ x₁ = -p o ∧
      cond o 1 (-1) * ρ z₁ = -(3 / 4) ∧ cond o 1 (-1) * ρ z₂ = 3 / 4 ∧
      cond o 1 (-1) * ρ x₂ = p (!o) ∧ cond o 1 (-1) * ρ t₁ = 9 / 10 := by
  -- the sign of the direction
  obtain ⟨o, hmono, h0, h1⟩ : ∃ o : Bool, Monotone (fun x => cond o (1 : ℝ) (-1) * ρ x) ∧
      cond o (1 : ℝ) (-1) * ρ t₀ = -(9 / 10) ∧ cond o (1 : ℝ) (-1) * ρ t₁ = 9 / 10 := by
    rcases hends with ⟨hm, h0, h1⟩ | ⟨hm, h0, h1⟩
    · exact ⟨true, by simpa using hm, by simp [h0], by simp [h1]⟩
    · refine ⟨false, ?_, by simp [h0], by simp [h1]⟩
      intro a b hab
      simpa using hm hab
  have hdiff : Differentiable ℝ ρ := hρ.differentiable (by simp)
  have hderiv : ∀ x, deriv (fun x => cond o (1 : ℝ) (-1) * ρ x) x =
      cond o (1 : ℝ) (-1) * deriv ρ x := fun x => deriv_const_mul _ (hdiff x)
  have hpos : ∀ x ∈ Icc t₀ t₁, 0 < cond o (1 : ℝ) (-1) * deriv ρ x := by
    intro x hx
    have h := hmono.deriv_nonneg (x := x)
    rw [hderiv] at h
    refine lt_of_le_of_ne h fun h0 => ?_
    have hc : cond o (1 : ℝ) (-1) ≠ 0 := by cases o <;> simp
    exact hρ' x hx ((mul_eq_zero.1 h0.symm).resolve_left hc)
  have hcont : Continuous fun x => cond o (1 : ℝ) (-1) * ρ x := continuous_const.mul hρ.continuous
  have hstrict : StrictMonoOn (fun x => cond o (1 : ℝ) (-1) * ρ x) (Icc t₀ t₁) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc t₀ t₁) hcont.continuousOn fun x hx => ?_
    rw [hderiv]
    exact hpos x (interior_subset hx)
  -- the four cuts, by the intermediate value theorem
  have hivt : ∀ v ∈ Icc (-(9 / 10) : ℝ) (9 / 10), ∃ x ∈ Icc t₀ t₁,
      cond o (1 : ℝ) (-1) * ρ x = v := by
    intro v hv
    exact intermediate_value_Icc ht.le hcont.continuousOn (by rw [h0, h1]; exact hv)
  have hpo := hp o
  have hpn := hp (!o)
  obtain ⟨x₁, hx₁, hv₁⟩ := hivt (-p o) ⟨by linarith, by linarith⟩
  obtain ⟨z₁, hz₁, hw₁⟩ := hivt (-(3 / 4)) ⟨by norm_num, by norm_num⟩
  obtain ⟨z₂, hz₂, hw₂⟩ := hivt (3 / 4) ⟨by norm_num, by norm_num⟩
  obtain ⟨x₂, hx₂, hv₂⟩ := hivt (p (!o)) ⟨by linarith, by linarith⟩
  have ht₀ : t₀ ∈ Icc t₀ t₁ := left_mem_Icc.2 ht.le
  have ht₁ : t₁ ∈ Icc t₀ t₁ := right_mem_Icc.2 ht.le
  refine ⟨o, x₁, z₁, z₂, x₂, ?_, ?_, ?_, ?_, ?_, hstrict, hpos, h0, hv₁, hw₁, hw₂, hv₂, h1⟩
  · exact (hstrict.lt_iff_lt ht₀ hx₁).1 (by rw [h0, hv₁]; linarith)
  · exact (hstrict.lt_iff_lt hx₁ hz₁).1 (by rw [hv₁, hw₁]; linarith)
  · exact (hstrict.lt_iff_lt hz₁ hz₂).1 (by rw [hw₁, hw₂]; norm_num)
  · exact (hstrict.lt_iff_lt hz₂ hx₂).1 (by rw [hw₂, hv₂]; linarith)
  · exact (hstrict.lt_iff_lt hx₂ ht₁).1 (by rw [hv₂, h1]; linarith)

end Skein.Bigon
