import Canon.NumberTheory.LSeries.RiemannZeta.Elementary
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.Complex.Hadamard

open Complex

/-- The harmonic series `Σ 1/n` diverges (so `s > 1` is needed for convergence) and
`ζ(2) = π² / 6`.
Catalogue: nt-def-riemann-zeta-function-2. -/
theorem riemannZeta_test :
    ¬ Summable (fun n : ℕ => 1 / (n : ℝ)) ∧ riemannZeta 2 = (Real.pi : ℂ) ^ 2 / 6 :=
  ⟨Real.not_summable_one_div_natCast, riemannZeta_two⟩

/-- A zero of `ζ` with `Re s ≤ 0` is a trivial zero `-2(n + 1)`. -/
theorem riemannZeta_eq_zero_of_re_nonpos {s : ℂ} (hs : riemannZeta s = 0) (hre : s.re ≤ 0) :
    ∃ n : ℕ, s = -2 * (n + 1) := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [riemannZeta_zero] at hs
    norm_num at hs
  have ht : 1 ≤ (1 - s).re := by simp; linarith
  have hnat : ∀ n : ℕ, (1 - s) ≠ -n := by
    intro n hn
    have := congrArg Complex.re hn
    simp at this
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  have ht1 : (1 - s) ≠ 1 := by
    intro h1
    exact hs0 (by linear_combination -h1)
  have key := riemannZeta_one_sub hnat ht1
  rw [sub_sub_cancel, hs] at key
  have hζ := riemannZeta_ne_zero_of_one_le_re ht
  have hΓ := Complex.Gamma_ne_zero hnat
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hpow : (2 * (Real.pi : ℂ)) ^ (-(1 - s)) ≠ 0 := by
    intro h0
    rw [Complex.cpow_eq_zero_iff] at h0
    exact mul_ne_zero two_ne_zero hπ h0.1
  have hcos : Complex.cos (Real.pi * (1 - s) / 2) = 0 := by
    rcases mul_eq_zero.1 key.symm with h | h
    · rcases mul_eq_zero.1 h with h | h
      · rcases mul_eq_zero.1 h with h | h
        · rcases mul_eq_zero.1 h with h | h
          · exact absurd h two_ne_zero
          · exact absurd h hpow
        · exact absurd h hΓ
      · exact h
    · exact absurd h hζ
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.1 hcos
  have h2 : (Real.pi : ℂ) * (1 - s) = (Real.pi : ℂ) * (2 * k + 1) := by
    linear_combination 2 * hk
  have h3 := mul_left_cancel₀ hπ h2
  have hsk : s = -2 * (k : ℂ) := by linear_combination -h3
  have hk0 : (0 : ℝ) ≤ k := by
    have := congrArg Complex.re hsk
    simp at this
    linarith
  have hk0' : 0 ≤ k := by exact_mod_cast hk0
  have hkne : k ≠ 0 := by
    rintro rfl
    exact hs0 (by simpa using hsk)
  have hn : (((k - 1).toNat : ℕ) : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
  have hnc : (((k - 1).toNat : ℕ) : ℂ) = (k : ℂ) - 1 := by
    rw [← Int.cast_natCast, hn]
    push_cast
    ring
  exact ⟨(k - 1).toNat, by rw [hsk, hnc]; ring⟩

/-- Degenerate case (the boundary): the strip is open, so no point of the line `Re s = 0` and no
point of the line `Re s = 1` lies in it; in particular `0` and `1` do not.
Catalogue: nt-def-critical-strip. -/
theorem criticalStrip_boundary (t : ℝ) :
    (t : ℂ) * I ∉ criticalStrip ∧ 1 + (t : ℂ) * I ∉ criticalStrip := by
  simp [criticalStrip]

/-- Characterisation (easiest instance): every `σ + i t` with `0 < σ < 1` lies in the strip, at
every height `t`, not only on the critical line.
Catalogue: nt-def-critical-strip. -/
theorem ofReal_add_mul_I_mem_criticalStrip {σ : ℝ} (t : ℝ) (h₀ : 0 < σ) (h₁ : σ < 1) :
    (σ : ℂ) + (t : ℂ) * I ∈ criticalStrip := by
  simp [criticalStrip, h₀, h₁]

/-- Characterisation: every non-trivial zero of `ζ` (a zero that is not `-2, -4, …`) lies in the
critical strip.
Catalogue: nt-def-critical-strip. -/
theorem mem_criticalStrip_of_riemannZeta_eq_zero {s : ℂ} (hs : riemannZeta s = 0)
    (htriv : ¬ ∃ n : ℕ, s = -2 * (n + 1)) : s ∈ criticalStrip := by
  have h₀ : 0 < s.re := by
    by_contra h
    exact htriv (riemannZeta_eq_zero_of_re_nonpos hs (not_lt.1 h))
  have h₁ : s.re < 1 := by
    by_contra h
    exact riemannZeta_ne_zero_of_one_le_re (not_lt.1 h) hs
  simp [criticalStrip, h₀, h₁]

/-- Agreement with Mathlib: the Riemann hypothesis (`RiemannHypothesis`) holds if and only if
every zero of `ζ` in the critical strip has real part `1/2` (Shoup's Conjecture 5.18 form).
Catalogue: nt-def-critical-strip. -/
theorem riemannHypothesis_iff_criticalStrip :
    RiemannHypothesis ↔ ∀ s ∈ criticalStrip, riemannZeta s = 0 → s.re = 1 / 2 := by
  constructor
  · intro h s hs hz
    simp only [criticalStrip, Set.mem_preimage, Set.mem_Ioo] at hs
    refine h s hz ?_ ?_
    · rintro ⟨n, rfl⟩
      have : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      simp at hs
      linarith [hs.1]
    · rintro rfl
      simp at hs
  · intro h s hz htriv _
    exact h s (mem_criticalStrip_of_riemannZeta_eq_zero hz htriv) hz

/-- Agreement with Mathlib: the critical strip is Mathlib's vertical strip
`Complex.HadamardThreeLines.verticalStrip 0 1` (the same set, not named the critical strip there).
Catalogue: nt-def-critical-strip. -/
theorem criticalStrip_eq_verticalStrip :
    criticalStrip = HadamardThreeLines.verticalStrip 0 1 :=
  rfl
