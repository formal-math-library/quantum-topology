import Canon.Lemmas.AndersenKashaev.ComplexDilogarithm
import Canon.Lemmas.QuantumTeichmuller.NegativeTetrahedron
import Canon.Lemmas.StateIntegral.BetaIntegrand
import Canon.Lemmas.StateIntegral.Inversion

/-!
# The phase of the value of the H-triangulation of the trefoil

At `b = 1` the closed formula of the one-tetrahedron H-triangulation of the trefoil is a number
whose phase is explicit: on the imaginary axis the inversion formula fixes that of Faddeev's
dilogarithm.
-/

open Complex
open scoped Real ComplexConjugate

noncomputable section

namespace QuantumTeichmuller

/-- At `b = 1` and on the imaginary axis the dilogarithm differs from its conjugate by the phase
`π (1/6 - r²)`. -/
theorem faddeevPhiC_one_eq_conj_mul {r : ℝ} (hr : |r| < 1) :
    faddeevPhiC 1 (r * I) = exp ((π * (1 / 6 - r ^ 2) : ℝ) * I) * conj (faddeevPhiC 1 (r * I)) ∧
      faddeevPhiC 1 (r * I) ≠ 0 := by
  have hz : |((r : ℂ) * I).im| < ((1 : ℝ) + (1 : ℝ)⁻¹) / 2 := by simpa using hr
  have hne : faddeevPhiC 1 ((r : ℂ) * I) ≠ 0 := by
    rw [← ofReal_one, AndersenKashaev.faddeevPhiC_ofReal one_pos]
    exact StateIntegral.faddeevPhi_ne_zero' one_pos (by
      simpa [StateIntegral.phiHalfWidth] using hr)
  refine ⟨?_, hne⟩
  have hc := AndersenKashaev.conj_faddeevPhiC (b := 1) (Q := 2) two_pos
    (by norm_num) (z := (r : ℂ) * I) (by simpa using hr)
  have hm := StateIntegral.faddeevPhi_mul_neg' one_pos hz
  simp only [← AndersenKashaev.faddeevPhiC_ofReal one_pos, ofReal_one] at hm
  have h0 : faddeevPhiC 1 0 = exp (π * I / 12) := by
    rw [← ofReal_one, AndersenKashaev.faddeevPhiC_ofReal one_pos,
      StateIntegral.faddeevPhi_zero one_pos]
    congr 1
    push_cast
    ring
  have hconj : conj ((r : ℂ) * I) = -((r : ℂ) * I) := by simp
  rw [hconj] at hc
  have hn : faddeevPhiC 1 (-((r : ℂ) * I)) ≠ 0 := fun h => hne (by
    rw [h, inv_zero] at hc
    simpa using hc)
  rw [hc]
  refine (eq_mul_inv_iff_mul_eq₀ hn).2 (hm.trans ?_)
  rw [h0, ← exp_nat_mul, ← exp_add]
  congr 1
  push_cast
  ring_nf
  simp
  ring

/-- At `b = 1` the value `exp (-πi/6) ν_{B,A} / Φ(2cC - c)`, `c = i`, differs from its conjugate by
the phase `π q`, `q = -8B(B + A) + 4(B - A)/3 + (2C - 1)² - 1/6`, and is not zero. -/
theorem trefoilValue_eq_conj_mul {A B C : ℝ} (h0 : 0 < C) (h1 : C < 1) :
    let v := exp (-(π * I / 6)) *
        (exp (4 * π * I * I ^ 2 * B * (B + A)) *
          exp (-(π * I * I ^ 2 * (4 * (B - A) + 1) / 6))) / faddeevPhiC 1 (2 * I * C - I)
    v ≠ 0 ∧ v = exp ((π * (-8 * B * (B + A) + 4 * (B - A) / 3 + (2 * C - 1) ^ 2 - 1 / 6) : ℝ) * I) *
      conj v := by
  intro v
  have hr : |2 * C - 1| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
  obtain ⟨hw, hne⟩ := faddeevPhiC_one_eq_conj_mul hr
  have hz : 2 * I * (C : ℂ) - I = ((2 * C - 1 : ℝ) : ℂ) * I := by push_cast; ring
  have hv : v = exp ((π * (-4 * B * (B + A) + 2 * (B - A) / 3) : ℝ) * I) /
      faddeevPhiC 1 (((2 * C - 1 : ℝ) : ℂ) * I) := by
    simp only [v, hz, ← exp_add]
    congr 2
    push_cast
    simp only [I_sq]
    ring
  refine ⟨by rw [hv]; exact div_ne_zero (exp_ne_zero _) hne, ?_⟩
  rw [hv, map_div₀]
  conv_lhs => rw [hw]
  have hcj : conj (faddeevPhiC 1 (((2 * C - 1 : ℝ) : ℂ) * I)) ≠ 0 :=
    (map_ne_zero _).2 hne
  rw [← exp_conj, map_mul, conj_I, conj_ofReal]
  rw [mul_div_assoc', div_eq_div_iff (mul_ne_zero (exp_ne_zero _) hcj) hcj, ← exp_add,
    ← mul_assoc, ← exp_add]
  congr 2
  push_cast
  ring

/-- Two numbers that differ from their conjugates by phases `π q`, `π q'` with `q - q'` strictly
between `-2` and `2` and not zero are different. -/
theorem ne_of_eq_conj_mul {v w : ℂ} {q q' : ℝ} (hv : v ≠ 0)
    (h : v = exp ((π * q : ℝ) * I) * conj v) (h' : w = exp ((π * q' : ℝ) * I) * conj w)
    (hq : |q - q'| < 2) (hne : q ≠ q') : v ≠ w := by
  rintro rfl
  have he := mul_right_cancel₀ ((map_ne_zero _).2 hv) (h.symm.trans h')
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 he
  have hn' : π * q = π * q' + n * (2 * π) := by
    have := congrArg Complex.im hn
    simpa using this
  have hq' : q - q' = 2 * n := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
  rw [hq', abs_lt] at hq
  have : n = 0 := by
    have h1 : (-1 : ℝ) < n := by linarith
    have h2 : (n : ℝ) < 1 := by linarith
    norm_cast at h1 h2
    omega
  exact hne (by simpa [this, sub_eq_zero] using hq')

end QuantumTeichmuller

end
