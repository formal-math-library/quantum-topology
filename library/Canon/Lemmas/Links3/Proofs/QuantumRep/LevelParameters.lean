/-
Colours and parameters of the skein-theoretic quantum representations at a level.
-/
import Canon.JonesRep.PathModel
import Canon.Other.Proofs.QuantumInvariant.QuantumRep.Colour
import Canon.Other.Proofs.QuantumInvariant.QuantumRep.Parameter
import Canon.QuantumGroup.Unrolled
import Canon.QuantumRep.Colour

/-!
# Colours and parameters at a level

The colours of the SU(2) theory that the proofs use are the official ones.  The parameter
`exp (2πi/(4r))`, `r = k + 2`, of the level `k` theory is the official root `exp (πi/(2r))`.  It is
not the parameter `A = i e^{-πi/(2r)}` of the path model of Aharonov, Jones and Landau: the product
of the two is `i`, and they are equal at `k = 0` alone.

## Main results

* `Published3.Links.suTwoColours_eq_colours`
* `Published3.Links.levelRoot_eq_rootQ`
* `Published3.Links.levelRoot_mul_kauffmanA`
* `Published3.Links.levelRoot_eq_kauffmanA_iff`
-/

open Canon.QuantumRep QuantumGroup.UnrolledSl2

namespace Published3.Links

/-- The colours `0, …, r - 2` of the SU(2) theory are the official colours at the level `r`. -/
theorem suTwoColours_eq_colours (r : ℕ) : suTwoColours r = QuantumRep.colours r := rfl

/-- The parameter of the level `k` theory is the official root `exp (πi/s)` for `s = 2(k + 2)`. -/
theorem levelRoot_eq_rootQ (k : ℕ) : levelRoot k = rootQ (2 * (k + 2)) := by
  ext
  simp only [levelRoot, rootQ, CGP.qPow, Units.val_mk0]
  congr 1
  push_cast
  field_simp
  ring

/-- The parameter of the level `k` theory times the parameter of the path model at `r = k + 2` is
the imaginary unit. -/
theorem levelRoot_mul_kauffmanA (k : ℕ) :
    (levelRoot k : ℂ) * JonesRep.kauffmanA (k + 2) = Complex.I := by
  rw [levelRoot, Units.val_mk0, JonesRep.kauffmanA, mul_left_comm, ← Complex.exp_add]
  have h : (2 * Real.pi * Complex.I / (4 * (k + 2) : ℕ) +
      -(Real.pi / (2 * (k + 2 : ℕ)) : ℝ) * Complex.I : ℂ) = 0 := by
    push_cast
    have : (k : ℂ) + 2 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (k + 1))
    field_simp
    ring
  rw [h, Complex.exp_zero, mul_one]

/-- The parameter of the level `k` theory is that of the path model at `r = k + 2` exactly at the
level `0`. -/
theorem levelRoot_eq_kauffmanA_iff (k : ℕ) :
    (levelRoot k : ℂ) = JonesRep.kauffmanA (k + 2) ↔ k = 0 := by
  have hk : (0 : ℝ) < k + 2 := by positivity
  have hsq : (levelRoot k : ℂ) ^ 2 = Complex.exp ((Real.pi / (k + 2) : ℝ) * Complex.I) := by
    rw [levelRoot, Units.val_mk0, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    have : (k : ℂ) + 2 ≠ 0 := by exact_mod_cast hk.ne'
    field_simp
    ring
  have hmul := levelRoot_mul_kauffmanA k
  refine ⟨fun h => ?_, ?_⟩
  · rw [← h, ← sq, hsq] at hmul
    have hcos : Real.cos (Real.pi / (k + 2)) = Real.cos (Real.pi / 2) := by
      rw [← Complex.exp_ofReal_mul_I_re, hmul, Complex.I_re, Real.cos_pi_div_two]
    have hmem : ∀ x : ℝ, 2 ≤ x → Real.pi / x ∈ Set.Icc 0 Real.pi := fun x hx =>
      ⟨by positivity, div_le_self Real.pi_pos.le (by linarith)⟩
    have h2 := Real.injOn_cos (hmem _ (by linarith [hk, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]))
      (hmem 2 le_rfl) hcos
    rw [div_eq_div_iff hk.ne' two_ne_zero, mul_right_inj' Real.pi_ne_zero] at h2
    exact_mod_cast (by linarith : (k : ℝ) = 0)
  · rintro rfl
    refine mul_left_cancel₀ (levelRoot 0).ne_zero ?_
    rw [hmul, ← sq, hsq]
    simp

end Published3.Links
