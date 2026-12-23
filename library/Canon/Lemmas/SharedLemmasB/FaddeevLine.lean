/-
Two forms of the quantum dilogarithm on the line.
-/
import Canon.Skein.Cluster.QuantumEnsemble.Intertwiner
import Canon.StateIntegral.FockGoncharovLine

/-!
# Two forms of the quantum dilogarithm on the line

`Complex.fockGoncharovDilog ħ` comes from Kashaev's function `Complex.faddeevDilog (πħ)` and
`Complex.fockGoncharovPhiLine ħ` from Faddeev's `Complex.faddeevPhi √ħ`. A change of the variable
of integration shows that they are the same function on the real line.

## Main results

* `SharedLemmasB.faddeevPhi_eq_faddeevDilog`: `Φ_b (x / 2πb) = S_γ (-ix)` with `γ = πb²`.
* `SharedLemmasB.fockGoncharovDilog_eq_fockGoncharovPhiLine`: the two functions agree.
-/

open Complex MeasureTheory StateIntegral

namespace SharedLemmasB

/-- Faddeev's function of `x / 2πb` is Kashaev's of `-ix` for `γ = πb²`, on the real line. -/
theorem faddeevPhi_eq_faddeevDilog {b : ℝ} (hb : 0 < b) (x : ℝ) :
    faddeevPhi b ((x / (2 * Real.pi * b) : ℝ) : ℂ) =
      faddeevDilog (Real.pi * b ^ 2) (-I * x) := by
  have hs : 0 < Real.pi * b := mul_pos Real.pi_pos hb
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hc : Real.pi * min b b⁻¹ / 2 =
      Real.pi * b * (min 1 (Real.pi / (Real.pi * b ^ 2)) / 2) := by
    have h1 : min b b⁻¹ = b * min 1 (Real.pi / (Real.pi * b ^ 2)) := by
      rw [mul_min_of_nonneg _ _ hb.le, mul_one]
      congr 1
      field_simp
    rw [h1]
    ring
  rw [faddeevPhi_eq hb (by rw [ofReal_im, abs_zero]; positivity), faddeevDilog, hc]
  congr 1
  set c : ℝ := min 1 (Real.pi / (Real.pi * b ^ 2)) / 2
  have h := Measure.integral_comp_mul_left
    (fun t : ℝ => phiKernel b ((x / (2 * Real.pi * b) : ℝ) : ℂ) (t + (Real.pi * b * c : ℝ) * I))
    (Real.pi * b)
  rw [abs_of_pos (inv_pos.2 hs), eq_comm, inv_smul_eq_iff₀ hs.ne', ← integral_smul] at h
  rw [h, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t => ?_)
  have e : ((Real.pi * b * t : ℝ) : ℂ) + (Real.pi * b * c : ℝ) * I =
      Real.pi * b * (t + c * I) := by
    push_cast
    ring
  have e1 : -2 * I * ((x / (2 * Real.pi * b) : ℝ) : ℂ) * (Real.pi * b * (t + c * I)) =
      -I * x * (t + c * I) := by
    push_cast
    field_simp
  have e2 : (b : ℂ) * (Real.pi * b * (t + c * I)) =
      ((Real.pi * b ^ 2 : ℝ) : ℂ) * (t + c * I) := by
    push_cast
    ring
  have e3 : Real.pi * b * (t + c * I) / (b : ℂ) = Real.pi * (t + c * I) := by
    field_simp
  simp only [phiKernel]
  rw [e, e1, e2, e3, real_smul, ofReal_mul]
  generalize (t : ℂ) + c * I = w
  simp only [div_eq_mul_inv, mul_inv]
  field_simp

/-- The two forms of the quantum dilogarithm of Fock and Goncharov on the line agree. -/
theorem fockGoncharovDilog_eq_fockGoncharovPhiLine (ħ x : ℝ) :
    (fockGoncharovDilog ħ x : ℂ) = fockGoncharovPhiLine ħ x := by
  rcases lt_or_ge 0 ħ with hħ | hħ
  · have hb := Real.sqrt_pos.2 hħ
    have h := faddeevPhi_eq_faddeevDilog hb x
    rw [Real.sq_sqrt hħ.le] at h
    have h1 : (fockGoncharovDilog ħ x : ℂ) = (faddeevDilog (Real.pi * ħ) (-I * x))⁻¹ := by
      rw [fockGoncharovDilog, dif_pos hħ]
      rfl
    have h2 : fockGoncharovPhiLine ħ x =
        star (faddeevPhi (Real.sqrt ħ) ((x / (2 * Real.pi * Real.sqrt ħ) : ℝ) : ℂ)) := by
      simp [fockGoncharovPhiLine, faddeevPhiLine, hb.ne']
    rw [h1, h2, ← h, inv_def, normSq_eq_norm_sq, norm_faddeevPhi_real hb]
    simp
  · simp [fockGoncharovDilog, not_lt.2 hħ, fockGoncharovPhiLine, faddeevPhiLine,
      Real.sqrt_eq_zero_of_nonpos hħ]

end SharedLemmasB
