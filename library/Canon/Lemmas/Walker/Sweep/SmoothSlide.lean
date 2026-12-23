/-
Sliding in SU(2) is smooth in the matrix entries.
-/
import Canon.Lemmas.Walker.Sweep.Moebius
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic

/-!
# Sliding is smooth

The entries of `slide t A` are a smooth function of `t` and of the entries of `A`, and this function
extends smoothly to all matrices.

## Main result

* `ComparisonTheorems.Walker.Sweep.exists_contDiff_slide`
-/

open Matrix SU2Rep
open scoped ComplexConjugate ContDiff

noncomputable section

namespace ComparisonTheorems.Walker.Sweep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℂ}

/-- The square of the absolute value of a smooth function is smooth. -/
theorem contDiff_normSq (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun z => Complex.normSq (f z) := by
  simp only [Complex.normSq_apply]
  exact ((Complex.reCLM.contDiff.comp hf).mul (Complex.reCLM.contDiff.comp hf)).add
    ((Complex.imCLM.contDiff.comp hf).mul (Complex.imCLM.contDiff.comp hf))

/-- **Sliding is smooth.**  Let `T` and the matrix entries `e` be smooth functions, such that `e` is
never the entry of a matrix `A` for which `1 + T A` is not invertible.  Then the entries of
`slide T A` are given by a smooth function as well. -/
theorem exists_contDiff_slide {T : E → ℝ} {e : E → Fin 2 → Fin 2 → ℂ} (hT : ContDiff ℝ ∞ T)
    (he : ContDiff ℝ ∞ e) (h : ∀ z, T z ^ 2 = 1 → e z 0 0 ≠ -T z) :
    ∃ F : E → Fin 2 → Fin 2 → ℂ, ContDiff ℝ ∞ F ∧ ∀ (z : E) (A : specialUnitaryGroup (Fin 2) ℂ),
      (e z = fun p q => A.1 p q) → F z = fun p q => (slide (T z) A).1 p q := by
  have h0 : ContDiff ℝ ∞ fun z => e z 0 0 := contDiff_pi.1 (contDiff_pi.1 he 0) 0
  have h1 : ContDiff ℝ ∞ fun z => e z 0 1 := contDiff_pi.1 (contDiff_pi.1 he 0) 1
  have hTc : ContDiff ℝ ∞ fun z => (T z : ℂ) := Complex.ofRealCLM.contDiff.comp hT
  let D : E → ℝ := fun z =>
    Complex.normSq (1 + T z * e z 0 0) + T z ^ 2 * Complex.normSq (e z 0 1) +
      (1 - Complex.normSq (e z 0 0) - Complex.normSq (e z 0 1)) ^ 2
  have hD : ContDiff ℝ ∞ D := ((contDiff_normSq (contDiff_const.add (hTc.mul h0))).add
    ((hT.pow 2).mul (contDiff_normSq h1))).add
      (((contDiff_const.sub (contDiff_normSq h0)).sub (contDiff_normSq h1)).pow 2)
  have hD0 : ∀ z, D z ≠ 0 := by
    intro z hz
    have p1 := Complex.normSq_nonneg (1 + T z * e z 0 0)
    have p2 := mul_nonneg (sq_nonneg (T z)) (Complex.normSq_nonneg (e z 0 1))
    have p3 := sq_nonneg (1 - Complex.normSq (e z 0 0) - Complex.normSq (e z 0 1))
    have hz' : Complex.normSq (1 + T z * e z 0 0) + T z ^ 2 * Complex.normSq (e z 0 1) +
      (1 - Complex.normSq (e z 0 0) - Complex.normSq (e z 0 1)) ^ 2 = 0 := hz
    have q1 : (T z : ℂ) * e z 0 0 = -1 :=
      eq_neg_of_add_eq_zero_right (Complex.normSq_eq_zero.1 (by linarith))
    have q2 : T z ^ 2 * Complex.normSq (e z 0 1) = 0 := by linarith
    have q3 : 1 - Complex.normSq (e z 0 0) - Complex.normSq (e z 0 1) = 0 :=
      pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    have hT0 : T z ≠ 0 := fun h0 => by simp [h0] at q1
    have q4 : Complex.normSq (e z 0 1) = 0 := (mul_eq_zero.1 q2).resolve_left (pow_ne_zero 2 hT0)
    have q5 : T z ^ 2 = 1 := by
      have := congrArg Complex.normSq q1
      rw [Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_neg, Complex.normSq_one,
        show Complex.normSq (e z 0 0) = 1 by linarith, mul_one, ← sq] at this
      exact this
    refine h z q5 ?_
    have hT2 : (T z : ℂ) ^ 2 = 1 := by exact_mod_cast q5
    linear_combination (T z : ℂ) * q1 - e z 0 0 * hT2
  let P : E → ℂ := fun z =>
    (2 * T z * (1 + T z * (e z 0 0).re) + (1 - T z ^ 2) * e z 0 0) * (D z : ℂ)⁻¹
  let Q : E → ℂ := fun z => (1 - T z ^ 2) * e z 0 1 * (D z : ℂ)⁻¹
  have hDc : ContDiff ℝ ∞ fun z => (D z : ℂ) := Complex.ofRealCLM.contDiff.comp hD
  have hDc0 : ∀ z, (D z : ℂ) ≠ 0 := fun z => Complex.ofReal_ne_zero.2 (hD0 z)
  have hre : ContDiff ℝ ∞ fun z => ((e z 0 0).re : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp h0)
  have hP : ContDiff ℝ ∞ P := (((contDiff_const.mul hTc).mul (contDiff_const.add (hTc.mul hre))).add
    ((contDiff_const.sub (hTc.pow 2)).mul h0)).mul (hDc.inv hDc0)
  have hQ : ContDiff ℝ ∞ Q := ((contDiff_const.sub (hTc.pow 2)).mul h1).mul (hDc.inv hDc0)
  refine ⟨fun z => !![P z, Q z; -conj (Q z), conj (P z)], ?_, fun z A hA => ?_⟩
  · refine contDiff_pi.2 fun p => contDiff_pi.2 fun q => ?_
    fin_cases p <;> fin_cases q
    · exact hP
    · exact hQ
    · exact (Complex.conjCLE.contDiff.comp hQ).neg
    · exact Complex.conjCLE.contDiff.comp hP
  · obtain ⟨-, -, hn⟩ := (mem_specialUnitaryGroup_fin_two_iff A.1).1 A.2
    have hn' : Complex.normSq (A.1 0 0) + Complex.normSq (A.1 0 1) = 1 := by exact_mod_cast hn
    have e0 : e z 0 0 = A.1 0 0 := by rw [hA]
    have e1 : e z 0 1 = A.1 0 1 := by rw [hA]
    have hd : D z = slideDet (T z) A := by
      show Complex.normSq (1 + T z * e z 0 0) + T z ^ 2 * Complex.normSq (e z 0 1) +
        (1 - Complex.normSq (e z 0 0) - Complex.normSq (e z 0 1)) ^ 2 = _
      rw [e0, e1, Complex.normSq_add, Complex.normSq_mul, Complex.normSq_ofReal, slideDet,
        halfTrace]
      simp
      linear_combination (T z ^ 2 - 1 + Complex.normSq (A.1 0 0) + Complex.normSq (A.1 0 1)) * hn'
    have hd0 : slideDet (T z) A ≠ 0 := hd ▸ hD0 z
    obtain ⟨h11, h10, -⟩ :=
      (mem_specialUnitaryGroup_fin_two_iff (slide (T z) A).1).1 (slide (T z) A).2
    have r0 : P z = (slide (T z) A).1 0 0 := by
      rw [slide_apply_zero_zero hd0, div_eq_mul_inv]
      simp only [P, hd, e0]
      rfl
    have r1 : Q z = (slide (T z) A).1 0 1 := by
      rw [slide_apply_zero_one hd0, div_eq_mul_inv]
      simp only [Q, hd, e1]
    funext p q
    fin_cases p <;> fin_cases q
    · exact r0
    · exact r1
    · exact (congrArg (fun w => -conj w) r1).trans h10.symm
    · exact (congrArg conj r0).trans h11.symm

end ComparisonTheorems.Walker.Sweep
