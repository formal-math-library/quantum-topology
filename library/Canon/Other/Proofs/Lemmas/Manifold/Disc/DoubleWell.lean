import Canon.Other.Proofs.Lemmas.Manifold.Disc.Morse

/-!
# A Morse function with three critical points on the disc

`1 - (1 - x² - y²) (1/8 + x²)` has two minima and a saddle in the open disc and is constant `1`
on the rim.

## Main results

* `isMorseFunction_doubleWell`, `doubleWell_critical_iff`: the function is Morse, with critical
  points at `0` and `± √7 / 4`;
* `doubleWell_mem_Ioc`, `doubleWell_eq_one_iff`: its range and the level of the rim.
-/

open scoped Manifold ContDiff
open Function Set Complex

noncomputable section

namespace Canon.Manifold.CollaredDisc

/-- The double well `1 - (1 - x² - y²) (1/8 + x²)` on the disc. -/
def doubleWell (z : CollaredDisc) : ℝ :=
  1 - (1 - (val z).re ^ 2 - (val z).im ^ 2) * (1 / 8 + (val z).re ^ 2)

/-- The derivative of the double well on the plane. -/
def doubleWellDeriv (w : ℂ) : ℂ →L[ℝ] ℝ :=
  (4 * w.re ^ 3 + 2 * (w.re * w.im ^ 2) - 7 / 4 * w.re) • reCLM +
    (2 * (w.im * w.re ^ 2) + 1 / 4 * w.im) • imCLM

theorem hasFDerivAt_doubleWell (w : ℂ) :
    HasFDerivAt (fun w : ℂ ↦ 1 - (1 - w.re ^ 2 - w.im ^ 2) * (1 / 8 + w.re ^ 2))
      (doubleWellDeriv w) w := by
  have hre : HasFDerivAt (fun w : ℂ ↦ w.re) reCLM w := reCLM.hasFDerivAt
  have him : HasFDerivAt (fun w : ℂ ↦ w.im) imCLM w := imCLM.hasFDerivAt
  refine ((((hre.pow 2).const_sub 1).sub (him.pow 2)).mul
    ((hre.pow 2).const_add (1 / 8 : ℝ)) |>.const_sub 1).congr_fderiv ?_
  ext v
  simp [doubleWellDeriv]
  ring

theorem fderiv_doubleWell_eq_zero_iff (w : ℂ) :
    doubleWellDeriv w = 0 ↔ w.im = 0 ∧ (w.re = 0 ∨ w.re ^ 2 = 7 / 16) := by
  constructor
  · intro h
    have h₁ := DFunLike.congr_fun h 1
    have h₂ := DFunLike.congr_fun h I
    simp [doubleWellDeriv] at h₁ h₂
    have hy : w.im = 0 := by
      have : w.im * (2 * w.re ^ 2 + 1 / 4) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right (by positivity)
    refine ⟨hy, ?_⟩
    have : w.re * (4 * (w.re ^ 2 - 7 / 16)) = 0 := by
      rw [hy] at h₁
      linarith
    rcases mul_eq_zero.1 this with h | h
    · exact .inl h
    · exact .inr (by linarith)
  · rintro ⟨hy, hx | hx⟩
    · simp [doubleWellDeriv, hy, hx]
    · have : 4 * w.re ^ 3 - 7 / 4 * w.re = 0 := by
        rw [pow_succ, hx]
        ring
      simp [doubleWellDeriv, hy, this]

theorem doubleWell_critical_iff {z : CollaredDisc} :
    IsCriticalPoint ((𝓡 1).prod (𝓡∂ 1)) doubleWell z ↔
      (val z).im = 0 ∧ ((val z).re = 0 ∨ (val z).re ^ 2 = 7 / 16) := by
  rw [show doubleWell = (fun w : ℂ ↦ 1 - (1 - w.re ^ 2 - w.im ^ 2) * (1 / 8 + w.re ^ 2)) ∘ val
      from rfl,
    isCriticalPoint_comp_iff ((contMDiff_val z).mdifferentiableAt (by simp))
      (bijective_differential_val z).2 (hasFDerivAt_doubleWell _).differentiableAt,
    (hasFDerivAt_doubleWell _).fderiv, fderiv_doubleWell_eq_zero_iff]

theorem contDiff_doubleWell :
    ContDiff ℝ ∞ fun w : ℂ ↦ 1 - (1 - w.re ^ 2 - w.im ^ 2) * (1 / 8 + w.re ^ 2) :=
  contDiff_const.sub (((contDiff_const.sub (reCLM.contDiff.pow 2)).sub (imCLM.contDiff.pow 2)).mul
    (contDiff_const.add (reCLM.contDiff.pow 2)))

theorem isMorseFunction_doubleWell : IsMorseFunction ((𝓡 1).prod (𝓡∂ 1)) doubleWell := by
  refine ⟨contDiff_doubleWell.contMDiff.comp contMDiff_val, fun z hz ↦ ?_⟩
  obtain ⟨hy, hx⟩ := doubleWell_critical_iff.1 hz
  have hn : ‖val z‖ < 1 := by
    have h : ‖val z‖ ^ 2 = (val z).re ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hy]
      ring
    rcases hx with hx | hx
    · nlinarith [norm_nonneg (val z), hx ▸ h]
    · nlinarith [norm_nonneg (val z), hx ▸ h]
  rw [show doubleWell = (fun w : ℂ ↦ 1 - (1 - w.re ^ 2 - w.im ^ 2) * (1 / 8 + w.re ^ 2)) ∘ val
      from rfl]
  refine isNondegenerateCriticalPoint_comp (isInteriorPoint_of_norm_lt hn)
    ((contMDiff_val z).of_le (WithTop.coe_le_coe.2 le_top)) (bijective_differential_val z)
    (contDiff_doubleWell.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
    ((hasFDerivAt_doubleWell _).fderiv.trans ((fderiv_doubleWell_eq_zero_iff _).2 ⟨hy, hx⟩))
    fun u hu ↦ ?_
  have hre : HasFDerivAt (fun w : ℂ ↦ w.re) reCLM (val z) := reCLM.hasFDerivAt
  have him : HasFDerivAt (fun w : ℂ ↦ w.im) imCLM (val z) := imCLM.hasFDerivAt
  have hd := (((((hre.pow 3).const_mul (4 : ℝ)).add
    ((hre.mul (him.pow 2)).const_mul (2 : ℝ))).sub (hre.const_mul (7 / 4 : ℝ))).smul_const
      reCLM).add ((((him.mul (hre.pow 2)).const_mul (2 : ℝ)).add
        (him.const_mul (1 / 4 : ℝ))).smul_const imCLM)
  have hf : fderiv ℝ (fun w : ℂ ↦ 1 - (1 - w.re ^ 2 - w.im ^ 2) * (1 / 8 + w.re ^ 2)) =
      doubleWellDeriv := funext fun w ↦ (hasFDerivAt_doubleWell w).fderiv
  rw [hf, (show HasFDerivAt doubleWellDeriv _ (val z) from hd).fderiv] at hu
  have h₁ := hu 1
  have h₂ := hu I
  simp [hy] at h₁ h₂
  refine Complex.ext ?_ ?_
  · rcases hx with hx | hx
    · rw [hx] at h₁
      simp at h₁
      simpa using h₁
    · have : u.re * (7 / 2) = 0 := by linear_combination h₁ - 12 * u.re * hx
      simpa using this
  · have : u.im * (2 * (val z).re ^ 2 + 1 / 4) = 0 := by linarith
    simpa using (mul_eq_zero.1 this).resolve_right (by positivity)

theorem doubleWell_mem_Ioc (z : CollaredDisc) : doubleWell z ∈ Ioc (0 : ℝ) 1 := by
  have h := norm_val_le z
  have h' : (val z).re ^ 2 + (val z).im ^ 2 ≤ 1 := by
    have := pow_le_one₀ (n := 2) (norm_nonneg _) h
    rw [Complex.sq_norm, Complex.normSq_apply] at this
    linarith
  have hx := sq_nonneg (val z).re
  have hy := sq_nonneg (val z).im
  constructor <;> simp only [doubleWell] <;> nlinarith [sq_nonneg ((val z).re ^ 2 - 7 / 16)]

/-- The rim is the top level of the double well. -/
theorem doubleWell_eq_one_iff {z : CollaredDisc} :
    doubleWell z = 1 ↔ z ∈ collar '' {p | p.2 = 0} := by
  rw [← norm_val_sq_eq_one_iff, Complex.sq_norm, Complex.normSq_apply, doubleWell]
  have : 1 / 8 + (val z).re ^ 2 ≠ 0 := by positivity
  constructor <;> intro h
  · have h' : (1 - (val z).re ^ 2 - (val z).im ^ 2) * (1 / 8 + (val z).re ^ 2) = 0 := by linarith
    have := (mul_eq_zero.1 h').resolve_right this
    linarith
  · rw [show 1 - (val z).re ^ 2 - (val z).im ^ 2 = 0 by linarith]
    ring

/-- Two of the critical points lie between the heights `0` and `1`. -/
theorem not_subsingleton_critical_doubleWell :
    ¬ {z | IsCriticalPoint ((𝓡 1).prod (𝓡∂ 1)) doubleWell z ∧
      doubleWell z ∈ Ioo (0 : ℝ) 1}.Subsingleton := by
  intro h
  obtain ⟨s, hs₀, hs⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ^ 2 = 7 / 16 :=
    ⟨_, Real.sqrt_nonneg (7 / 16), Real.sq_sqrt (by norm_num)⟩
  have hn : ‖(s : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs₀]
    nlinarith
  have h0 : (⟨0, by simp⟩ : CollaredDisc) = ⟨(s : ℂ), hn⟩ := h
    ⟨doubleWell_critical_iff.2 ⟨by simp [val], .inl (by simp [val])⟩,
      by constructor <;> norm_num [doubleWell, val]⟩
    ⟨doubleWell_critical_iff.2 ⟨by simp [val], .inr (by simpa [val] using hs)⟩,
      by constructor <;> simp [doubleWell, val, hs] <;> norm_num⟩
  have := congrArg (fun z => (val z).re ^ 2) h0
  norm_num [val, hs] at this

end Canon.Manifold.CollaredDisc
