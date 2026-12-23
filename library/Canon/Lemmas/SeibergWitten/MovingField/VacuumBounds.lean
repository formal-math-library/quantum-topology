/-
Bounds for a vacuum and for the two parts of a spinor.
-/
import Canon.Lemmas.SeibergWitten.MovingField.Bochner

/-!
# Bounds for a vacuum

The length of a vacuum and its Laplacian are bounded in terms of the bound for its derivatives.

## Main results

* `SeibergWitten.MovingField.exists_abs_flatLaplacian_le`: the Laplacian of the square of the length
  of a vacuum.
* `SeibergWitten.MovingField.norm_secondPart_sq_le`: the size of the part of a spinor across the
  vacuum.
-/

open Complex EmbeddedContact SeibergWitten.ZeroLine
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.MovingField

variable {κ D : ℝ} {c : ℂ × ℂ → ℝ} {w s t α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}
  {U : Set (ℂ × ℂ)} {p : ℂ × ℂ}

theorem gradientSq_nonneg (η : ℂ × ℂ → ℂ) : 0 ≤ gradientSq A η p :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The Laplacian is bounded by the second derivative. -/
theorem norm_flatLaplacian_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ × ℂ → E) (p : ℂ × ℂ) : ‖flatLaplacian f p‖ ≤ 4 * ‖iteratedFDeriv ℝ 2 f p‖ := by
  have h1 (i : Fin 4) : ‖fderiv ℝ (fderiv ℝ f) p (axis i) (axis i)‖ ≤ ‖iteratedFDeriv ℝ 2 f p‖ := by
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
    simpa [norm_axis] using (fderiv ℝ (fderiv ℝ f) p).le_opNorm₂ (axis i) (axis i)
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => h1 i).trans (by simp))

namespace IsVacuumOn

theorem pos (h : IsVacuumOn D U s t) (hp : p ∈ U) : 0 < D := by
  have h1 := h.one_le p hp
  have h2 : 0 ≤ ‖s p‖ ^ 2 + ‖t p‖ ^ 2 := by positivity
  by_contra! h3
  nlinarith

theorem norm_sq_le (h : IsVacuumOn D U s t) (hp : p ∈ U) : ‖s p‖ ^ 2 + ‖t p‖ ^ 2 ≤ 2 * D ^ 2 := by
  have h0 := h.norm_iteratedFDeriv_le p hp 0 (by norm_num)
  simp only [norm_iteratedFDeriv_zero] at h0
  have h1 := pow_le_pow_left₀ (norm_nonneg _) h0.1 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h0.2 2
  linarith

theorem contDiffOn_norm_sq (h : IsVacuumOn D U s t) :
    ContDiffOn ℝ ∞ (fun q => ‖s q‖ ^ 2 + ‖t q‖ ^ 2) U :=
  (h.contDiffOn_fst.norm_sq ℝ).add (h.contDiffOn_snd.norm_sq ℝ)

theorem contDiffOn_defect (h : IsVacuumOn D U s t) (hα : IsSolutionOn κ c w U A α β) :
    ContDiffOn ℝ ∞ (defect s t α β) U :=
  h.contDiffOn_norm_sq.sub
    ((hα.contDiffOn_first.norm_sq ℝ).add (hα.contDiffOn_second.norm_sq ℝ))

theorem contDiffOn_secondPart (h : IsVacuumOn D U s t) (hα : IsSolutionOn κ c w U A α β) :
    ContDiffOn ℝ ∞ (secondPart s t α β) U :=
  (h.contDiffOn_fst.mul hα.contDiffOn_second).sub (h.contDiffOn_snd.mul hα.contDiffOn_first)

end IsVacuumOn

/-- The Laplacian of the square of the length of a vacuum is bounded. -/
theorem exists_abs_flatLaplacian_le (D : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ {U : Set (ℂ × ℂ)}
    {s t : ℂ × ℂ → ℂ}, IsVacuumOn D U s t → ∀ p ∈ U,
      |flatLaplacian (fun q => ‖s q‖ ^ 2 + ‖t q‖ ^ 2) p| ≤ C := by
  have hψ : ContDiff ℝ ∞ fun z : ℂ × ℂ => ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 :=
    (contDiff_fst.norm_sq ℝ).add (contDiff_snd.norm_sq ℝ)
  obtain ⟨C, hC⟩ := exists_norm_iteratedFDeriv_le hψ.contDiffOn D
  refine ⟨4 * |C| + 1, by positivity, fun hs p hp => ?_⟩
  have h := (norm_flatLaplacian_le (fun q => ‖_‖ ^ 2 + ‖_‖ ^ 2) p).trans
    (mul_le_mul_of_nonneg_left ((hC hs).2 p hp 2 (by norm_num)) (by norm_num))
  exact h.trans (by linarith [le_abs_self C])

/-- The size of the part of a spinor across the vacuum. -/
theorem norm_secondPart_sq_le :
    ‖secondPart s t α β p‖ ^ 2 ≤ (‖s p‖ ^ 2 + ‖t p‖ ^ 2) * (‖α p‖ ^ 2 + ‖β p‖ ^ 2) := by
  have h := norm_sub_le (s p * β p) (t p * α p)
  rw [norm_mul, norm_mul] at h
  have h1 := pow_le_pow_left₀ (norm_nonneg _) h 2
  simp only [secondPart]
  nlinarith [sq_nonneg (‖s p‖ * ‖α p‖ - ‖t p‖ * ‖β p‖)]

end SeibergWitten.MovingField
