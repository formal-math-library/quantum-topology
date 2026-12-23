/-
Derivatives of sections with limits.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.PathDerivs
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Derivatives of sections with ends

A section over `ℝ × Y` with a limit for large times has bounded derivatives for positive times. The
lengths of the normal vectors do not depend on the direction of time.

## Main results

* `SeibergWitten.VortexSurface.norm_normalVector_neg_time`
* `SeibergWitten.VortexSurface.HasEnd.exists_norm_pathDerivs_le`
-/

open Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {σ : ℝ → Y → ℍ[ℝ]} {w : Y → ℍ[ℝ]}

/-- Normal vectors after a change of the direction of time. -/
theorem norm_normalVector_neg_time (t : ℝ) (y : Y) (a : ℍ[ℝ]) :
    ‖normalVector e (fun t => σ (-t)) t y a‖ = ‖normalVector e σ (-t) y a‖ := by
  have h : normalVector e (fun t => σ (-t)) t y a = -star (normalVector e σ (-t) y a) := by
    have h1 : pathDeriv e (fun t => σ (-t)) t y (unit 0) = -pathDeriv e σ (-t) y (unit 0) := by
      rw [pathDeriv_unit_zero, pathDeriv_unit_zero, deriv_comp_neg (fun t => σ t y)]
    have h2 (k : Fin 3) : pathDeriv e (fun t => σ (-t)) t y (unit k.succ) =
        pathDeriv e σ (-t) y (unit k.succ) := by
      rw [pathDeriv_unit_succ, pathDeriv_unit_succ]
    have h3 : star (unit 0) = unit 0 := star_one _
    have h4 (k : Fin 3) : star (unit k.succ) = -unit k.succ :=
      Quaternion.star_eq_neg.2 (by fin_cases k <;> rfl)
    simp only [normalVector, Fin.sum_univ_succ (n := 3), h1, h2, star_add, star_sum,
      Quaternion.star_smul, h3, h4, inner_neg_left, neg_smul, smul_neg, Finset.sum_neg_distrib,
      neg_add, neg_neg]
  rw [h, norm_neg, norm_star]

/-- **The derivatives of a section with an end** are bounded for positive times. -/
theorem HasEnd.exists_norm_pathDerivs_le [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y]
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
    (hw : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ w)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (h : HasEnd e w σ)
    (l : List (Fin 4)) : ∃ C, ∀ t, 0 ≤ t → ∀ y, ‖pathDerivs e σ l t y‖ ≤ C := by
  obtain ⟨δ, hδ, h⟩ := h
  obtain ⟨C, hC⟩ := h l
  obtain ⟨D, hD⟩ := exists_norm_pathDerivs_const_le he hw l
  refine ⟨|C| + D, fun t ht y => ?_⟩
  have h1 := pathDerivs_add he (f := fun t y => σ t y - w y) (g := fun _ => w)
    (hσ.sub (hw.comp contMDiff_snd)) (hw.comp contMDiff_snd) l
  simp only [sub_add_cancel] at h1
  rw [h1]
  refine (norm_add_le _ _).trans (add_le_add ((hC t ht y).trans ?_) (hD t y))
  refine (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le).trans
    (mul_le_of_le_one_right (abs_nonneg C) (Real.exp_le_one_iff.2 ?_))
  exact neg_nonpos.2 (mul_nonneg hδ.le ht)

end SeibergWitten.VortexSurface
