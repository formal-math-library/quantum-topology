/-
The Seiberg-Witten equations on the product as traces of first derivatives.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowField
import Canon.Lemmas.SeibergWitten.VortexSurface.Symbol

/-!
# The equations as traces

The Dirac operator and the self-dual part of the curvature on the product of the line with a closed
framed three-manifold are traces of the first derivatives, up to terms of order zero.

## Main results

* `SeibergWitten.VortexSurface.exists_norm_pathDirac_sub_le`: the Dirac operator.
* `SeibergWitten.VortexSurface.exists_abs_inner_pathCurvature_sub_le`: the curvature.
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))

include hn

/-- **The Dirac operator** is a trace of the covariant derivatives, up to terms of order zero. -/
theorem exists_norm_pathDirac_sub_le : ∃ C, 0 ≤ C ∧ ∀ (A φ : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y),
    ‖pathDirac he u A φ t y - ∑ k, star (unit k) * spinorDeriv he u A φ t y (unit k)‖ ≤
      C * ‖φ t y‖ := by
  have hN : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => imQ (direction he u y) :=
    imQCLM.contMDiff.comp hn
  have hB (i : Fin 3) := isCompact_univ.exists_bound_of_continuousOn
    (contMDiff_spinCoeff (he := he) i).continuous.continuousOn
  have hB' (i : Fin 3) := isCompact_univ.exists_bound_of_continuousOn
    ((contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hN).continuous.mul
      hN.continuous).continuousOn
  choose B hB using hB
  choose B' hB' using hB'
  refine ⟨∑ i, (|B i| + |B' i|), by positivity, fun A φ t y => ?_⟩
  have h1 : pathDirac he u A φ t y - ∑ k, star (unit k) * spinorDeriv he u A φ t y (unit k) =
      -(1 / 2 : ℝ) • ∑ i, imQ (Pi.single i 1) * (spinCoeff he i y * φ t y - φ t y *
        (frameDeriv e i (fun y => imQ (direction he u y)) y * imQ (direction he u y))) := by
    have h2 : ∑ k, star (unit k) * ((1 / 2 * ⟪A t y, unit k⟫) • (φ t y * imQ (direction he u y))) =
        (1 / 2 : ℝ) • (star (A t y) * φ t y * imQ (direction he u y)) := by
      conv_rhs => rw [← sum_inner_smul_unit (A t y), star_sum, Finset.sum_mul, Finset.sum_mul,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Quaternion.star_smul, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, smul_smul, mul_assoc]
    have h3 : ∑ k, star (unit k) * pathDeriv e φ t y (unit k) =
        deriv (fun s => φ s y) t - ∑ i, imQ (Pi.single i 1) * frameDeriv e i (φ t) y := by
      have h4 (i : Fin 3) : star (unit i.succ) = -imQ (Pi.single i 1) := by
        have h5 : unit i.succ = imQ (Pi.single i 1) := by
          fin_cases i <;> ext <;> simp [unit, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
        rw [h5]
        ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
      have h5 : star (unit 0) = 1 := star_one _
      rw [Fin.sum_univ_succ, h5, one_mul, pathDeriv_unit_zero, sub_eq_add_neg,
        ← Finset.sum_neg_distrib]
      simp only [h4, pathDeriv_unit_succ, neg_mul]
    simp only [spinorDeriv, mul_sub, Finset.sum_sub_distrib, h2, h3]
    simp only [pathDirac, SeibergWitten.dirac, SeibergWitten.spinorDeriv, clifford, Pi.zero_apply,
      zero_div, zero_smul, sub_zero, mul_sub, mul_add, mul_smul_comm, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.smul_sum, ← mul_assoc]
    module
  rw [h1, norm_smul]
  have h2 (i : Fin 3) : ‖imQ (Pi.single i 1) * (spinCoeff he i y * φ t y - φ t y *
      (frameDeriv e i (fun y => imQ (direction he u y)) y * imQ (direction he u y)))‖ ≤
        (|B i| + |B' i|) * ‖φ t y‖ := by
    rw [norm_mul, norm_imQ (by simp), one_mul, add_mul]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((hB i y trivial).trans (le_abs_self _)) (norm_nonneg _)
    · rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hB' i y trivial).trans (le_abs_self _)) (norm_nonneg _)
  have h3 := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h2 i)
  rw [← Finset.sum_mul] at h3
  refine le_trans ?_ h3
  exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num)

/-- **The self-dual part of the curvature** is a trace of the derivatives, up to terms of order
zero. -/
theorem exists_abs_inner_pathCurvature_sub_le : ∃ C, 0 ≤ C ∧ ∀ (A : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y)
    (w : Fin 3 → ℝ), MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ])
      (fun p : ℝ × Y => A p.1 p.2) (t, y) → w ⬝ᵥ w = 1 →
        |⟪pathCurvature he u A t y, imQ w⟫ - ∑ k, ⟪pathDeriv e A t y (unit k), imQ w * unit k⟫| ≤
          C * (1 + ‖A t y‖) := by
  have hB (i j k : Fin 3) := isCompact_univ.exists_bound_of_continuousOn
    (contMDiff_structureFunction he i j k).continuous.continuousOn
  have hB' (i j : Fin 3) := isCompact_univ.exists_bound_of_continuousOn
    (contMDiff_areaComponent he hn i j).continuous.continuousOn
  choose B hB using hB
  choose B' hB' using hB'
  refine ⟨∑ k : Fin 3, (∑ l, |B (k + 1) (k + 2) l| + |B' (k + 1) (k + 2)|), by positivity,
    fun A t y w hA hw => ?_⟩
  have h1 : ⟪pathCurvature he u A t y, imQ w⟫ -
      ∑ k, ⟪pathDeriv e A t y (unit k), imQ w * unit k⟫ =
        -∑ k, w k * (∑ l, structureFunction he (k + 1) (k + 2) l y * imPart (A t y) l +
          areaComponent e (direction he u) (k + 1) (k + 2) y) := by
    have h2 : unit = ![1, imQ ![1, 0, 0], imQ ![0, 1, 0], imQ ![0, 0, 1]] := rfl
    rw [pathCurvature_eq hA, Fin.sum_univ_succ]
    simp only [pathDeriv_unit_zero, pathDeriv_unit_succ]
    simp [h2, Quaternion.inner_def, imQ_re, imQ_imI, imQ_imJ, imQ_imK, imPart, Fin.sum_univ_three]
    ring
  have h3 (k : Fin 3) : |w k| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one, ← hw, sq]
    exact Finset.single_le_sum (f := fun k => w k * w k) (fun _ _ => mul_self_nonneg _)
      (Finset.mem_univ k)
  have h4 (l : Fin 3) : |imPart (A t y) l| ≤ ‖A t y‖ := by
    refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [← real_inner_self_eq_norm_sq, Quaternion.inner_def]
    fin_cases l <;> simp [imPart] <;> nlinarith
  rw [h1, abs_neg, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (h3 k)).trans ((abs_add_le _ _).trans ?_)
  have h5 : |∑ l, structureFunction he (k + 1) (k + 2) l y * imPart (A t y) l| ≤
      (∑ l, |B (k + 1) (k + 2) l|) * ‖A t y‖ := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [abs_mul]
    exact mul_le_mul ((hB _ _ l y trivial).trans (le_abs_self _)) (h4 l) (abs_nonneg _)
      (abs_nonneg _)
  have h6 : |areaComponent e (direction he u) (k + 1) (k + 2) y| ≤ |B' (k + 1) (k + 2)| :=
    (hB' _ _ y trivial).trans (le_abs_self _)
  have h7 : 0 ≤ ∑ l, |B (k + 1) (k + 2) l| := by positivity
  nlinarith [norm_nonneg (A t y), abs_nonneg (B' (k + 1) (k + 2)),
    mul_nonneg (abs_nonneg (B' (k + 1) (k + 2))) (norm_nonneg (A t y))]

end SeibergWitten.VortexSurface
