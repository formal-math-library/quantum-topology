/-
The estimate near rigid paths.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.NearSolutions
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnVariation
import Canon.Lemmas.SeibergWitten.VortexSurface.HessianRules
import Canon.Lemmas.SeibergWitten.VortexSurface.MassiveEstimate
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombVelocity

/-!
# The estimate near rigid paths

The estimate of the linearised Seiberg-Witten equations at a rigid path of pairs holds at all paths
that some gauge transformations carry near it.

## Main result

* `SeibergWitten.VortexSurface.IsRigidWith.exists_near_le`
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [CompactSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

omit [T2Space Y] in
/-- **The estimate near a rigid path.** -/
theorem IsRigidWith.exists_near_le {m : ℕ} {W : Fin m → ℝ → Y → SpinorPair}
    (hW : ∀ i t y, (W i t y).snd = 0) {z : ℝ → MonopoleFloer.Field Y} (h : IsRigidWith he u W z)
    (hz : IsSmoothFamily z) :
    ∃ r > 0, ∃ K, 0 ≤ K ∧ ∀ (x : ℝ → MonopoleFloer.Field Y) (α : ℝ → Y → ℝ), IsSmoothFamily x →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => α p.1 p.2) →
      (let a (t : ℝ) := MonopoleFloer.gaugeField he u
          (fun y => Complex.exp (α t y * Complex.I)) (x t) - z t;
        ∀ t y, |deriv (fun s => α s y) t| ≤ r ∧ ‖(a t).1 y‖ ≤ r ∧ ‖(a t).2 y‖ ≤ r) →
      ∀ U : ℝ → Y → SpinorPair, IsTestField univ U → pathMean e U ≤
        K * (pathMean e (pathHessian he u 1 (fun t y => imQ ((x t).1 y)) (fun t => (x t).2) U) +
          ‖fun i => ∫ p : ℝ × Y, ⟪W i p.1 p.2, U p.1 p.2⟫ ∂(volume.prod (frameVolume e))‖) := by
  obtain ⟨K, hK⟩ := h.exists_le
  refine ⟨1 / (10 * (|K| + 1)), by positivity, 2 * (|K| + 1), by positivity,
    fun x α hx hα hr U hU => ?_⟩
  set r := 1 / (10 * (|K| + 1))
  have hU' := hU.turnVariation (he := he) hu0 hu hα
  set U' := turnVariation he u α U
  have h1 := hK U' hU'
  have h2 : pathMean e U' = pathMean e U := by simp only [pathMean, U', norm_turnVariation hu0]
  have h3 (i : Fin m) (t : ℝ) (y : Y) : ⟪W i t y, U' t y⟫ = ⟪W i t y, U t y⟫ := by
    simp [U', turnVariation, WithLp.prod_inner_apply, hW]
  simp only [h3, h2] at h1
  have hX : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => imQ ((x p.1).1 p.2) :=
    imQCLM.contMDiff.comp hx.1
  have hZ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => imQ ((z p.1).1 p.2) :=
    imQCLM.contMDiff.comp hz.1
  have h4 := IsTestField.pathHessian (he := he) (A := fun t y => imQ ((x t).1 y))
    (φ := fun t => (x t).2) hu hu0 hX hx.2 hU 1
  set F := pathHessian he u 1 (fun t y => imQ ((x t).1 y)) (fun t => (x t).2) U
  have h5 := (h4.turnVariation (he := he) hu0 hu hα).isCompactPath
  have h6 := (IsTestField.pathHessian (he := he) (A := fun t y => imQ ((z t).1 y))
    (φ := fun t => (z t).2) hu hu0 hZ hz.2 hU' 1).isCompactPath
  set G := pathHessian he u 1 (fun t y => imQ ((z t).1 y)) (fun t => (z t).2) U'
  have h7 (t : ℝ) (y : Y) : ‖G t y - turnVariation he u α F t y‖ ≤ 5 * r * ‖U' t y‖ := by
    obtain ⟨h7, h8, h9⟩ := hr t y
    have hαt : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (α t) := hα.comp (contMDiff_const.prodMk contMDiff_id)
    have h10 : imQ ((z t).1 y) - (imQ ((x t).1 y) - 2 * pathGradient e α t y) =
        2 * ((deriv (fun s => α s y) t : ℝ) : ℍ[ℝ]) - imQ ((MonopoleFloer.gaugeField he u
          (fun y => Complex.exp (α t y * Complex.I)) (x t) - z t).1 y) := by
      rw [Prod.fst_sub, gaugeField_exp_fst (he := he) hαt, pathGradient_eq, two_mul, two_mul]
      ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
      all_goals ring
    have h11 : G t y = turnVariation he u α F t y + fieldTerm 1 (direction he u y)
        (imQ ((z t).1 y) - (imQ ((x t).1 y) - 2 * pathGradient e α t y)) ((z t).2 y - spinorSMul
          (direction he u y) (Complex.exp (α t y * Complex.I)) ((x t).2 y)) (U' t y) := by
      rw [← pathHessian_turnVariation (he := he) hu0 hu hα hU]
      exact pathHessian_eq_add _ _ _ _
    rw [h11, add_sub_cancel_left]
    refine (norm_fieldTerm_le (.inl rfl) (dotProduct_direction_self he u (hu0 y)) _ _ _).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [h10, norm_sub_rev]
    refine (add_le_add h9 ((norm_sub_le _ _).trans
      (add_le_add (b := 2 * r) (d := 2 * r) ?_ ?_))).trans_eq (by ring)
    · rw [two_mul]
      refine (norm_add_le _ _).trans ?_
      rw [Quaternion.norm_coe, Real.norm_eq_abs]
      linarith
    · exact (VortexLine.norm_imQ_le _).trans (mul_le_mul_of_nonneg_left h8 zero_le_two)
  have h8 := (h6.sub h5).pathMean_add_le he h5
  have h9 := hU'.isCompactPath.pathMean_le_mul he (by positivity : 0 ≤ 5 * r) h7
  have h10 : pathMean e (turnVariation he u α F) = pathMean e F := by
    simp only [pathMean, norm_turnVariation hu0]
  simp only [sub_add_cancel, h10] at h8
  rw [h2] at h9
  set J := ‖fun i => ∫ p : ℝ × Y, ⟪W i p.1 p.2, U p.1 p.2⟫ ∂(volume.prod (frameVolume e))‖
  have h11 : (|K| + 1) * (5 * r) = 1 / 2 := by
    simp only [r]
    field_simp
    norm_num
  have h12 : pathMean e U ≤ (|K| + 1) * (pathMean e G + J) :=
    h1.trans (mul_le_mul_of_nonneg_right ((le_abs_self K).trans (by linarith))
      (add_nonneg (pathMean_nonneg _) (norm_nonneg _)))
  have h13 := mul_le_mul_of_nonneg_left (h8.trans (add_le_add_left h9 _))
    (by positivity : 0 ≤ |K| + 1)
  have h14 : (|K| + 1) * (5 * r * pathMean e U + pathMean e F) =
      1 / 2 * pathMean e U + (|K| + 1) * pathMean e F := by
    rw [← h11]
    ring
  linarith

end SeibergWitten.VortexSurface
