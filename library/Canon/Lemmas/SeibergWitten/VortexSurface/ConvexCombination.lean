/-
Convex combinations of fields that nearly solve the Seiberg-Witten equations.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Estimates
import Canon.Lemmas.SeibergWitten.VortexSurface.PathCalculus
import Canon.Lemmas.SeibergWitten.VortexSurface.VortexError

/-!
# Convex combinations of connections and spinors

If two pairs of a connection and a spinor are close, then the error of a convex combination in the
Seiberg-Witten equations on the product is nearly the convex combination of the errors.

## Main result

* `SeibergWitten.VortexSurface.norm_pathError_add_smul_le`
-/

open Manifold MonopoleFloer SeibergWitten.LargeField SeibergWitten.VortexLine Set
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
include hn1

/-- **The error of convex combinations** of connections and spinors. -/
theorem norm_pathError_add_smul_le {w : ℝ → Y → Fin 3 → ℝ} {χ : ℝ → Y → ℝ}
    {A A' φ φ' : ℝ → Y → ℍ[ℝ]} {t : ℝ} {y : Y}
    (hχ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) (fun p : ℝ × Y => χ p.1 p.2) (t, y))
    (hA : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => A p.1 p.2) (t, y))
    (hA' : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => A' p.1 p.2) (t, y))
    (hφ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => φ p.1 p.2) (t, y))
    (hφ' : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => φ' p.1 p.2) (t, y))
    (h : χ t y ∈ Icc 0 1) {d : ℝ} (hd : d = ‖A' t y - A t y‖ + ‖φ' t y - φ t y‖) :
    ‖pathError he u w (fun t y => A t y + χ t y • (A' t y - A t y))
        (fun t y => φ t y + χ t y • (φ' t y - φ t y)) t y‖ ≤
      (1 - χ t y) * ‖pathError he u w A φ t y‖ + χ t y * ‖pathError he u w A' φ' t y‖ +
        4 * ‖pathGradient e χ t y‖ * d + d ^ 2 := by
  have hψ := hφ'.sub hφ
  -- the curvature
  have h1 := pathCurvature_add_smul (he := he) (u := u) hA hA' hχ
  -- the Dirac operator
  have h2 : pathDirac he u (fun t y => A t y + χ t y • (A' t y - A t y))
      (fun t y => φ t y + χ t y • (φ' t y - φ t y)) t y = (1 - χ t y) • pathDirac he u A φ t y +
        χ t y • pathDirac he u A' φ' t y + (star (pathGradient e χ t y) * (φ' t y - φ t y) +
          (χ t y * (1 - χ t y) / 2) •
            (star (A' t y - A t y) * (φ' t y - φ t y) * imQ (direction he u y))) := by
    have h3 := pathDirac_add (he := he) (u := u) (P := A) (χ := fun s z => φ' s z - φ s z) hφ hψ
    simp only [add_sub_cancel] at h3
    rw [pathDirac_eq_sub A (fun t y => A t y + χ t y • (A' t y - A t y)),
      pathDirac_add (χ := fun s z => χ s z • (φ' s z - φ s z)) hφ (hχ.smul hψ),
      pathDirac_smul (φ := fun s z => φ' s z - φ s z) hχ hψ,
      pathDirac_eq_sub A A' φ', h3, add_sub_cancel_left, Quaternion.star_smul]
    simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_sub]
    module
  -- the quadratic term
  have h3 : (φ t y + χ t y • (φ' t y - φ t y)) * imQ (direction he u y) *
      star (φ t y + χ t y • (φ' t y - φ t y)) =
        (1 - χ t y) • (φ t y * imQ (direction he u y) * star (φ t y)) +
          χ t y • (φ' t y * imQ (direction he u y) * star (φ' t y)) - (χ t y * (1 - χ t y)) •
            ((φ' t y - φ t y) * imQ (direction he u y) * star (φ' t y - φ t y)) := by
    simp only [star_add, star_sub, Quaternion.star_smul, mul_add, add_mul, mul_sub, sub_mul,
      smul_mul_assoc, mul_smul_comm, smul_sub]
    module
  have h4 : pathError he u w (fun t y => A t y + χ t y • (A' t y - A t y))
      (fun t y => φ t y + χ t y • (φ' t y - φ t y)) t y =
        (1 - χ t y) • pathError he u w A φ t y + χ t y • pathError he u w A' φ' t y +
          (WithLp.toLp 2 ((1 / 2 : ℝ) • ((χ t y * (1 - χ t y)) • ((φ' t y - φ t y) *
              imQ (direction he u y) * star (φ' t y - φ t y)) -
                (pathGradient e χ t y * star (A' t y - A t y)).im), 0) +
            WithLp.toLp 2 (0, star (pathGradient e χ t y) * (φ' t y - φ t y) +
              (χ t y * (1 - χ t y) / 2) •
                (star (A' t y - A t y) * (φ' t y - φ t y) * imQ (direction he u y)))) := by
    rw [pathError, h1, h2, h3]
    refine (WithLp.equiv 2 _).injective (Prod.ext ?_ ?_)
    · simp [pathError]
      module
    · simp [pathError]
  rw [h4]
  set a := A' t y - A t y
  set ψ := φ' t y - φ t y
  set G := pathGradient e χ t y
  have hc : 0 ≤ χ t y * (1 - χ t y) ∧ χ t y * (1 - χ t y) ≤ 1 :=
    ⟨mul_nonneg h.1 (sub_nonneg.2 h.2), mul_le_one₀ h.2 (sub_nonneg.2 h.2) (by linarith [h.1])⟩
  have h5 : ‖(1 / 2 : ℝ) • ((χ t y * (1 - χ t y)) • (ψ * imQ (direction he u y) * star ψ) -
      (G * star a).im)‖ ≤ 1 / 2 * (‖ψ‖ * ‖ψ‖ + ‖G‖ * ‖a‖) := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    refine mul_le_mul_of_nonneg_left (norm_sub_le_of_le ?_ ((norm_im_le _).trans_eq ?_))
      (by norm_num)
    · rw [norm_smul, Real.norm_of_nonneg hc.1, norm_mul, norm_mul, norm_star, norm_imQ (hn1 y),
        mul_one]
      exact mul_le_of_le_one_left (by positivity) hc.2
    · rw [norm_mul, norm_star]
  have h6 : ‖star G * ψ + (χ t y * (1 - χ t y) / 2) •
      (star a * ψ * imQ (direction he u y))‖ ≤ ‖G‖ * ‖ψ‖ + 1 / 2 * (‖a‖ * ‖ψ‖) := by
    refine norm_add_le_of_le (by rw [norm_mul, norm_star]) ?_
    rw [norm_smul, Real.norm_of_nonneg (by linarith [hc.1]), norm_mul, norm_mul, norm_star,
      norm_imQ (hn1 y), mul_one]
    exact mul_le_mul_of_nonneg_right (by linarith [hc.2]) (by positivity)
  refine (norm_add_le_of_le (norm_add_le_of_le (norm_smul_le _ _) (norm_smul_le _ _))
    (norm_add_le_of_le ((WithLp.norm_toLp_fst 2 _ _ _).trans_le h5)
      ((WithLp.norm_toLp_snd 2 _ _ _).trans_le h6))).trans ?_
  rw [Real.norm_of_nonneg h.1, Real.norm_of_nonneg (sub_nonneg.2 h.2), hd]
  nlinarith [norm_nonneg a, norm_nonneg ψ, mul_nonneg (norm_nonneg a) (norm_nonneg ψ),
    mul_nonneg (norm_nonneg G) (norm_nonneg ψ), mul_nonneg (norm_nonneg G) (norm_nonneg a)]

end SeibergWitten.VortexSurface
