/-
The components of the linearised Seiberg-Witten equations on the product.
-/
import Canon.Lemmas.SeibergWitten.LargeField.Holomorphic
import Canon.Lemmas.SeibergWitten.VortexSurface.ErrorSum
import Canon.Lemmas.SeibergWitten.VortexSurface.Gauge
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The components of the linearised equations

The second component of the linearised Seiberg-Witten equations is the linearised Dirac equation.
The first one contains the gauge condition in the real part and the variation of the curvature in
the imaginary part.

## Main results

* `SeibergWitten.VortexSurface.pathHessian_snd_eq`: the Dirac equation.
* `SeibergWitten.VortexSurface.pathHessian_fst_eq`: the first component.
* `SeibergWitten.VortexSurface.pathHessian_fst_im`: the equation for the curvature.
-/

open Manifold FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {A φ : ℝ → Y → ℍ[ℝ]} {V : ℝ → Y → SpinorPair}

/-- The second component of the linearised equations. -/
theorem pathHessian_snd_eq {t : ℝ} {y : Y} (hV : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3))
      𝓘(ℝ, SpinorPair) (fun p : ℝ × Y => V p.1 p.2) (t, y)) :
    (pathHessian he u 1 A φ V t y).snd = pathDirac he u A (fun t y => (V t y).snd) t y +
      (V t y).fst * φ t y * imQ (direction he u y) := by
  rw [pathHessian_snd hV, pathDirac]
  have h1 (i : Fin 3) : pathDeriv e (fun t y => (V t y).snd) t y (unit i.succ) =
      frameDeriv e i (fun y => (V t y).snd) y := by
    fin_cases i <;> simp [pathDeriv, unit]
  have h2 : pathDeriv e (fun t y => (V t y).snd) t y (unit 0) =
      deriv (fun s => (V s y).snd) t := by simp [pathDeriv, unit]
  have h3 : (A t y).im - ((1 * (A t y).re : ℝ) : ℍ[ℝ]) = -star (A t y) := by
    ext <;> simp
  simp only [h1, h2, h3, one_smul, neg_mul, smul_neg, mul_assoc]
  abel

/-- The first component of the linearised equations. -/
theorem pathHessian_fst_eq {t : ℝ} {y : Y} (hV : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3))
      𝓘(ℝ, SpinorPair) (fun p : ℝ × Y => V p.1 p.2) (t, y)) :
    (pathHessian he u 1 A φ V t y).fst =
      ∑ k, unit k * pathDeriv e (fun t y => (V t y).fst) t y (unit k) +
        (sliceTerm u 0 he y (V t y)).fst -
          (V t y).snd * imQ (direction he u y) * star (φ t y) := by
  have h1 (k : Fin 4) : (unit k).im + ((1 * (unit k).re : ℝ) : ℍ[ℝ]) = unit k := by
    rw [one_mul, add_comm, Quaternion.re_add_im]
  rw [pathHessian_fst hV, star_mul, star_imQ, neg_mul, mul_neg, ← mul_assoc, ← sub_eq_add_neg]
  simp only [h1]

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
  (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
  (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => V p.1 p.2)

include hu hu0 hA hφ hV in
/-- The first component of the linearised equations is the variation of the curvature. -/
theorem pathHessian_fst_im (t : ℝ) (y : Y) : (pathHessian he u 1 A φ V t y).fst.im =
    (1 / 2 : ℝ) • (pathCurvature he u (fun t y => A t y - 2 * star (V t y).fst) t y -
      pathCurvature he u A t y) -
        ((V t y).snd * imQ (direction he u y) * star (φ t y)).im := by
  have h1 := congrArg WithLp.fst (pathError_add (he := he) hu hu0 hA hφ hV 0 t y rfl)
  have h2 (w : Fin 3 → ℝ) : (imQ w).im = imQ w := by
    rw [← Quaternion.sub_re_self, imQ_re, Quaternion.coe_zero, sub_zero]
  have h3 (P : ℝ → Y → ℍ[ℝ]) : (pathCurvature he u P t y).im = pathCurvature he u P t y := h2 _
  simp only [pathError, pathQuadratic, WithLp.add_fst, WithLp.toLp_fst, Quaternion.im_add,
    Quaternion.im_smul, Quaternion.im_sub, h2, h3, Pi.zero_apply] at h1
  set n := imQ (direction he u y) with hn
  have h4 (q : ℍ[ℝ]) : (q * n * star q).im = q * n * star q := by
    have h5 : star (q * n * star q) = -(q * n * star q) := by
      simp only [star_mul, star_star, hn, star_imQ, mul_assoc, mul_neg, neg_mul]
    rw [← Quaternion.sub_re_self, Quaternion.star_eq_neg.1 h5, Quaternion.coe_zero, sub_zero]
  have h5 : (φ t y + (V t y).snd) * n * star (φ t y + (V t y).snd) =
      φ t y * n * star (φ t y) + (V t y).snd * n * star (V t y).snd +
        (2 : ℝ) • ((V t y).snd * n * star (φ t y)).im := by
    have h6 : (2 : ℝ) • ((V t y).snd * n * star (φ t y)).im =
        (V t y).snd * n * star (φ t y) - star ((V t y).snd * n * star (φ t y)) := by
      generalize (V t y).snd * n * star (φ t y) = x
      ext <;> simp <;> exact two_mul _
    rw [h6]
    simp only [star_mul, star_star, hn, star_imQ, star_add]
    noncomm_ring
  rw [h5, h4, h4] at h1
  linear_combination (norm := module) -h1

end SeibergWitten.VortexSurface
