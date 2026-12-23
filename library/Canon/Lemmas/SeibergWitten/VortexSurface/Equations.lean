/-
The Seiberg-Witten equations on the product of the line with a three-manifold in quaternions.
-/
import Canon.Lemmas.SeibergWitten.LargeField.Laplacian
import Canon.Lemmas.SeibergWitten.VortexSurface.Field

/-!
# The Seiberg-Witten equations on the product

A path of one-forms with a component along the line is a quaternion at each point. In this language
the equations of a path in any gauge are the Dirac equation and the equation of the self-dual part
of the curvature.

## Main results

* `SeibergWitten.VortexSurface.timeDeriv_add_gradient_add_orbitDirection`: the equations.
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b : Y → Fin 3 → ℝ} {r : ℝ}
  {P φ : ℝ → Y → ℍ[ℝ]}

/-- **The Seiberg-Witten equations on the product** in quaternions. -/
theorem timeDeriv_add_gradient_add_orbitDirection
    (hP : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => P p.1 p.2) (t : ℝ) :
    timeDeriv 1 (fun s => ((fun y => imPart (P s y), φ s) : MonopoleFloer.Field Y)) t +
        gradient he u (perturbation v b r) (fun y => imPart (P t y), φ t) +
        orbitDirection he u (fun y => imPart (P t y), φ t) (fun y => (P t y).re / 2) =
      (fun y => imPart (pathCurvature he u P t y - φ t y * imQ (direction he u y) * star (φ t y) +
        r • imQ (v y) - imQ (b y)), pathDirac he u P φ t) := by
  refine Prod.ext (funext fun y => funext fun k => ?_) (funext fun y => ?_)
  · have hPt : DifferentiableAt ℝ (fun s => P s y) t :=
      (hP.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by simp) t
    have h1 : (iteratedDeriv 1 (fun s => imPart (P s y)) t) k =
        deriv (fun s => imPart (P s y) k) t := by
      have h := imVecCLM.hasFDerivAt.comp_hasDerivAt t hPt.hasDerivAt
      rw [iteratedDeriv_one]
      exact (congrFun h.deriv k).trans (hasDerivAt_pi.1 h k).deriv.symm
    have h2 : frameDeriv e k (fun y => (P t y).re / 2) y =
        frameDeriv e k (fun y => (P t y).re) y / 2 := by
      have h3 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (P t y).re) y := by
        have h4 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (P t) :=
          hP.comp (contMDiff_const.prodMk contMDiff_id)
        simpa [Function.comp_def, Quaternion.inner_def] using
          ((innerSL ℝ (1 : ℍ[ℝ])).contMDiff.comp h4).mdifferentiableAt (x := y) (by simp)
      simpa [div_eq_inv_mul] using frameDeriv_clm_apply e k ((2 : ℝ)⁻¹ • .id ℝ ℝ) h3
    have h3 (q : ℍ[ℝ]) (w : Fin 3 → ℝ) : imPart (q * imQ w * star q) k =
        2 * (quadratic w q (Pi.single k 1)).im := by
      rw [two_mul_quadratic_im, ← imQ_spinorVector]
      fin_cases k <;> rfl
    have h4 (a b c d : ℍ[ℝ]) : imPart (a - b + c - d) k =
        imPart a k - imPart b k + imPart c k - imPart d k := by
      fin_cases k <;> simp [imPart]
    have h5 (w : Fin 3 → ℝ) : imPart (imQ w) k = w k := by fin_cases k <;> rfl
    have h6 (w : Fin 3 → ℝ) : imPart (r • imQ w) k = r * w k := by rw [← imQ_smul, h5]; rfl
    change iteratedDeriv 1 (fun s => imPart (P s y)) t k + (_ - _ + (r * v y k - b y k)) +
      -2 * frameDeriv e k (fun y => (P t y).re / 2) y = imPart (_ - _ + _ - _) k
    rw [h1, h2, h4, h3, h5, h6, pathCurvature, h5]
    ring
  · change iteratedDeriv 1 (fun s => φ s y) t + (-dirac he u y _ _ _ + 0) +
      ((P t y).re / 2) • spinorSMul _ Complex.I (φ t y) = deriv (fun s => φ s y) t - _ - _
    rw [dirac_eq_add, iteratedDeriv_one, spinorSMul_I, spinorSMul_I, clifford]
    have h2 : star (P t y) = ((P t y).re : ℍ[ℝ]) - imQ (imPart (P t y)) := by
      ext <;> simp [imPart, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    rw [h2, sub_mul, sub_mul, smul_sub, mul_assoc ((P t y).re : ℍ[ℝ]), Quaternion.coe_mul_eq_smul]
    module

end SeibergWitten.VortexSurface
