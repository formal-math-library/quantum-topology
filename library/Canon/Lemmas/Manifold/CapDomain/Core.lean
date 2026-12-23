/-
First lemmas: planar domains bounded by caps.
-/
import Canon.Lemmas.Manifold.CapDomain.Basic

/-!
# Planar domains bounded by caps: first lemmas
-/

open Set Function Filter Metric Complex
open scoped ContDiff Topology ComplexConjugate

noncomputable section

namespace Manifold

/-- A real linear map of the plane multiplies areas by its determinant. -/
theorem complexCross_map (L : ℂ →L[ℝ] ℂ) (z w : ℂ) :
    complexCross (L z) (L w) = L.det * complexCross z w := by
  have h : ∀ v : ℂ, L v = v.re • L 1 + v.im • L Complex.I := fun v => by
    conv_lhs => rw [show v = v.re • (1 : ℂ) + v.im • Complex.I by apply Complex.ext <;> simp]
    rw [map_add, map_smul, map_smul]
  rw [det_eq_complexCross, h z, h w]
  simp only [complexCross, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
    smul_eq_mul]
  ring

end Manifold
