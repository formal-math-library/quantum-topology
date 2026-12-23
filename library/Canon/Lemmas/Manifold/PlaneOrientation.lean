/-
Local diffeomorphisms of the plane which keep the orientation.
-/
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.RingTheory.Complex

/-!
# Orientation of the plane

## Main results

* `Manifold.det_fderiv_pos_of_hasDerivAt`, `Manifold.det_fderiv_comp_pos`: holomorphic maps and
  composites of maps which keep the orientation.
* `Manifold.det_fderiv_pos`: local diffeomorphisms of the plane which lift a holomorphic map near
  one point keep the orientation.
-/

open scoped Manifold ContDiff Topology
open Filter

namespace Manifold

/-- The real Jacobian of a holomorphic map is positive where its derivative is not zero. -/
theorem det_fderiv_pos_of_hasDerivAt {f : ℂ → ℂ} {c z : ℂ} (hf : HasDerivAt f c z) (hc : c ≠ 0) :
    0 < (fderiv ℝ f z).det := by
  have h : (fderiv ℝ f z : ℂ →ₗ[ℝ] ℂ) = Algebra.lmul ℝ ℂ c := by
    rw [hf.complexToReal_fderiv.fderiv]
    ext; simp
  rw [ContinuousLinearMap.det, h, ← Algebra.norm_apply, Algebra.norm_complex_apply]
  exact Complex.normSq_pos.2 hc

/-- The Jacobian of a composite is positive where those of the two maps are. -/
theorem det_fderiv_comp_pos {f g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℝ g (f z))
    (hf : DifferentiableAt ℝ f z) (h1 : 0 < (fderiv ℝ g (f z)).det) (h2 : 0 < (fderiv ℝ f z).det) :
    0 < (fderiv ℝ (g ∘ f) z).det := by
  rw [fderiv_comp z hg hf]
  exact lt_of_lt_of_eq (mul_pos h1 h2) (LinearMap.det_comp _ _).symm

/-- **Local diffeomorphisms of the plane keep the orientation** if they lift a holomorphic map near
one point. -/
theorem det_fderiv_pos {f F G : ℂ → ℂ} (hf : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f) {w₀ a b : ℂ}
    (hF : HasDerivAt F a (f w₀)) (hG : HasDerivAt G b w₀) (hb : b ≠ 0) (h : F ∘ f =ᶠ[𝓝 w₀] G)
    (w : ℂ) : 0 < (fderiv ℝ f w).det := by
  have h0 : ContDiff ℝ ∞ f := hf.contMDiff.contDiff
  have h1 (w : ℂ) : (fderiv ℝ f w).det ≠ 0 := by
    let e : ℂ ≃L[ℝ] ℂ := (hf w).mfderivToContinuousLinearEquiv (by simp)
    have h2 : (e : ℂ →L[ℝ] ℂ) = fderiv ℝ f w := mfderiv_eq_fderiv
    rw [← h2]
    exact (LinearEquiv.isUnit_det' e.toLinearEquiv).ne_zero
  have h2 : 0 < (fderiv ℝ f w₀).det := by
    have h3 (v : ℂ) : a * fderiv ℝ f w₀ v = b * v := by
      have h4 := (hF.complexToReal_fderiv.comp w₀
        (h0.differentiable (by simp) w₀).hasFDerivAt).congr_of_eventuallyEq h.symm
      simpa using congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (h4.unique hG.complexToReal_fderiv)
    have h4 := congrArg LinearMap.det (LinearMap.ext h3 :
      Algebra.lmul ℝ ℂ a ∘ₗ (fderiv ℝ f w₀ : ℂ →ₗ[ℝ] ℂ) = Algebra.lmul ℝ ℂ b)
    rw [LinearMap.det_comp, ← Algebra.norm_apply, ← Algebra.norm_apply,
      Algebra.norm_complex_apply, Algebra.norm_complex_apply] at h4
    exact pos_of_mul_pos_right (h4 ▸ Complex.normSq_pos.2 hb) (Complex.normSq_nonneg a)
  by_contra h3
  obtain ⟨w', h4⟩ := mem_range_of_exists_le_of_exists_ge
    (ContinuousLinearMap.continuous_det.comp (h0.continuous_fderiv (by simp)))
    ⟨w, not_lt.1 h3⟩ ⟨w₀, h2.le⟩
  exact h1 w' h4

end Manifold
