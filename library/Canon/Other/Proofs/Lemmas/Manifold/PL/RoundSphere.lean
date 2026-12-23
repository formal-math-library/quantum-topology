import Canon.Other.Proofs.Lemmas.Manifold.PL.PLBall
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The piecewise-linear sphere is round

Radial projection identifies the boundary of the cube with the unit sphere of Euclidean space.
-/

noncomputable section

open Set Metric

namespace Canon

/-- The piecewise-linear sphere projected radially onto the round one. -/
def plSphereHomeomorph (n : ℕ) :
    plSphere n ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 where
  toFun x := ⟨‖WithLp.toLp 2 (x : Fin (n + 1) → ℝ)‖⁻¹ • WithLp.toLp 2 (x : Fin (n + 1) → ℝ),
    mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (by
      simpa using ne_zero_of_mem_unit_sphere ⟨x.1, plSphere_eq_sphere n ▸ x.2⟩))⟩
  invFun v := ⟨‖(v : EuclideanSpace ℝ (Fin (n + 1))).ofLp‖⁻¹ •
      (v : EuclideanSpace ℝ (Fin (n + 1))).ofLp, by
    rw [plSphere_eq_sphere, mem_sphere_zero_iff_norm]
    exact norm_smul_inv_norm (by simpa using ne_zero_of_mem_unit_sphere v)⟩
  left_inv x := by
    have h : ‖(x : Fin (n + 1) → ℝ)‖ = 1 :=
      mem_sphere_zero_iff_norm.1 (plSphere_eq_sphere n ▸ x.2)
    have h2 : 0 < ‖WithLp.toLp 2 (x : Fin (n + 1) → ℝ)‖ :=
      norm_pos_iff.2 fun h0 ↦ by
        rw [show (x : Fin (n + 1) → ℝ) = 0 by simpa using h0] at h
        simp at h
    refine Subtype.ext ?_
    simp only [WithLp.ofLp_smul, norm_smul, norm_inv, norm_norm, h, mul_one, inv_inv, smul_smul,
      mul_inv_cancel₀ h2.ne', one_smul]
  right_inv v := by
    have h : ‖(v : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := mem_sphere_zero_iff_norm.1 v.2
    have h2 : 0 < ‖(v : EuclideanSpace ℝ (Fin (n + 1))).ofLp‖ :=
      norm_pos_iff.2 (by simpa using ne_zero_of_mem_unit_sphere v)
    refine Subtype.ext ?_
    simp only [WithLp.toLp_smul, WithLp.toLp_ofLp, norm_smul, norm_inv, norm_norm, h, mul_one,
      inv_inv, smul_smul, mul_inv_cancel₀ h2.ne', one_smul]
  continuous_toFun := by
    have hc : Continuous fun x : plSphere n ↦ WithLp.toLp 2 (x : Fin (n + 1) → ℝ) :=
      (PiLp.continuous_toLp 2 _).comp continuous_subtype_val
    exact ((hc.norm.inv₀ fun x ↦ norm_ne_zero_iff.2 (by
      simpa using ne_zero_of_mem_unit_sphere ⟨x.1,
        plSphere_eq_sphere n ▸ x.2⟩)).smul hc).subtype_mk _
  continuous_invFun := by
    have hc : Continuous fun v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
        (v : EuclideanSpace ℝ (Fin (n + 1))).ofLp :=
      (PiLp.continuous_ofLp 2 _).comp continuous_subtype_val
    exact ((hc.norm.inv₀ fun v ↦ norm_ne_zero_iff.2 (by
      simpa using ne_zero_of_mem_unit_sphere v)).smul hc).subtype_mk _

end Canon
