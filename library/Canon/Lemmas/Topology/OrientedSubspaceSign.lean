import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Orientation

/-!
# The side of an oriented subspace with respect to a family of linear forms

For `n` linear forms `φ₁, …, φₙ` on a real vector space and a subspace `W` with an orientation,
the sign of the determinant of the matrix `(φᵢ (cⱼ))` is the same for all bases `c` of `W` in
the orientation, and opposite orientations give opposite signs; for every basis there are forms
for which the determinant is `1`.
-/

namespace Submodule

open Matrix

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ} {W : Submodule ℝ E}

/-- The determinant of the values of `n` linear forms on the vectors of a basis of a subspace:
changing the basis multiplies it by the determinant of the change of basis. -/
theorem det_forms_basis (φ : Fin n → E →ₗ[ℝ] ℝ) (c c' : Module.Basis (Fin n) ℝ W) :
    det (of fun i j => φ i (c' j)) = det (of fun i j => φ i (c j)) * c.det c' := by
  rw [Module.Basis.det_apply, ← det_mul]
  congr 1
  ext i j
  rw [mul_apply]
  simp only [of_apply, Module.Basis.toMatrix_apply]
  have h : (c' j : E) = ∑ k, c.repr (c' j) k • (c k : E) := by
    conv_lhs => rw [← c.sum_repr (c' j)]
    rw [AddSubmonoidClass.coe_finsetSum]
    rfl
  rw [h, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul, mul_comm]

/-- Two bases of a subspace with the same orientation lie on the same side of `n` linear
forms: the determinants of the matrices of values are positive together. -/
theorem det_forms_pos_iff_of_orientation_eq (φ : Fin n → E →ₗ[ℝ] ℝ)
    {c c' : Module.Basis (Fin n) ℝ W} (h : c.orientation = c'.orientation) :
    0 < det (of fun i j => φ i (c' j)) ↔ 0 < det (of fun i j => φ i (c j)) := by
  rw [det_forms_basis φ c c']
  exact mul_pos_iff_of_pos_right ((Module.Basis.orientation_eq_iff_det_pos c c').1 h)

/-- Two bases of a subspace with opposite orientations do not lie on the same side of `n`
linear forms. -/
theorem not_det_forms_pos_of_orientation_eq_neg (φ : Fin n → E →ₗ[ℝ] ℝ)
    {c c' : Module.Basis (Fin n) ℝ W} (h : c'.orientation = -c.orientation)
    (hc : 0 < det (of fun i j => φ i (c j))) : ¬ 0 < det (of fun i j => φ i (c' j)) := by
  rw [det_forms_basis φ c c']
  intro h'
  have h0 : 0 < c.det c' := (pos_iff_pos_of_mul_pos h').1 hc
  have h2 : c.orientation = c'.orientation := (Module.Basis.orientation_eq_iff_det_pos c c').2 h0
  rw [h] at h2
  exact Module.Ray.ne_neg_self _ h2

/-- For every basis of a subspace there are linear forms on the whole space that restrict to
its coordinates: the matrix of their values on the basis is the identity. -/
theorem exists_forms_det_basis_eq_one (c : Module.Basis (Fin n) ℝ W) :
    ∃ φ : Fin n → E →ₗ[ℝ] ℝ, det (of fun i j => φ i (c j)) = 1 := by
  obtain ⟨g, hg⟩ := W.subtype.exists_leftInverse_of_injective (ker_subtype W)
  refine ⟨fun i => (c.coord i).comp g, ?_⟩
  have h : (of fun i j => ((c.coord i).comp g) (c j : E)) = (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    have h1 : g (c j : E) = c j := LinearMap.congr_fun hg (c j)
    rw [of_apply, LinearMap.comp_apply, h1, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply, one_apply]
    exact if_congr eq_comm rfl rfl
  rw [h, det_one]

end Submodule
