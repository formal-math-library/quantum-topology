/-
The dimension of a pre-modular category is totally positive.
-/
import Canon.Lemmas.ModularData.Unitary
import Canon.Lemmas.TensorCat.ModularRelations

/-!
# The dimension of a pre-modular category is totally positive

Every homomorphism to the complex numbers maps the sum of the squares of the dimensions to a
positive number.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace TensorCat

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The dimension of a pre-modular category is totally positive**: in a pre-modular category
over an algebraically closed field, every homomorphism from the field to `ℂ` maps the sum of
the squares of the dimensions of the simple objects to a positive real number. -/
theorem IsPremodular.exists_pos_map_premodularDim (h : IsPremodular k θ) (φ : k →+* ℂ) :
    ∃ r : ℝ, 0 < r ∧ φ (premodularDim k θ) = (r : ℂ) := by
  classical
  have := h.1
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have := Fintype.ofFinite (SimpleClass C)
  have hr := h.2
  obtain ⟨r, hr0, hsum⟩ := ModularData.exists_pos_eq_sum_dim_sq
    (N := fun x y z : SimpleClass C => fusionCoeff k x.out y.out z.out)
    (dual := SimpleClass.dual k) (one := SimpleClass.unit k C)
    (S := (sMatrix k θ).map φ) (d := fun x => φ (ribbonScalarDim k θ x.out))
    (SimpleClass.dual_involutive k) (SimpleClass.fusionCoeff_dual_frobenius k)
    (fun x y z => fusionCoeff_comm k x.out y.out z.out)
    (fun x y z => by
      simp only [Matrix.map_apply]
      rw [← map_mul, sMatrix_mul_sMatrix k θ hr.1 x y z, map_mul, map_sum]
      congr 1
      exact Finset.sum_congr rfl fun w _ => by rw [map_mul, map_natCast])
    (fun x y => by simp only [Matrix.map_apply]; rw [sMatrix_symm k θ x y])
    (fun x => by simp only [Matrix.map_apply]; rw [sMatrix_unit_right k θ x])
    (fun x => by rw [hr.ribbonScalarDim_dual_out k x])
    (by rw [ribbonScalarDim_unit_out k θ hr.1, map_one])
  refine ⟨r, hr0, ?_⟩
  rw [h.premodularDim_eq_sum k, map_sum, ← hsum]
  exact Finset.sum_congr rfl fun a _ => map_pow _ _ _

end TensorCat
