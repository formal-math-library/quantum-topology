/-
The product of the two Gauss sums.
-/
import Canon.Lemmas.TensorCat.ModularRelations

/-!
# The product of the two Gauss sums

## Main results

* `TensorCat.IsModular.gaussSum_mul_gaussSum`: `τ⁺ τ⁻ = dim C` in a modular category
  (Etingof–Gelaki–Nikshych–Ostrik, Proposition 8.15.4).
-/

universe w v u

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

section Field

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

variable {k} in
/-- In a pre-modular category the Gauss sum is the sum `∑ θ_X^ε · dim(X)^2` over the classes of
simple objects. -/
theorem IsPremodular.gaussSum_eq {θ : 𝟭 C ≅ 𝟭 C} (h : IsPremodular k θ) (ε : ℤˣ) :
    gaussSum k θ ε = gaussSumAux k θ ε :=
  if_pos h

end Field

section Modular

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- Proposition 8.15.4 of Etingof–Gelaki–Nikshych–Ostrik: in a modular category over an
algebraically closed field the product of the two Gauss sums is the dimension of the category,
`τ⁺ τ⁻ = dim C`. -/
theorem IsModular.gaussSum_mul_gaussSum {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ) :
    gaussSum k θ 1 * gaussSum k θ (-1) = premodularDim k θ := by
  classical
  rw [h.1.gaussSum_eq, h.1.gaussSum_eq]
  have := h.1.1
  have hr : IsRibbon θ := h.1.2
  obtain ⟨hfin, -⟩ := h.2
  have := Fintype.ofFinite (SimpleClass C)
  have hdet : IsUnit (sMatrix k θ).det := h.isUnit_det_sMatrix k
  rw [gaussSumAux_eq_sum, gaussSumAux_eq_sum, h.1.premodularDim_eq_sum k]
  simp only [Units.val_one, zpow_one, Units.val_neg, zpow_neg]
  exact ModularData.gaussSum_mul_gaussSum (N := fun x y z : SimpleClass C =>
      fusionCoeff k x.out y.out z.out) (dual := SimpleClass.dual k) (one := SimpleClass.unit k C)
    (d := fun x => ribbonScalarDim k θ x.out) (θ := fun x => twistScalar k θ x.out)
    hdet (SimpleClass.dual_involutive k)
    (SimpleClass.fusionCoeff_dual_frobenius k) (fun x y z => fusionCoeff_comm k x.out y.out z.out)
    (sMatrix_mul_sMatrix k θ hr.1) (sMatrix_symm k θ) (sMatrix_unit_right k θ)
    (fun x => ribbonScalarDim_ne_zero k θ x.out)
    (hr.ribbonScalarDim_dual_out k) (ribbonScalarDim_unit_out k θ hr.1)
    (hr.1.twistScalar_mul_twistScalar_mul_sMatrix k)
    (hr.1.twistScalar_unit_out k) (twistScalar_out_ne_zero k θ)

end Modular

end TensorCat
