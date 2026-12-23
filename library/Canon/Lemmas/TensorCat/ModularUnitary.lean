import Canon.Lemmas.ModularData.TwistOrder
import Canon.Lemmas.ModularData.Unitary
import Canon.Lemmas.TensorCat.AndersonMooreVafa
import Canon.Lemmas.TensorCat.ModularRelations
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Unitarity of the S-matrix and the T-matrix of a modular category

For a modular category over an algebraically closed field of characteristic zero the twists of
the simple objects are roots of unity (Vafa's theorem).  Over the complex numbers this makes
the T-matrix unitary, and the S-matrix divided by a square root of the sum of the squares of
the dimensions of the simple objects is unitary as well.

* `TensorCat.IsModular.exists_twistScalar_pow_eq_one`: the twists are roots of unity.
* `TensorCat.IsModular.inv_smul_sMatrix_mem_unitaryGroup`: the normalised S-matrix is unitary.
* `TensorCat.IsModular.tMatrix_mem_unitaryGroup`: the T-matrix is unitary.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace TensorCat

section Vafa

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)]

/-- Vafa's theorem for a modular category over an algebraically closed field of characteristic
zero: the twist of every simple object is a root of unity. -/
theorem IsModular.exists_twistScalar_pow_eq_one {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ)
    (a : SimpleClass C) : ∃ n : ℕ, 0 < n ∧ twistScalar k θ a.out ^ n = 1 := by
  have := h.1.1
  have hr : IsRibbon θ := h.1.2
  have hb := fun z : SimpleClass C => IsLocallyFinite.bijective_algebraMap_end k z.out
  let T : SimpleClass C → kˣ := fun x => Units.mk0 _ (twistScalar_out_ne_zero k θ x)
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq
    (∑ x : SimpleClass C, ribbonScalarDim k θ x.out ^ 2) (n := 2) (by norm_num)
  have hamv : ∀ i j m r : SimpleClass C,
      (T i * T j * T m * T r) ^ (∑ p : SimpleClass C,
          fusionCoeff k i.out j.out p.out * fusionCoeff k p.out m.out r.out)
        = ∏ p : SimpleClass C, T p ^ (fusionCoeff k i.out j.out p.out
              * fusionCoeff k p.out m.out r.out
            + fusionCoeff k i.out m.out p.out * fusionCoeff k j.out p.out r.out
            + fusionCoeff k j.out m.out p.out * fusionCoeff k i.out p.out r.out) := by
    intro i j m r
    apply Units.ext
    have := amv_equation k θ hr.1 (fun x => twistScalar k θ x.out)
      (fun x => (twistScalar_smul_id k θ (hb x)).symm) i j m r
    simpa [T, Units.coe_prod] using this
  have key := (ModularData.orderOf_pos_and_isIntegral_pow_five_div_of_amv
    (N := fun x y z : SimpleClass C => fusionCoeff k x.out y.out z.out)
    (dual := SimpleClass.dual k) (one := SimpleClass.unit k C)
    (d := fun x => ribbonScalarDim k θ x.out) (T := T)
    (h.isUnit_det_sMatrix k) (SimpleClass.dual_involutive k) (SimpleClass.fusionCoeff_dual_unit k)
    (SimpleClass.fusionCoeff_dual_frobenius k) (fun x y z => fusionCoeff_comm k x.out y.out z.out)
    (sMatrix_mul_sMatrix k θ hr.1) (sMatrix_symm k θ) (sMatrix_unit_right k θ)
    (hr.sMatrix_dual_dual k) (fun x => ribbonScalarDim_ne_zero k θ x.out)
    (hr.ribbonScalarDim_dual_out k) (ribbonScalarDim_unit_out k θ hr.1) hamv hδ a).1
  refine ⟨orderOf (T a), key, ?_⟩
  have hpow : ((T a) ^ orderOf (T a) : kˣ).val = 1 := by rw [pow_orderOf_eq_one]; rfl
  rwa [Units.val_pow_eq_pow_val] at hpow

end Vafa

section Complex

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Fintype (SimpleClass C)]
  [DecidableEq (SimpleClass C)]

/-- The S-matrix of a modular category over `ℂ`, divided by a square root `D` of the sum of
the squares of the dimensions of the simple objects, is unitary.  Both signs of the square
root are allowed. -/
theorem IsModular.inv_smul_sMatrix_mem_unitaryGroup {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular ℂ θ) {D : ℂ}
    (hD : D ^ 2 = ∑ x : SimpleClass C, ribbonScalarDim ℂ θ x.out ^ 2) :
    D⁻¹ • sMatrix ℂ θ ∈ Matrix.unitaryGroup (SimpleClass C) ℂ := by
  have := h.1.1
  have hr : IsRibbon θ := h.1.2
  exact ModularData.inv_smul_S_mem_unitaryGroup
    (N := fun x y z : SimpleClass C => fusionCoeff ℂ x.out y.out z.out)
    (dual := SimpleClass.dual ℂ) (one := SimpleClass.unit ℂ C)
    (d := fun x => ribbonScalarDim ℂ θ x.out)
    (h.isUnit_det_sMatrix ℂ) (SimpleClass.dual_involutive ℂ) (SimpleClass.fusionCoeff_dual_unit ℂ)
    (SimpleClass.fusionCoeff_dual_frobenius ℂ) (fun x y z => fusionCoeff_comm ℂ x.out y.out z.out)
    (sMatrix_mul_sMatrix ℂ θ hr.1) (sMatrix_symm ℂ θ) (sMatrix_unit_right ℂ θ)
    (fun x => ribbonScalarDim_ne_zero ℂ θ x.out)
    (hr.ribbonScalarDim_dual_out ℂ) (ribbonScalarDim_unit_out ℂ θ hr.1) hD

/-- The T-matrix of a modular category over `ℂ`, the diagonal matrix of the inverses of the
twists of the simple objects, is unitary. -/
theorem IsModular.tMatrix_mem_unitaryGroup {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular ℂ θ) :
    tMatrix ℂ θ ∈ Matrix.unitaryGroup (SimpleClass C) ℂ := by
  refine ModularData.diagonal_mem_unitaryGroup_of_pow_eq_one fun a => ?_
  obtain ⟨n, hn, ha⟩ := h.exists_twistScalar_pow_eq_one ℂ a
  exact ⟨n, hn, by rw [inv_pow, ha, inv_one]⟩

end Complex

end TensorCat
