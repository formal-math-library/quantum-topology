/-
Contracting a semisimple topological theory along a separating node.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.DegreeZero

/-!
# The vector of a piece of a semisimple theory

A linear form contracted with the value of genus `g` at `w` along a node is its value at the
vector with coordinates `θ_a^(-g) ∏_l w_l(a)`.

## Main definitions

* `StableMappingClass.Moduli.Frame.handleVector g w`: this vector.

## Main results

* `sum_mul_tqftValue_dual`, `sum_tqftValue_mul_dual`: the contraction, on either side.
* `tqftValue_snoc_handleVector`: the value of a vector of a piece is the value of the whole.
-/

open Finset

noncomputable section

namespace StableMappingClass.Moduli.Frame

variable {M : ModuliIntersectionData.{1}} {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {F : UnitalCohFT M V} (f : Frame F) (g : ℕ) {n : ℕ}

/-- The vector with coordinates `θ_a^(-g) ∏_l w_l(a)`. -/
def handleVector (w : Fin n → V) : V :=
  f.coord.symm fun a => f.theta a ^ (-(g : ℤ)) * ∏ l, f.coord (w l) a

/-- Its coordinates. -/
theorem coord_handleVector (w : Fin n → V) (a : Fin f.rank) :
    f.coord (f.handleVector g w) a = f.theta a ^ (-(g : ℤ)) * ∏ l, f.coord (w l) a := by
  rw [handleVector, LinearEquiv.apply_symm_apply]

/-- The dual idempotents. -/
theorem dualBasis_eq_smul (i : Fin f.rank) :
    F.pairing.dualBasis F.pairing_nondegenerate f.basis i = (f.theta i)⁻¹ • f.basis i :=
  f.coord.injective <| funext fun a => by
    rw [coord_dualBasis, map_smul, Pi.smul_apply, coord_basis]
    split_ifs <;> simp

/-- A linear form in coordinates. -/
theorem map_eq_sum_coord (φ : V →ₗ[ℂ] ℂ) (u : V) :
    φ u = ∑ a, f.coord u a * φ (f.basis a) := by
  conv_lhs => rw [← f.basis.sum_repr u, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, smul_eq_mul, Frame.basis, Module.Basis.ofEquivFun_repr_apply]

/-- The contraction with the idempotents on the side of the form. -/
theorem sum_mul_tqftValue_dual (φ : V →ₗ[ℂ] ℂ) (w : Fin n → V) :
    ∑ i, φ (f.basis i) * f.tqftValue g
        (Fin.snoc w (F.pairing.dualBasis F.pairing_nondegenerate f.basis i)) =
      φ (f.handleVector g w) := by
  rw [f.map_eq_sum_coord φ (f.handleVector g w)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coord_handleVector, tqftValue, Fintype.sum_eq_single i]
  · simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, coord_dualBasis, if_true]
    rw [sub_eq_add_neg, zpow_add₀ (f.theta_ne_zero i), zpow_one]
    field_simp [f.theta_ne_zero i]
  · intro a ha
    simp [Fin.prod_univ_castSucc, coord_dualBasis, ha]

/-- The contraction with the idempotents on the side of the value. -/
theorem sum_tqftValue_mul_dual (φ : V →ₗ[ℂ] ℂ) (w : Fin n → V) :
    ∑ i, f.tqftValue g (Fin.snoc w (f.basis i)) *
        φ (F.pairing.dualBasis F.pairing_nondegenerate f.basis i) =
      φ (f.handleVector g w) := by
  rw [f.map_eq_sum_coord φ (f.handleVector g w)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coord_handleVector, f.dualBasis_eq_smul, map_smul, smul_eq_mul, tqftValue,
    Fintype.sum_eq_single i]
  · simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, coord_basis, if_true]
    rw [sub_eq_add_neg, zpow_add₀ (f.theta_ne_zero i), zpow_one]
    field_simp [f.theta_ne_zero i]
  · intro a ha
    simp [Fin.prod_univ_castSucc, coord_basis, ha]

/-- The value at two vectors. -/
theorem tqftValue_two (u w : V) :
    f.tqftValue g ![u, w] = ∑ a, f.theta a ^ (1 - (g : ℤ)) * f.coord u a * f.coord w a := by
  simp [tqftValue, Fin.prod_univ_two, mul_assoc]

/-- The value of a vector of a piece is the value of the whole. -/
theorem tqftValue_snoc_handleVector (g' : ℕ) (u : V) (w : Fin n → V) :
    f.tqftValue g ![u, f.handleVector g' w] = f.tqftValue (g + g') (Fin.snoc w u) := by
  rw [tqftValue_two, tqftValue]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, coord_handleVector]
  rw [show (1 - ((g + g' : ℕ) : ℤ)) = (1 - (g : ℤ)) + -(g' : ℤ) by push_cast; ring,
    zpow_add₀ (f.theta_ne_zero a)]
  ring

end StableMappingClass.Moduli.Frame
