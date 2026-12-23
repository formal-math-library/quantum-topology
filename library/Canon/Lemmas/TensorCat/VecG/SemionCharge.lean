import Canon.Lemmas.TensorCat.GaussSum
import Canon.Lemmas.TensorCat.ModularRep
import Canon.Lemmas.TensorCat.VecG.GaussSum

/-!
# The semion: modularity, Gauss sums and the phase of its central charge

For the cyclic abelian 3-cocycle of `i` on the group with two elements, the category of graded
vector spaces with twists `1` and `i` is the semion category.

* `TensorCat.VecG.isModular_twist_cyclic_two_I`: it is modular.
* `TensorCat.VecG.gaussSum_twist_cyclic_two_I`: its Gauss sums are `1 + i` and `1 - i`.
* `TensorCat.VecG.sqrt_premodularDim_twist_cyclic_two`: the positive root of its dimension is
  `√2`.
* `TensorCat.VecG.dualSMatrix_twist_zmod_two`: for every abelian 3-cocycle on the group with two
  elements the matrix `(s_{a^*, b})` is the S-matrix, every object being self-dual.
* `TensorCat.exp_two_pi_mul_div_eight_one`: `e^{2πi/8} = (1 + i) / √2`.
* `TensorCat.coe_one_ne_zero_addCircle_eight`: the class of `1` in `ℂ/8ℤ` is not `0`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory groupCohomology groupCohomology.mulAbelianCocycles₃

/-- The eighth root of unity `e^{2πi/8}` is `(1 + i) / √2`. -/
theorem exp_two_pi_mul_div_eight_one :
    Complex.exp (2 * Real.pi * Complex.I * 1 / 8) = (1 + Complex.I) / (Real.sqrt 2 : ℝ) := by
  have h := chargePhase_one
  rw [chargePhase_coe, Rat.cast_one] at h
  exact h

/-- The class of `1` in `ℂ/8ℤ` is not `0`. -/
theorem coe_one_ne_zero_addCircle_eight : ((1 : ℂ) : AddCircle (8 : ℂ)) ≠ 0 := by
  intro h
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at h
  obtain ⟨n, hn⟩ := h
  rw [zsmul_eq_mul] at hn
  have h1 : ((n * 8 : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by push_cast; exact hn
  have h2 : n * 8 = 1 := Int.cast_injective h1
  omega

namespace VecG

section ZModTwo

variable {k : Type*} [Field k] (ζ : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) kˣ)

/-- Every element of the group with two elements is its own inverse, so for every abelian
3-cocycle on it the matrix `(s_{a^*, b})` of the graded vector spaces is the S-matrix. -/
theorem dualSMatrix_twist_zmod_two : dualSMatrix k (twist ζ) = sMatrix k (twist ζ) := by
  funext a b
  obtain ⟨g, rfl⟩ := (simpleClassEquiv k (toCocycle ζ)).surjective a
  obtain ⟨h, rfl⟩ := (simpleClassEquiv k (toCocycle ζ)).surjective b
  have hg : g⁻¹ = g := by revert g; decide
  rw [sMatrix_twist, dualSMatrix, endScalar_sPairing_twist_rightDual_out, hg]

end ZModTwo

section Semion

variable (h₁ : Units.mk0 Complex.I Complex.I_ne_zero ^ (2 * 2) = 1)
  (h₂ : Units.mk0 Complex.I Complex.I_ne_zero ^ (2 * 2) = 1)

/-- The semion category is modular. -/
theorem isModular_twist_cyclic_two_I :
    IsModular ℂ (twist (cyclic (n := 2) (Units.mk0 Complex.I Complex.I_ne_zero) h₁ h₂)) := by
  refine (isModular_twist_cyclic_iff _ h₁ h₂).2 (orderOf_eq_prime ?_ fun h => ?_)
  · rw [← pow_mul]
    exact h₁
  · have h1 := congrArg Units.val h
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, Complex.I_sq, Units.val_one] at h1
    norm_num at h1

/-- The Gauss sums of the semion category are `1 + i` and `1 - i`. -/
theorem gaussSum_twist_cyclic_two_I :
    gaussSum ℂ (twist (cyclic (n := 2) (Units.mk0 Complex.I Complex.I_ne_zero) h₁ h₂)) 1 =
        1 + Complex.I ∧
      gaussSum ℂ (twist (cyclic (n := 2) (Units.mk0 Complex.I Complex.I_ne_zero) h₁ h₂)) (-1) =
        1 - Complex.I := by
  rw [gaussSum_twist_cyclic_two, gaussSum_twist_cyclic_two]
  constructor
  · simp
  · simp [sub_eq_add_neg]

/-- The positive square root of the dimension `2` of the semion category is `√2`. -/
theorem sqrt_premodularDim_twist_cyclic_two :
    Real.sqrt (premodularDim ℂ
      (twist (cyclic (n := 2) (Units.mk0 Complex.I Complex.I_ne_zero) h₁ h₂))).re =
      Real.sqrt 2 := by
  rw [premodularDim_twist_cyclic_two, Complex.re_ofNat]

end Semion

end VecG

end TensorCat
