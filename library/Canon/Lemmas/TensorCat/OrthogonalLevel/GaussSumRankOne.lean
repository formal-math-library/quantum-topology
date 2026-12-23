/-
The Gauss sum of the category of quantum `so(3)` at the level `3`.
-/
import Canon.Lemmas.QuantumInvariant.Sl2AdjointBraiding
import Canon.Lemmas.TensorCat.OrthogonalLevel.GaussSum
import Canon.Lemmas.Tilting.LowRank.Rank

/-!
# The Gauss sum of quantum `so(3)` at the level `3`

The Lie algebra `so(3)` is `sl₂`, and its level `3` is the level `6` of `sl₂`.  There the central
charge is `9/4`, so the sixteenth power of the Gauss sum is negative, as for `so(2n + 1)` at the
level `2n + 1`.

## Main results

* `TensorCat.OrthogonalLevel.eq_typeA_one`: the only simple Cartan datum of rank one.
* `TensorCat.OrthogonalLevel.exists_neg_gaussSum_pow_one`: the sixteenth power.
-/

open CategoryTheory MonoidalCategory
open QuantumGroup QuantumGroup.CartanDatum
open Tilting

namespace TensorCat.OrthogonalLevel

/-- The Cartan datum of a simple Lie algebra of rank one. -/
theorem eq_typeA_one {C : CartanDatum (Fin 1)} (hC : C.IsSimple) : C = typeA 1 := by
  obtain ⟨-, -, i, hi⟩ := hC
  obtain ⟨a, d, h2, hn, hd, hs⟩ := C
  obtain rfl : a = (typeA 1).cartan := by
    ext i j
    rw [Subsingleton.elim j i, h2, (typeA 1).cartan_diag]
  obtain rfl : d = (typeA 1).d := funext fun j => by
    rw [Subsingleton.elim j i]
    exact hi
  rfl

/-- The product of sines of type `A₁` has one factor. -/
theorem sinWeylProduct_typeA_one (ℓ : ℕ) (y : Fin 1 → ℤ) :
    (typeA 1).sinWeylProduct ℓ y = Real.sin (Real.pi * y 0 / ℓ) := by
  have hd : (typeA 1).d 0 = 1 := rfl
  rw [sinWeylProduct, positiveRoots_typeA1, finprod_mem_coe_finset, Finset.prod_singleton]
  congr 3
  simp [form, hd]

/-- The Gauss sum of type `A₁` at the level `6`, with `ζ = exp (πi / 16)`. -/
theorem gaussSum_typeA_one
    [BraidedCategory (quantumGroupCategory (typeA 1)
      ((typeA 1).levelRMatrixRoot 6 ^ (typeA 1).index))]
    [RightRigidCategory (quantumGroupCategory (typeA 1)
      ((typeA 1).levelRMatrixRoot 6 ^ (typeA 1).index))]
    {Θ : 𝟭 (quantumGroupCategory (typeA 1) ((typeA 1).levelRMatrixRoot 6 ^ (typeA 1).index)) ≅
      𝟭 _}
    (hΘ : quantumGroupCategory.IsRMatrixRibbon (typeA 1) ((typeA 1).levelRMatrixRoot 6) Θ) :
    gaussSum ℂ Θ 1 = ∑ m ∈ Finset.range 7,
      Complex.exp (Real.pi * Complex.I / 16) ^ (m * (m + 2)) *
        (Real.sin (Real.pi * (m + 1) / 8) / Real.sin (Real.pi / 8) : ℝ) ^ 2 := by
  have hs : ((typeA 1).levelRMatrixRoot 6 : ℂ) = Complex.exp (Real.pi * Complex.I / 16) := by
    rw [levelRMatrixRoot_val, typeA1_lacingNumber, typeA1_dualCoxeterNumber, index_typeA_one]
    norm_num
  have hρ : (typeA 1).rho 0 = 1 := rfl
  rw [gaussSum_eq_finsum (κ := 8) (isSimple_typeA le_rfl)
    (by rw [typeA1_dualCoxeterNumber]; norm_num)
    (by rw [hs, typeA1_lacingNumber, index_typeA_one]; norm_num) hΘ, typeA1_lacingNumber, one_mul,
    alcove_typeA_one, finsum_mem_image fun a _ b _ h => Int.natCast_inj.1 (congrFun h 0),
    finsum_mem_coe_finset]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Units.val_zpow_eq_zpow_val, hs, scaledWeightForm_typeA_one_eq, scaledWeightForm_typeA_one_eq,
    sinWeylDim, sinWeylProduct_typeA_one, sinWeylProduct_typeA_one, Pi.add_apply, hρ]
  congr 1
  · rw [← zpow_natCast]
    congr 1
    push_cast
    ring
  · push_cast
    rw [mul_one]

/-- **The Gauss sum of `so(3)` at the level `3`.**  Its sixteenth power is a negative real number:
the central charge is `9/4`. -/
theorem exists_neg_gaussSum_pow_one {C : CartanDatum (Fin 1)} (hC : C.IsSimple)
    [br : BraidedCategory (quantumGroupCategory C (C.levelRMatrixRoot 6 ^ C.index))]
    [rr : RightRigidCategory (quantumGroupCategory C (C.levelRMatrixRoot 6 ^ C.index))]
    {Θ : 𝟭 (quantumGroupCategory C (C.levelRMatrixRoot 6 ^ C.index)) ≅ 𝟭 _}
    (hΘ : quantumGroupCategory.IsRMatrixRibbon C (C.levelRMatrixRoot 6) Θ) :
    ∃ r : ℝ, r < 0 ∧ gaussSum ℂ Θ 1 ^ 16 = r := by
  obtain rfl := eq_typeA_one hC
  set ζ := Complex.exp (Real.pi * Complex.I / 16) with hζ
  have h16 : ζ ^ 16 = -1 := by
    rw [hζ, ← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]
    congr 1
    push_cast
    ring
  have h9 : ζ ^ 3 + ζ ^ 15 = ζ ^ 9 * (2 * Real.cos (3 * Real.pi / 8) : ℝ) := by
    push_cast
    rw [Complex.two_cos, mul_add, hζ, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
      ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add, add_comm]
    congr 2 <;> push_cast <;> ring
  have hc : 0 < Real.cos (3 * Real.pi / 8) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hs : 0 < Real.sin (Real.pi / 8) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have e0 : Real.pi * (0 + 1) / 8 = Real.pi / 8 := by ring
  have e1 : Real.pi * (1 + 1) / 8 = Real.pi / 4 := by ring
  have e3 : Real.pi * (3 + 1) / 8 = Real.pi / 2 := by ring
  have e4 : Real.pi * (4 + 1) / 8 = Real.pi - Real.pi * (2 + 1) / 8 := by ring
  have e5 : Real.pi * (5 + 1) / 8 = Real.pi - Real.pi / 4 := by ring
  have e6 : Real.pi * (6 + 1) / 8 = Real.pi - Real.pi / 8 := by ring
  have ha : (Real.sin (Real.pi / 4) : ℂ) ^ 2 = 1 / 2 := by
    rw [Real.sin_pi_div_four, ← Complex.ofReal_pow, div_pow, Real.sq_sqrt zero_le_two]
    norm_num
  have key : gaussSum ℂ Θ 1 =
      ζ ^ 9 * (2 * Real.cos (3 * Real.pi / 8) / Real.sin (Real.pi / 8) ^ 2 : ℝ) := by
    rw [gaussSum_typeA_one hΘ, ← hζ]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, e0, e1, e3, e4, e5, e6, Real.sin_pi_sub, Real.sin_pi_div_two]
    generalize Real.sin (Real.pi / 8) = x at *
    generalize Real.sin (Real.pi / 4) = a at *
    generalize Real.sin (Real.pi * (2 + 1) / 8) = b
    have hx : (x : ℂ) / x = 1 := div_self (Complex.ofReal_ne_zero.2 hs.ne')
    push_cast at h9 ⊢
    linear_combination (1 - ζ ^ 16 + ζ ^ 32 + (b / x) ^ 2 * ζ ^ 8 +
      (a / x) ^ 2 * ζ ^ 3 * (ζ ^ 16 - 1)) * h16 + 2 * ζ ^ 3 / x ^ 2 * ha + 1 / x ^ 2 * h9 +
      (x / x + 1) * (1 + ζ ^ 48) * hx
  refine ⟨-(2 * Real.cos (3 * Real.pi / 8) / Real.sin (Real.pi / 8) ^ 2) ^ 16,
    neg_neg_of_pos (by positivity), ?_⟩
  rw [key, mul_pow, ← pow_mul, mul_comm 9, pow_mul, h16]
  push_cast
  ring

end TensorCat.OrthogonalLevel
