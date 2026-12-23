import Canon.Models.QuantumSl2H.Exp

noncomputable section

open PowerSeries

attribute [local instance 100] LieRing.ofAssociativeRing

namespace UhSl2

theorem lie_h_e : ⁅hL, eL⁆ = (2 : ℚ) • eL := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [hL, eL, Ring.lie_def, Matrix.mul_apply, Matrix.single_apply]

theorem lie_h_f : ⁅hL, fL⁆ = -((2 : ℚ) • fL) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [hL, fL, Ring.lie_def, Matrix.mul_apply, Matrix.single_apply]

theorem lie_e_f : ⁅eL, fL⁆ = hL := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hL, eL, fL, Ring.lie_def]

/-- `e ∈ U(sl₂)`. -/
abbrev eU : U := UniversalEnvelopingAlgebra.ι ℚ eL

/-- `f ∈ U(sl₂)`. -/
abbrev fU : U := UniversalEnvelopingAlgebra.ι ℚ fL

theorem ι_lie (x y : L) : UniversalEnvelopingAlgebra.ι ℚ ⁅x, y⁆ =
    UniversalEnvelopingAlgebra.ι ℚ x * UniversalEnvelopingAlgebra.ι ℚ y -
      UniversalEnvelopingAlgebra.ι ℚ y * UniversalEnvelopingAlgebra.ι ℚ x := by
  exact ((UniversalEnvelopingAlgebra.ι ℚ).map_lie x y).trans (Ring.lie_def _ _)

theorem hU_mul_eU : hU * eU = eU * (hU + 2) := by
  have h := ι_lie hL eL
  rw [lie_h_e, map_smul, two_smul] at h
  calc hU * eU = (hU * eU - eU * hU) + eU * hU := by abel
    _ = eU * (hU + 2) := by rw [← h, mul_add, mul_two]; abel

theorem hU_mul_fU : hU * fU = fU * (hU - 2) := by
  have h := ι_lie hL fL
  rw [lie_h_f, map_neg, map_smul, two_smul] at h
  calc hU * fU = (hU * fU - fU * hU) + fU * hU := by abel
    _ = fU * (hU - 2) := by rw [← h, mul_sub, mul_two]; abel

theorem eU_mul_fU : eU * fU - fU * eU = hU := by
  rw [← ι_lie, lie_e_f]

theorem hU_pow_mul_eU (n : ℕ) : hU ^ n * eU = eU * (hU + 2) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, ih, ← mul_assoc, hU_mul_eU, mul_assoc, ← pow_succ']

theorem hU_pow_mul_fU (n : ℕ) : hU ^ n * fU = fU * (hU - 2) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, ih, ← mul_assoc, hU_mul_fU, mul_assoc, ← pow_succ']

/-- `[E, f] = H` for the classical generators of `𝕌`. -/
theorem E_mul_Fc : E * Fc - Fc * E = H := by
  simp only [E, Fc, H, gen, ← map_mul, ← map_sub, eU_mul_fU]

/-- `[H, E] = 2E` in `𝕌`. -/
theorem H_mul_E : H * E - E * H = 2 * E := by
  have h : hU * eU - eU * hU = 2 * eU := by
    rw [hU_mul_eU, mul_add, mul_two, add_sub_cancel_left, two_mul]
  simp only [E, H, gen, ← map_mul, ← map_sub]
  rw [h, map_mul, map_ofNat]

end UhSl2
