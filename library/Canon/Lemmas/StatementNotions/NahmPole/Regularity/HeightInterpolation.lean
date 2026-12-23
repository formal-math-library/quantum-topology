/-
Smallness of a derivative from that of the function.
-/
import Canon.Gauge.KapustinWitten
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Interpolation along a coordinate line

If `f = O(y^ε)` and `∂f = g + O(y^(ε-1))` with `∂g = O(y^(-2))` along a coordinate, then
`g = O(y^(ε/2-1))`: compare `f` at the ends of a segment of length `y^(1+ε/2)`.

## Main results

* `KapustinWitten.StatementNotions.exists_norm_le_of_interpolation`: the bound.
-/

open Set Filter Topology

noncomputable section

namespace KapustinWitten.StatementNotions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Smallness of the derivative.**  The segments `z + [0, y] e_μ` from `O'` lie in `O`. -/
theorem exists_norm_le_of_interpolation {O O' : Set Coord} (hpos : ∀ z ∈ O', 0 < z 3 ∧ z 3 ≤ 1)
    {μ : Fin 4} (hseg : ∀ z ∈ O', ∀ s ∈ Icc 0 (z 3), z + s • Pi.single μ 1 ∈ O)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {f g : Coord → E}
    (hf : ∀ z ∈ O, DifferentiableAt ℝ f z) (hg : ∀ z ∈ O, DifferentiableAt ℝ g z) {C : ℝ}
    (hfC : ∀ z ∈ O, ‖f z‖ ≤ C * z 3 ^ ε)
    (hfg : ∀ z ∈ O, ‖fderiv ℝ f z (Pi.single μ 1) - g z‖ ≤ C * z 3 ^ (ε - 1))
    (hgC : ∀ z ∈ O, ‖fderiv ℝ g z (Pi.single μ 1)‖ ≤ C * z 3 ^ (-2 : ℝ)) :
    ∃ C', ∀ z ∈ O', ‖g z‖ ≤ C' * z 3 ^ (ε / 2 - 1) := by
  refine ⟨5 * |C|, fun z hz => ?_⟩
  obtain ⟨hy, hy1⟩ := hpos z hz
  set v : Coord := Pi.single μ 1
  set σ := z 3 ^ (1 + ε / 2) with hσdef
  have hσ : 0 < σ := Real.rpow_pos_of_pos hy _
  have hσy : σ ≤ z 3 := by
    conv_rhs => rw [← Real.rpow_one (z 3)]
    exact Real.rpow_le_rpow_of_exponent_ge hy hy1 (by linarith)
  have hmem : ∀ s ∈ Icc 0 σ, z + s • v ∈ O := fun s hs => hseg z hz s ⟨hs.1, hs.2.trans hσy⟩
  have hge : ∀ s ∈ Icc 0 σ, z 3 ≤ (z + s • v) 3 := fun s hs => by
    simp only [Pi.add_apply, Pi.smul_apply, v, smul_eq_mul, Pi.single_apply]
    split_ifs <;> nlinarith [hs.1]
  have hle : ∀ s ∈ Icc 0 σ, (z + s • v) 3 ≤ 2 * z 3 := fun s hs => by
    simp only [Pi.add_apply, Pi.smul_apply, v, smul_eq_mul, Pi.single_apply]
    split_ifs <;> nlinarith [hs.1, hs.2.trans hσy]
  have hline : ∀ s : ℝ, HasDerivAt (fun r : ℝ => z + r • v) v s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const v).const_add z
  -- the derivative of `g` along the segment
  have hgs : ∀ s ∈ Icc 0 σ, ‖g (z + s • v) - g z‖ ≤ |C| * z 3 ^ (-2 : ℝ) * s := fun s hs => by
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun r : ℝ => g (z + r • v))
      (f' := fun r => fderiv ℝ g (z + r • v) v)
      (fun r hr => ((hg _ (hmem r hr)).hasFDerivAt.comp_hasDerivAt r (hline r)).hasDerivWithinAt)
      (C := |C| * z 3 ^ (-2 : ℝ)) (fun r hr => (hgC _ (hmem r (Ico_subset_Icc_self hr))).trans
        (mul_le_mul (le_abs_self C) (Real.rpow_le_rpow_of_nonpos hy
          (hge r (Ico_subset_Icc_self hr)) (by norm_num))
          (Real.rpow_nonneg (hy.le.trans (hge r (Ico_subset_Icc_self hr))) _) (abs_nonneg C))) s hs
    simpa using h
  -- the derivative of `f - s g`
  have hkey := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun r : ℝ => f (z + r • v) - r • g z)
    (f' := fun r => fderiv ℝ f (z + r • v) v - g z) (a := 0) (b := σ)
    (fun r hr => (((hf _ (hmem r hr)).hasFDerivAt.comp_hasDerivAt r (hline r)).sub
      (by simpa using (hasDerivAt_id r).smul_const (g z))).hasDerivWithinAt)
    (C := |C| * z 3 ^ (ε - 1) + |C| * z 3 ^ (-2 : ℝ) * σ) (fun r hr => ?_) σ
    (right_mem_Icc.2 hσ.le)
  swap
  · have hr' := Ico_subset_Icc_self hr
    rw [show fderiv ℝ f (z + r • v) v - g z =
      (fderiv ℝ f (z + r • v) v - g (z + r • v)) + (g (z + r • v) - g z) by abel]
    refine (norm_add_le _ _).trans (add_le_add ?_ ((hgs r hr').trans ?_))
    · exact (hfg _ (hmem r hr')).trans (mul_le_mul (le_abs_self C)
        (Real.rpow_le_rpow_of_nonpos hy (hge r hr') (by linarith))
        (Real.rpow_nonneg (hy.le.trans (hge r hr')) _) (abs_nonneg C))
    · exact mul_le_mul_of_nonneg_left hr'.2 (by positivity)
  have hfσ : ‖f (z + σ • v)‖ ≤ 2 * |C| * z 3 ^ ε := by
    refine ((hfC _ (hmem σ (right_mem_Icc.2 hσ.le))).trans (mul_le_mul (le_abs_self C)
      (Real.rpow_le_rpow (hy.le.trans (hge σ (right_mem_Icc.2 hσ.le)))
        (hle σ (right_mem_Icc.2 hσ.le)) hε.le)
      (Real.rpow_nonneg (hy.le.trans (hge σ (right_mem_Icc.2 hσ.le))) _) (abs_nonneg C))).trans ?_
    rw [Real.mul_rpow (by norm_num) hy.le]
    have : (2 : ℝ) ^ ε ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hε1
    have h0 : 0 ≤ |C| * z 3 ^ ε := by positivity
    nlinarith
  have hf0 : ‖f z‖ ≤ |C| * z 3 ^ ε := by
    have h := (hfC _ (hmem 0 (left_mem_Icc.2 hσ.le)))
    simp only [zero_smul, add_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg hy.le _))
  simp only [zero_smul, add_zero, sub_zero] at hkey
  set P := z 3 ^ (ε / 2 - 1) with hP
  have e1 : z 3 ^ ε = P * σ := by rw [hP, hσdef, ← Real.rpow_add hy]; ring_nf
  have e2 : z 3 ^ (-2 : ℝ) * σ = P := by rw [hP, hσdef, ← Real.rpow_add hy]; ring_nf
  have e3 : z 3 ^ (ε - 1) ≤ P :=
    Real.rpow_le_rpow_of_exponent_ge hy hy1 (by linarith)
  have hmain : σ * ‖g z‖ ≤ σ * (5 * |C| * P) := by
    have h1 : ‖σ • g z‖ ≤ ‖f (z + σ • v)‖ + ‖f z‖ + ‖f (z + σ • v) - σ • g z - f z‖ := by
      refine (congrArg norm (show σ • g z = (f (z + σ • v) - f z) -
        (f (z + σ • v) - σ • g z - f z) by abel)).trans_le ((norm_sub_le _ _).trans ?_)
      exact add_le_add (norm_sub_le _ _) le_rfl
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hσ] at h1
    refine h1.trans ((add_le_add (add_le_add hfσ hf0) hkey).trans ?_)
    rw [e1, mul_assoc |C| (z 3 ^ (-2 : ℝ)) σ, e2]
    nlinarith [mul_le_mul_of_nonneg_left e3 (mul_nonneg (abs_nonneg C) hσ.le)]
  exact le_of_mul_le_mul_left hmain hσ

end KapustinWitten.StatementNotions

end
