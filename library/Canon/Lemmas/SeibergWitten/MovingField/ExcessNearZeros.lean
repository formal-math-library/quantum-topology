/-
The excess of the curvature where the field may vanish.
-/
import Canon.Lemmas.SeibergWitten.MovingField.CurvatureLaplacian
import Canon.Lemmas.SeibergWitten.MovingField.SpinorNearZeros

/-!
# The excess of the curvature where the field may vanish

The part of the curvature that the equations do not determine is compared with `κ` times the
difference of the length of the field and the square of the length of the spinor. In the Laplacian
of the difference the derivatives of the spinor cancel. What is left is `κ` divided by the length of
the field.

## Main definition

* `SeibergWitten.MovingField.fieldExcess`

## Main result

* `SeibergWitten.MovingField.exists_le_flatLaplacian_fieldExcess`
-/

open SeibergWitten.ZeroLine
open scoped ContDiff

noncomputable section

namespace SeibergWitten.MovingField

/-- The length of the part of the curvature that the equations do not determine, compared with the
expected value, for a field with the components `c` and `w`. -/
def fieldExcess (κ : ℝ) (c : ℂ × ℂ → ℝ) (w α β : ℂ × ℂ → ℂ) (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ)
    (p : ℂ × ℂ) : ℝ :=
  √(1 + ∑ k, antiSelfDual A p k ^ 2) - κ * (fieldLength κ c w p - (‖α p‖ ^ 2 + ‖β p‖ ^ 2))

/-- **The Laplacian of the excess**: the derivatives of the spinor cancel. -/
theorem exists_le_flatLaplacian_fieldExcess (D : ℝ) : ∃ K : ℝ, 0 < K ∧ ∀ κ, 1 ≤ κ →
    ∀ {U : Set (ℂ × ℂ)} {c : ℂ × ℂ → ℝ} {w α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}
      {p : ℂ × ℂ}, IsOpen U → ContDiffOn ℝ ∞ c U → ContDiffOn ℝ ∞ w U →
      IsSolutionOn κ c w U A α β → p ∈ U →
      (∀ n ≤ 2, ‖iteratedFDeriv ℝ n c p‖ ≤ D ∧ ‖iteratedFDeriv ℝ n w p‖ ≤ D) →
        2 * κ * (‖α p‖ ^ 2 + ‖β p‖ ^ 2) * fieldExcess κ c w α β A p -
          K * κ * (1 + ‖α p‖ ^ 2 + ‖β p‖ ^ 2) / fieldLength κ c w p ≤
            flatLaplacian (fieldExcess κ c w α β A) p := by
  obtain ⟨K, hK, H⟩ := exists_le_flatLaplacian_antiSelfDual D
  refine ⟨K * (3 * |D| + 1) + 40 * D ^ 2, by positivity,
    fun κ hκ U c w α β A p hU hc hw h hp hD => ?_⟩
  have hκ0 : 0 < κ := one_pos.trans_le hκ
  have hn := hU.mem_nhds hp
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have hc2 := (hc.contDiffAt hn).of_le h2
  have hw2 := (hw.contDiffAt hn).of_le h2
  have hS : ContDiffAt ℝ 2 (fun q => √(1 + ∑ k, antiSelfDual A q k ^ 2)) p :=
    ContDiffAt.sqrt (contDiffAt_const.add (ContDiffAt.sum fun k _ => ((contDiffAt_antiSelfDual
      (h.contDiffOn_form.contDiffAt hn) k).of_le h2).pow 2)) (by positivity)
  have hq : ContDiffAt ℝ 2 (fun q => ‖α q‖ ^ 2 + ‖β q‖ ^ 2) p :=
    (contDiffAt_norm_sq_add_norm_sq h hU hp).of_le h2
  have hm := contDiffAt_fieldLength hκ0 hc2 hw2
  have h3 : flatLaplacian (fieldExcess κ c w α β A) p =
      flatLaplacian (fun q => √(1 + ∑ k, antiSelfDual A q k ^ 2)) p +
        (κ * flatLaplacian (fun q => ‖α q‖ ^ 2 + ‖β q‖ ^ 2) p +
          -κ * flatLaplacian (fieldLength κ c w) p) := by
    rw [← flatLaplacian_const_mul hq, ← flatLaplacian_const_mul hm,
      ← flatLaplacian_add (contDiffAt_const.mul hq) (contDiffAt_const.mul hm),
      ← flatLaplacian_add hS ((contDiffAt_const.mul hq).add (contDiffAt_const.mul hm))]
    refine congrArg (flatLaplacian · p) (funext fun q => ?_)
    rw [fieldExcess]
    ring
  have h4 := H hκ0 hU hc hw h p hp (hD 2 le_rfl).1 (hD 2 le_rfl).2
  have h5 := mul_le_mul_of_nonneg_left (le_flatLaplacian_norm_sq hκ0.le h hU hp) hκ0.le
  have h6 := mul_le_mul_of_nonneg_left (flatLaplacian_fieldLength_le hκ0 hc2 hw2 hD) hκ0.le
  have h7 := sqrt_le_fieldLength (c := c) (w := w) (p := p) hκ0
  have h8 := fieldLength_pos (c := c) (w := w) (p := p) hκ0
  -- the length of the field is bounded
  have h9 : fieldLength κ c w p ≤ 3 * |D| + 1 := by
    refine (fieldLength_le hκ0).trans (add_le_add ?_
      (Real.rpow_le_one_of_one_le_of_nonpos hκ (by norm_num)))
    rw [Real.sqrt_le_left (by positivity)]
    have h10 := (hD 0 (by norm_num)).1
    have h11 := (hD 0 (by norm_num)).2
    rw [norm_iteratedFDeriv_zero] at h10 h11
    have h12 := pow_le_pow_left₀ (norm_nonneg _) h10 2
    have h13 := pow_le_pow_left₀ (norm_nonneg _) h11 2
    rw [Real.norm_eq_abs, sq_abs] at h12
    rw [mul_pow, sq_abs]
    linarith [sq_nonneg D]
  have h10 : K * κ * (1 + ‖α p‖ ^ 2 + ‖β p‖ ^ 2) ≤
      K * (3 * |D| + 1) * κ * (1 + ‖α p‖ ^ 2 + ‖β p‖ ^ 2) / fieldLength κ c w p := by
    rw [le_div_iff₀ h8]
    have := mul_le_mul_of_nonneg_left h9
      (show 0 ≤ K * κ * (1 + ‖α p‖ ^ 2 + ‖β p‖ ^ 2) by positivity)
    linarith
  have h11 : κ * (40 * D ^ 2 / fieldLength κ c w p) ≤
      40 * D ^ 2 * κ * (1 + ‖α p‖ ^ 2 + ‖β p‖ ^ 2) / fieldLength κ c w p := by
    have : 0 ≤ 40 * D ^ 2 * κ * (‖α p‖ ^ 2 + ‖β p‖ ^ 2) := by positivity
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) h8.le
  have h12 : (K * (3 * |D| + 1) + 40 * D ^ 2) * κ * (1 + ‖α p‖ ^ 2 + ‖β p‖ ^ 2) /
      fieldLength κ c w p =
        K * (3 * |D| + 1) * κ * (1 + ‖α p‖ ^ 2 + ‖β p‖ ^ 2) / fieldLength κ c w p +
          40 * D ^ 2 * κ * (1 + ‖α p‖ ^ 2 + ‖β p‖ ^ 2) / fieldLength κ c w p := by
    rw [← add_div]
    ring
  have h13 := mul_le_mul_of_nonneg_left h7
    (show 0 ≤ 2 * κ * κ * (‖α p‖ ^ 2 + ‖β p‖ ^ 2) by positivity)
  rw [h3, h12, fieldExcess]
  linarith

end SeibergWitten.MovingField
