/-
Positive two-forms of functions that grow along a field.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.PositiveForm

/-!
# Static two-forms

Let the function `f` grow along the field `w`, and change little across it. Then the two-form
`dt ∧ df / (2 * K) + * w` is positive on the planes that are complex for `w`, also after a small
change, and it grows on them as fast as `f` does along the field.

## Main results

* `SeibergWitten.MovingPath.isPositiveAt_of_growth`: the two-form after a small change.
* `SeibergWitten.MovingPath.mul_sq_le_of_growth`: its growth.
-/

namespace SeibergWitten.MovingPath

/-- A function that grows along a field, and a one-form with a small multiple. -/
theorem isPositiveAt_of_growth {w b a : Fin 3 → ℝ} {K C c : ℝ} (hK : 0 < K) (hC : 0 ≤ C)
    (h1 : IsPositiveAt w b (K • w))
    (h2 : ∀ s ∈ ({-1, 1} : Set ℝ), IsPositiveAt w (C • b + s • a) (C • w))
    (hc : 4 * |c| * C ≤ 1) (hcK : 4 * |c| * C * K ≤ 1) :
    IsPositiveAt w ((2 * K)⁻¹ • b + c • a) w ∧
      (0 < b ⬝ᵥ w → IsStrictlyPositiveAt w ((2 * K)⁻¹ • b + c • a) w) := by
  obtain ⟨s, hs, hsc⟩ : ∃ s ∈ ({-1, 1} : Set ℝ), c = |c| * s := by
    obtain h | h := abs_choice c
    · exact ⟨1, by simp, by rw [h, mul_one]⟩
    · exact ⟨-1, by simp, by rw [h]; ring⟩
  have h2 := isPositiveAt_iff.1 (h2 s hs)
  rw [isPositiveAt_iff] at h1
  set k := |c| with hk
  have hk0 : 0 ≤ k := abs_nonneg c
  set u := (2 * K)⁻¹ - k * C with hu
  have hK2 : (2 * K)⁻¹ * K = 1 / 2 := by field_simp
  have hu0 : 0 < u := by
    refine pos_of_mul_pos_left (b := K) ?_ hK.le
    rw [hu, sub_mul, hK2]
    linarith
  have hv (v : Fin 3 → ℝ) : (w ⬝ᵥ v) ^ 2 ≤ (w ⬝ᵥ w) * (v ⬝ᵥ v) := by
    simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w v
  have key (v : Fin 3 → ℝ) : (w ⬝ᵥ v) * (((2 * K)⁻¹ • b + c • a - w) ⬝ᵥ v) + (w ⬝ᵥ w) * (v ⬝ᵥ v) =
      u * ((w ⬝ᵥ v) * ((b - K • w) ⬝ᵥ v) + (K • w ⬝ᵥ w) * (v ⬝ᵥ v)) +
        k * ((w ⬝ᵥ v) * ((C • b + s • a - C • w) ⬝ᵥ v) + (C • w ⬝ᵥ w) * (v ⬝ᵥ v)) +
          (1 / 2 + k * C * K - k * C) * ((w ⬝ᵥ w) * (v ⬝ᵥ v) - (w ⬝ᵥ v) ^ 2) := by
    simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [hsc, hu]
    linear_combination ((w ⬝ᵥ w) * (v ⬝ᵥ v) - (w ⬝ᵥ v) ^ 2) * (- hK2)
  have hkC : 0 < 1 / 2 + k * C * K - k * C := by
    have := mul_nonneg (mul_nonneg hk0 hC) hK.le
    linarith
  refine ⟨isPositiveAt_iff.2 fun v => ?_, fun hb => isStrictlyPositiveAt_iff.2 fun v hv0 => ?_⟩
  · rw [key]
    have h3 := mul_nonneg hu0.le (h1 v)
    have h4 := mul_nonneg hk0 (h2 v)
    have h5 := mul_nonneg hkC.le (sub_nonneg.2 (hv v))
    linarith
  · rw [key]
    have h4 := mul_nonneg hk0 (h2 v)
    obtain h5 | h5 := (hv v).lt_or_eq
    · have h3 := mul_nonneg hu0.le (h1 v)
      have h5 := mul_pos hkC (sub_pos.2 h5)
      linarith
    · have hW : 0 < w ⬝ᵥ w := (Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)).lt_of_ne fun h =>
        hb.ne' (by rw [dotProduct_self_eq_zero.1 h.symm, dotProduct_zero])
      have hV : 0 < v ⬝ᵥ v := (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)).lt_of_ne fun h =>
        hv0 (dotProduct_self_eq_zero.1 h.symm)
      have h6 : (w ⬝ᵥ w) • v = (w ⬝ᵥ v) • w := by
        refine sub_eq_zero.1 (dotProduct_self_eq_zero.1 ?_)
        simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          dotProduct_comm v w]
        linear_combination - (w ⬝ᵥ w) * h5
      have h7 : (w ⬝ᵥ w) * (b ⬝ᵥ v) = (w ⬝ᵥ v) * (b ⬝ᵥ w) := by
        simpa using congrArg (b ⬝ᵥ ·) h6
      have h8 : 0 < (w ⬝ᵥ v) * (b ⬝ᵥ v) := by
        refine pos_of_mul_pos_right (a := w ⬝ᵥ w) ?_ hW.le
        have : (w ⬝ᵥ w) * ((w ⬝ᵥ v) * (b ⬝ᵥ v)) = (w ⬝ᵥ w) * (v ⬝ᵥ v) * (b ⬝ᵥ w) := by
          linear_combination (w ⬝ᵥ v) * h7 + (b ⬝ᵥ w) * h5
        rw [this]
        positivity
      have h3 : 0 < u * ((w ⬝ᵥ v) * ((b - K • w) ⬝ᵥ v) + (K • w ⬝ᵥ w) * (v ⬝ᵥ v)) := by
        refine mul_pos hu0 (h8.trans_eq ?_)
        simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul]
        linear_combination K * h5
      rw [h5, sub_self, mul_zero, add_zero]
      linarith

/-- The derivative of such a one-form on complex planes. -/
theorem mul_sq_le_of_growth {w b : Fin 3 → ℝ} {K : ℝ} (hK : 0 < K) (h1 : IsPositiveAt w b (K • w))
    (hw : w ⬝ᵥ w = 1) (v : Fin 3 → ℝ) : (b ⬝ᵥ w) * (w ⬝ᵥ v) ^ 2 ≤
      4 * K * ((w ⬝ᵥ v) * (((2 * K)⁻¹ • b - w) ⬝ᵥ v) + v ⬝ᵥ v) := by
  have h := isPositiveAt_iff.1 h1 ((2 : ℝ) • v - (w ⬝ᵥ v) • w)
  have hK2 : 4 * K * (2 * K)⁻¹ = 2 := by field_simp; norm_num
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, hw,
    dotProduct_comm v w] at h ⊢
  linear_combination h - (w ⬝ᵥ v) * (b ⬝ᵥ v) * hK2

end SeibergWitten.MovingPath
