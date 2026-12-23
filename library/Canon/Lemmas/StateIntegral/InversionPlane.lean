import Canon.Lemmas.StateIntegral.Inversion

/-!
# The inversion formula on the whole plane

The continuation of Faddeev's quantum dilogarithm by its functional equation keeps the inversion
formula at every point where neither factor vanishes, that is off the poles and zeros.
-/

open scoped Real

noncomputable section

namespace StateIntegral

open Complex in
private theorem faddeevPhi_mul_neg_above {b : ℝ} (hb : 0 < b) {z : ℂ}
    (hz : (b + b⁻¹) / 2 ≤ z.im) (h : faddeevPhi b z * faddeevPhi b (-z) ≠ 0) :
    faddeevPhi b z * faddeevPhi b (-z) = faddeevPhi b 0 ^ 2 * exp (π * I * z ^ 2) := by
  set β : ℝ := min b b⁻¹ with hβ
  set n : ℕ := ⌊z.im / β⌋₊ with hn
  set u : ℂ := z - n * β * I with hu
  have hβ0 : 0 < β := lt_min hb (inv_pos.2 hb)
  have hz0 : 0 < z.im := lt_of_lt_of_le (by positivity) hz
  have h1 : (n : ℝ) * β ≤ z.im :=
    (le_div_iff₀ hβ0).1 (Nat.floor_le (div_nonneg hz0.le hβ0.le))
  have h2 : z.im < ((n : ℝ) + 1) * β := (div_lt_iff₀ hβ0).1 (Nat.lt_floor_add_one _)
  have hule : |u.im| < (b + b⁻¹) / 2 := by
    have hm1 : β ≤ b := min_le_left _ _
    have hm2 : β ≤ b⁻¹ := min_le_right _ _
    simp only [hu, sub_im, mul_im, natCast_re, natCast_im, ofReal_re, ofReal_im, I_re, I_im,
      mul_re]
    rw [abs_lt]; constructor <;> nlinarith
  set F : ℕ → ℂ := fun j => 2 * π * β * (z - (j + 1 / 2) * β * I) with hF
  have hneg : ∀ j : ℕ, 2 * (π : ℂ) * β * (-z + (j + 1 / 2) * β * I) = -F j := fun j => by
    simp only [hF]; ring
  have hule' : |(-u).im| < (b + b⁻¹) / 2 := by rwa [neg_im, abs_neg]
  have hnot : ¬ |z.im| < (b + b⁻¹) / 2 := by rw [abs_of_pos hz0]; exact not_lt.2 hz
  have hnot' : ¬ |(-z).im| < (b + b⁻¹) / 2 := by rwa [neg_im, abs_neg]
  have e1 : faddeevPhi b z = faddeevPhi b u / ∏ j ∈ Finset.range n, (1 + exp (F j)) := by
    rw [faddeevPhi_eq hb hule]
    unfold faddeevPhi
    dsimp only
    simp only [abs_of_pos hb]
    rw [if_neg fun h => hnot h.2, if_pos ⟨hb, hz0⟩, abs_of_pos hz0]
    rfl
  have e2 : faddeevPhi b (-z) =
      faddeevPhi b (-u) * ∏ j ∈ Finset.range n, (1 + exp (-F j)) := by
    rw [faddeevPhi_eq hb hule']
    unfold faddeevPhi
    dsimp only
    simp only [abs_of_pos hb]
    rw [if_neg fun h => hnot' h.2, if_neg fun h => by rw [neg_im] at h; linarith [h.2], if_pos hb,
      neg_im, abs_neg, abs_of_pos hz0, show -z + (n : ℂ) * β * I = -u by rw [hu]; ring,
      Finset.prod_congr rfl fun j _ => by rw [hneg j]]
    rfl
  have hF0 : ∀ j ∈ Finset.range n, (1 + exp (F j)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.1 fun h0 => h ?_
    rw [e1, h0, div_zero, zero_mul]
  have hprod : (∏ j ∈ Finset.range n, (1 + exp (-F j))) =
      (∏ j ∈ Finset.range n, (1 + exp (F j))) * exp (-∑ j ∈ Finset.range n, F j) := by
    rw [← Finset.sum_neg_distrib, exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [add_mul, one_mul, ← exp_add, add_neg_cancel, exp_zero, add_comm]
  have hsum : ∀ m : ℕ, ∑ j ∈ Finset.range m, F j =
      2 * π * β * (m * z - (m : ℂ) ^ 2 / 2 * β * I) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; simp only [hF]; push_cast; ring
  rw [e1, e2, hprod]
  have hP : (∏ j ∈ Finset.range n, (1 + exp (F j))) ≠ 0 := Finset.prod_ne_zero_iff.2 hF0
  field_simp
  rw [faddeevPhi_mul_neg' hb hule, mul_assoc, ← exp_add, hsum, hu]
  congr 2
  ring_nf
  simp only [I_sq, I_pow_three]
  ring

/-- The inversion formula at every point of the plane where neither factor vanishes. -/
theorem faddeevPhi_mul_neg_of_ne_zero {b : ℝ} (hb : 0 < b) {z : ℂ}
    (h : Complex.faddeevPhi b z * Complex.faddeevPhi b (-z) ≠ 0) :
    Complex.faddeevPhi b z * Complex.faddeevPhi b (-z) =
      Complex.faddeevPhi b 0 ^ 2 * Complex.exp (π * Complex.I * z ^ 2) := by
  by_cases hs : |z.im| < (b + b⁻¹) / 2
  · exact faddeevPhi_mul_neg' hb hs
  push Not at hs
  rcases le_abs'.1 hs with h' | h'
  · rw [mul_comm] at h
    rw [mul_comm]
    simpa using faddeevPhi_mul_neg_above hb (z := -z) (by simp; linarith) (by simpa using h)
  · exact faddeevPhi_mul_neg_above hb h' h

end StateIntegral
