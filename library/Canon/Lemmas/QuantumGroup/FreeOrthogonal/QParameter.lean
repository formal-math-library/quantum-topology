import Canon.Lemmas.QuantumGroup.FreeOrthogonal.TensorMatrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The parameter of an admissible matrix

For `F ∈ GL_n(ℂ)` with `F F̄ = c` we show `n |c| ≤ tr (F* F)`, so that for `n ≥ 2` there is a
unique `q ∈ [-1, 1] \ {0}` with `q + q⁻¹ = - tr (F* F) / c`. We also give the cup datum of `F`,
whose parameter is `c / tr (F* F)`, and show that the two descriptions carry the same information.
-/

namespace FreeOrth

open Matrix

variable {n : ℕ}

/-- The squared Hilbert–Schmidt norm is the sum of the squared moduli of the entries. -/
theorem trace_conjTranspose_mul_self (F : Matrix (Fin n) (Fin n) ℂ) :
    (Fᴴ * F).trace = ((∑ i, ∑ j, ‖F j i‖ ^ 2 : ℝ) : ℂ) := by
  simp [Matrix.trace, Matrix.mul_apply, Complex.conj_mul']

/-- The squared Hilbert–Schmidt norm is a real number. -/
theorem trace_conjTranspose_mul_self_eq_re (F : Matrix (Fin n) (Fin n) ℂ) :
    (Fᴴ * F).trace = (((Fᴴ * F).trace).re : ℂ) := by
  rw [trace_conjTranspose_mul_self, Complex.ofReal_re]

/-- If `F F̄ = c` then `n |c| ≤ tr (F* F)`. -/
theorem card_mul_abs_le_trace {F : Matrix (Fin n) (Fin n) ℂ} {c : ℝ}
    (hF : F * F.map (starRingEnd ℂ) = (c : ℂ) • 1) :
    (n : ℝ) * |c| ≤ ((Fᴴ * F).trace).re := by
  have h : ((n : ℝ) * c : ℝ) = ∑ i, ∑ j, (F i j * starRingEnd ℂ (F j i)).re := by
    have h' := congrArg (fun M => (Matrix.trace M).re) hF
    simp [Matrix.trace, Matrix.mul_apply] at h'
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    simpa using h'.symm
  have hle : ∀ i j, |(F i j * starRingEnd ℂ (F j i)).re| ≤ (‖F i j‖ ^ 2 + ‖F j i‖ ^ 2) / 2 :=
    fun i j => (Complex.abs_re_le_norm _).trans (by
      rw [norm_mul, Complex.norm_conj]
      nlinarith [sq_nonneg (‖F i j‖ - ‖F j i‖)])
  rw [trace_conjTranspose_mul_self, Complex.ofReal_re]
  calc (n : ℝ) * |c| = |(n : ℝ) * c| := by rw [abs_mul, Nat.abs_cast]
    _ ≤ ∑ i, ∑ j, |(F i j * starRingEnd ℂ (F j i)).re| := by
        rw [h]
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, (‖F i j‖ ^ 2 + ‖F j i‖ ^ 2) / 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hle i j
    _ = ∑ i, ∑ j, ‖F j i‖ ^ 2 := by
        simp only [add_div, Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun i j => ‖F i j‖ ^ 2 / 2)]
        simp only [← Finset.sum_add_distrib, add_halves]

/-- For an invertible admissible matrix the scalar `c` is nonzero. -/
theorem ne_zero_of_mul_conj [NeZero n] {F : Matrix (Fin n) (Fin n) ℂ} (hdet : IsUnit F.det)
    {c : ℝ} (hF : F * F.map (starRingEnd ℂ) = (c : ℂ) • 1) : c ≠ 0 := by
  intro hc
  have h := congrArg (fun M => F⁻¹ * M) hF
  simp only [← mul_assoc, Matrix.nonsing_inv_mul F hdet, one_mul, hc, Complex.ofReal_zero,
    zero_smul, mul_zero] at h
  have h0 : F = 0 := by
    ext i j
    simpa using congrFun (congrFun h i) j
  simp [h0] at hdet

/-- For `n ≥ 2` the ratio `tr (F* F) / c` has absolute value at least two. -/
theorem two_le_abs_trace_div {F : Matrix (Fin n) (Fin n) ℂ} {c : ℝ} (hn : 2 ≤ n) (hc : c ≠ 0)
    (hF : F * F.map (starRingEnd ℂ) = (c : ℂ) • 1) : 2 ≤ |((Fᴴ * F).trace).re / c| := by
  have hcpos : 0 < |c| := abs_pos.mpr hc
  have h := card_mul_abs_le_trace hF
  rw [abs_div, le_div_iff₀ hcpos]
  calc 2 * |c| ≤ (n : ℝ) * |c| := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn
        gcongr
    _ ≤ _ := h.trans (le_abs_self _)

/-- Two numbers in `[-1, 1] \ {0}` with the same `q + q⁻¹` coincide. -/
theorem eq_of_add_inv_eq {q p : ℝ} (hq : q ∈ Set.Icc (-1) 1) (hp : p ∈ Set.Icc (-1) 1)
    (hq0 : q ≠ 0) (hp0 : p ≠ 0) (h : q + q⁻¹ = p + p⁻¹) : q = p := by
  have h' : (q - p) * (q * p - 1) = 0 := by
    field_simp at h
    linear_combination h
  rcases mul_eq_zero.mp h' with h₁ | h₁
  · exact sub_eq_zero.mp h₁
  · obtain ⟨hq₁, hq₂⟩ := hq
    obtain ⟨hp₁, hp₂⟩ := hp
    rcases lt_or_gt_of_ne hq0 with hq' | hq' <;> nlinarith

/-- A number of absolute value at least two is `q + q⁻¹` for a unique `q ∈ [-1, 1] \ {0}`. -/
theorem existsUnique_add_inv {r : ℝ} (hr : 2 ≤ |r|) :
    ∃! q : ℝ, q ∈ Set.Icc (-1) 1 ∧ q ≠ 0 ∧ q + q⁻¹ = r := by
  obtain ⟨q, hq, hq0, hqr⟩ : ∃ q : ℝ, q ∈ Set.Ioc 0 1 ∧ q ≠ 0 ∧ q + q⁻¹ = |r| := by
    set s := Real.sqrt (|r| ^ 2 - 4)
    have hs : s * s = |r| ^ 2 - 4 := Real.mul_self_sqrt (by nlinarith)
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hlt : 0 < (|r| - s) / 2 := by nlinarith
    refine ⟨(|r| - s) / 2, ⟨hlt, by nlinarith⟩, hlt.ne', ?_⟩
    rw [inv_eq_of_mul_eq_one_right (b := (|r| + s) / 2) (by nlinarith)]
    ring
  obtain ⟨hq₁, hq₂⟩ := hq
  rcases abs_choice r with h | h
  · exact ⟨q, ⟨⟨by linarith, hq₂⟩, hq0, by rw [hqr, h]⟩,
      fun p hp => eq_of_add_inv_eq hp.1 ⟨by linarith, hq₂⟩ hp.2.1 hq0 (by rw [hp.2.2, hqr, h])⟩
  · refine ⟨-q, ⟨⟨by linarith, by linarith⟩, neg_ne_zero.mpr hq0, by
      rw [inv_neg]; linarith⟩, fun p hp => eq_of_add_inv_eq hp.1 ⟨by linarith, by linarith⟩
        hp.2.1 (neg_ne_zero.mpr hq0) (by rw [hp.2.2, inv_neg]; linarith)⟩

/-- For `n ≥ 2` an admissible matrix has a unique parameter `q ∈ [-1, 1] \ {0}`. -/
theorem existsUnique_qParameter {F : Matrix (Fin n) (Fin n) ℂ} {c : ℝ} (hn : 2 ≤ n) (hc : c ≠ 0)
    (hF : F * F.map (starRingEnd ℂ) = (c : ℂ) • 1) :
    ∃! q : ℝ, q ∈ Set.Icc (-1) 1 ∧ q ≠ 0 ∧ q + q⁻¹ = -((Fᴴ * F).trace).re / c :=
  existsUnique_add_inv (by rw [neg_div, abs_neg]; exact two_le_abs_trace_div hn hc hF)

/-- Equal parameters `q` are the same as equal ratios `c / tr (F* F)`. -/
theorem qParameter_eq_iff {q₁ q₂ T₁ T₂ c₁ c₂ : ℝ} (hq₁ : q₁ ∈ Set.Icc (-1) 1)
    (hq₂ : q₂ ∈ Set.Icc (-1) 1) (h₁ : q₁ ≠ 0) (h₂ : q₂ ≠ 0) (e₁ : q₁ + q₁⁻¹ = -T₁ / c₁)
    (e₂ : q₂ + q₂⁻¹ = -T₂ / c₂) : q₁ = q₂ ↔ T₁ / c₁ = T₂ / c₂ := by
  constructor
  · rintro rfl
    rw [e₁, neg_div, neg_div, neg_inj] at e₂
    exact e₂
  · intro h
    exact eq_of_add_inv_eq hq₁ hq₂ h₁ h₂ (by rw [e₁, e₂, neg_div, neg_div, h])

/-- The cup datum of an admissible matrix: the transpose of `F`, normalised to norm one. -/
noncomputable def CupData.ofAdmissible [NeZero n] (F : Matrix (Fin n) (Fin n) ℂ) (c : ℝ)
    (hc : c ≠ 0) (hF : F * F.map (starRingEnd ℂ) = (c : ℂ) • 1) : CupData n :=
  let T := ((Fᴴ * F).trace).re
  have hT : 0 < T := lt_of_lt_of_le
    (mul_pos (Nat.cast_pos.mpr (NeZero.pos n)) (abs_pos.mpr hc)) (card_mul_abs_le_trace hF)
  { mat := (((Real.sqrt T)⁻¹ : ℝ) : ℂ) • Fᵀ
    beta := c / T
    beta_ne := div_ne_zero hc hT.ne'
    trace_eq_one := by
      have ht : (Fᵀᴴ * Fᵀ).trace = (T : ℂ) := by
        rw [show Fᵀᴴ * Fᵀ = (F * Fᴴ)ᵀ by rw [transpose_mul]; rfl, trace_transpose, trace_mul_comm]
        exact trace_conjTranspose_mul_self_eq_re F
      simp only [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_smul, ht,
        Complex.star_def, Complex.conj_ofReal, smul_eq_mul]
      norm_cast
      rw [← mul_inv, Real.mul_self_sqrt hT.le, inv_mul_cancel₀ hT.ne']
    conj_mul := by
      rw [Matrix.map_smul' _ _ _ (map_mul (starRingEnd ℂ)), Complex.conj_ofReal, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, Matrix.transpose_map, ← transpose_mul, hF, transpose_smul,
        transpose_one, smul_smul]
      norm_cast
      rw [← mul_inv, Real.mul_self_sqrt hT.le, mul_comm, ← div_eq_mul_inv] }

/-- The parameter of the cup datum of an admissible matrix. -/
theorem CupData.ofAdmissible_beta [NeZero n] (F : Matrix (Fin n) (Fin n) ℂ) (c : ℝ) (hc : c ≠ 0)
    (hF : F * F.map (starRingEnd ℂ) = (c : ℂ) • 1) :
    (CupData.ofAdmissible F c hc hF).beta = c / ((Fᴴ * F).trace).re := rfl

/-- The matrix of the cup datum is a nonzero multiple of the transpose. -/
theorem CupData.exists_ofAdmissible_mat [NeZero n] (F : Matrix (Fin n) (Fin n) ℂ) (c : ℝ)
    (hc : c ≠ 0) (hF : F * F.map (starRingEnd ℂ) = (c : ℂ) • 1) :
    ∃ z : ℂ, z ≠ 0 ∧ (CupData.ofAdmissible F c hc hF).mat = z • Fᵀ := by
  refine ⟨_, ?_, rfl⟩
  simpa [Real.sqrt_eq_zero'] using (lt_of_lt_of_le
    (mul_pos (Nat.cast_pos.mpr (NeZero.pos n)) (abs_pos.mpr hc))
    (card_mul_abs_le_trace hF))

/-- Equal parameters `q` are the same as equal parameters of the cup data. -/
theorem CupData.ofAdmissible_beta_eq_iff {n' : ℕ} [NeZero n] [NeZero n']
    {F : Matrix (Fin n) (Fin n) ℂ} {F' : Matrix (Fin n') (Fin n') ℂ} {c c' : ℝ} (hc : c ≠ 0)
    (hc' : c' ≠ 0) (hF : F * F.map (starRingEnd ℂ) = (c : ℂ) • 1)
    (hF' : F' * F'.map (starRingEnd ℂ) = (c' : ℂ) • 1) :
    (CupData.ofAdmissible F c hc hF).beta = (CupData.ofAdmissible F' c' hc' hF').beta ↔
      ((Fᴴ * F).trace).re / c = ((F'ᴴ * F').trace).re / c' := by
  rw [CupData.ofAdmissible_beta, CupData.ofAdmissible_beta, ← _root_.inv_inj, inv_div, inv_div]

end FreeOrth
