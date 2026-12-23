import Canon.Other.Proofs.Lemmas.Analysis.HalfDiscMap
import Canon.Other.Proofs.Lemmas.Topology.Plane.JordanAnnulus

/-!
# Automorphisms of the disc with three prescribed boundary values

For two real numbers `x₀ < x₁` and a point `P` of the circle an automorphism of the closed disc,
holomorphic up to the circle, takes `-1`, `1`, `i` to the images of `x₀`, `x₁`, `∞` under the
Cayley map at `P`.
-/

noncomputable section

open Complex Set Metric
open scoped ComplexConjugate ContDiff

namespace Canon

/-- An automorphism of the disc takes `-1`, `1`, `i` to three points of the circle in the same
cyclic order. -/
theorem exists_discAutomorphism {P : ℂ} (hP : ‖P‖ = 1) {x₀ x₁ : ℝ} (h : x₀ < x₁) :
    ∃ M : ℂ → ℂ, BijOn M (closedBall 0 1) (closedBall 0 1) ∧ MapsTo M (ball 0 1) (ball 0 1) ∧
      MapsTo M (sphere 0 1) (sphere 0 1) ∧
      M (-1) = lineToCircle P x₀ ∧ M 1 = lineToCircle P x₁ ∧ M I = P ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ ∞ M z ∧ ∃ d, d ≠ 0 ∧ HasDerivAt M d z := by
  set α : ℝ := (x₁ - x₀) / 2 with hα
  set β : ℝ := (x₀ + x₁) / 2 with hβ
  have hα0 : 0 < α := by rw [hα]; linarith
  set A : ℂ := ⟨-β, α + 1⟩ with hA
  set B : ℂ := ⟨1 - α, β⟩ with hB
  have hA0 : A ≠ 0 := fun h0 => by
    have := congrArg Complex.im h0
    simp [hA] at this
    linarith
  have hBA : ‖B‖ < ‖A‖ := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm, hA, hB,
      normSq_mk, normSq_mk]
    nlinarith
  set w : ℂ := -(B / A) with hw
  have hwn : ‖w‖ < 1 := by
    rw [hw, norm_neg, norm_div, div_lt_one (norm_pos_iff.2 hA0)]
    exact hBA
  set u : ℂ := P * A / conj (I * A) with hu
  have hun : ‖u‖ = 1 := by simp [hu, hP, hA0]
  have hu0 : u ≠ 0 := fun h0 => by simp [h0] at hun
  set M : ℂ → ℂ := fun z => u * discShift w z with hM
  have hval : ∀ z : ℂ, ‖z‖ ≤ 1 → ∀ v : ℂ, P * (A * z + B) = v * (conj (I * B) * z + conj (I * A)) →
      M z = v := by
    intro z hz v hv
    have hden := one_sub_conj_mul_ne_zero_of_norm_le hwn hz
    have hcI : conj (I * A) ≠ 0 := by simp [hA0]
    have e1 : conj (I * B) * z + conj (I * A) = conj (I * A) * (1 - conj w * z) := by
      simp only [hw, map_neg, map_div₀, map_mul]
      field_simp [show conj A ≠ 0 by simpa using hA0]
      ring
    have e2 : A * z + B = A * (z - w) := by rw [hw]; field_simp; ring
    rw [e1, e2] at hv
    simp only [hM, discShift, hu]
    rw [div_mul_div_comm, div_eq_iff (mul_ne_zero hcI hden)]
    linear_combination hv
  have hline : ∀ (x : ℝ) (z : ℂ), ‖z‖ ≤ 1 →
      (A * z + B) * ((x : ℂ) + I) = (conj (I * B) * z + conj (I * A)) * ((x : ℂ) - I) →
      M z = lineToCircle P x := by
    intro x z hz hx
    refine hval z hz _ ?_
    have h0 : (x : ℂ) + I ≠ 0 := add_I_ne_zero (by simp)
    rw [lineToCircle, div_mul_eq_mul_div, eq_div_iff h0]
    linear_combination P * hx
  have hmaps : MapsTo M (closedBall 0 1) (closedBall 0 1) ∧ MapsTo M (ball 0 1) (ball 0 1) ∧
      MapsTo M (sphere 0 1) (sphere 0 1) := by
    refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
    · rw [mem_closedBall_zero_iff] at hz ⊢
      rw [hM, norm_mul, hun, one_mul]
      rcases hz.lt_or_eq with hz | hz
      exacts [(norm_discShift_lt_one hwn hz).le, (norm_discShift_eq_one hwn hz).le]
    · rw [mem_ball_zero_iff] at hz ⊢
      rw [hM, norm_mul, hun, one_mul]
      exact norm_discShift_lt_one hwn hz
    · rw [mem_sphere_zero_iff_norm] at hz ⊢
      rw [hM, norm_mul, hun, one_mul]
      exact norm_discShift_eq_one hwn hz
  refine ⟨M, ⟨hmaps.1, fun z hz z' hz' hzz => ?_, fun y hy => ?_⟩, hmaps.2.1, hmaps.2.2,
    hline x₀ _ (by simp) ?_, hline x₁ _ (by simp) ?_, hval I (by simp) P ?_, fun z hz => ?_⟩
  · have hzz' : discShift w z = discShift w z' := mul_left_cancel₀ hu0 hzz
    rw [← discShift_neg_discShift hwn (mem_closedBall_zero_iff.1 hz), hzz',
      discShift_neg_discShift hwn (mem_closedBall_zero_iff.1 hz')]
  · have hy' : ‖u⁻¹ * y‖ ≤ 1 := by simpa [hun] using mem_closedBall_zero_iff.1 hy
    have hw' : ‖-w‖ < 1 := by rwa [norm_neg]
    refine ⟨discShift (-w) (u⁻¹ * y), ?_, ?_⟩
    · rw [mem_closedBall_zero_iff]
      rcases hy'.lt_or_eq with hy' | hy'
      exacts [(norm_discShift_lt_one hw' hy').le, (norm_discShift_eq_one hw' hy').le]
    · have := discShift_neg_discShift hw' hy'
      rw [neg_neg] at this
      simp only [hM, this]
      field_simp
  · apply Complex.ext <;> simp [hA, hB, hα, hβ] <;> ring
  · apply Complex.ext <;> simp [hA, hB, hα, hβ] <;> ring
  · rw [show A * I + B = conj (I * B) * I + conj (I * A) by
      apply Complex.ext <;> simp [hA, hB]; ring]
  · have hden := one_sub_conj_mul_ne_zero_of_norm_le hwn (mem_closedBall_zero_iff.1 hz)
    refine ⟨contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).mul
        ((contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)).inv hden)),
      u * ((1 - conj w * w) / (1 - conj w * z) ^ 2),
      mul_ne_zero hu0 (div_ne_zero (one_sub_conj_mul_ne_zero_of_norm_le hwn hwn.le)
        (pow_ne_zero _ hden)), ?_⟩
    refine (((hasDerivAt_id z).sub_const w).div
      (((hasDerivAt_id z).const_mul (conj w)).const_sub 1) hden).const_mul u |>.congr_deriv ?_
    simp only [id, mul_one, one_mul]
    ring

end Canon

end
