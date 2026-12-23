/-
High points of hyperbolic space under matrices close to the identity.
-/
import Canon.Lemmas.Hyperbolic.IdealMoebius
import Canon.Lemmas.Hyperbolic.MoebiusAction
import Canon.Lemmas.SurfaceSubgroups.NearlyFuchsian.Lower

/-!
# High points near infinity

Matrices that tend to the identity move points whose height tends to infinity to points that tend
to `∞`.
-/

open Filter Topology Hyperbolic Hyperbolic.UpperHalfSpace OnePoint
open scoped MatrixGroups

noncomputable section

namespace SurfaceSubgroups.NearlyFuchsian

/-- A lower triangular matrix close to the identity keeps a high point far out. -/
theorem norm_coords_lower_smul (v : ℂ) (q : UpperHalfSpace) :
    Complex.normSq (lower v • q).z + (lower v • q).t ^ 2 =
      (Complex.normSq q.z + q.t ^ 2) /
        (Complex.normSq (v * q.z + 1) + Complex.normSq v * q.t ^ 2) := by
  obtain ⟨l00, l01, l10, l11⟩ := lower_apply v
  have hd : denom (lower v) q = Complex.normSq (v * q.z + 1) + Complex.normSq v * q.t ^ 2 := by
    simp [denom, l10, l11]
  have hp : 0 < Complex.normSq (v * q.z + 1) + Complex.normSq v * q.t ^ 2 :=
    hd ▸ denom_pos _ _
  rw [smul_z, smul_t, hd, l00, l01, l10, l11]
  simp only [one_mul, add_zero, Complex.normSq_div, Complex.normSq_ofReal]
  set D := Complex.normSq (v * q.z + 1) + Complex.normSq v * q.t ^ 2 with hD
  have key : Complex.normSq (q.z * (starRingEnd ℂ) (v * q.z + 1) +
      (starRingEnd ℂ) v * (q.t : ℂ) ^ 2) + q.t ^ 2 = (Complex.normSq q.z + q.t ^ 2) * D := by
    simp [hD, Complex.normSq_apply, pow_two]
    ring
  rw [div_pow]
  field_simp
  rw [mul_comm v q.z] at key
  linear_combination key

/-- The image of a high point under a matrix close to the identity is close to `∞`. -/
theorem tendsto_smul_idealNhds_infty {α : Type*} {l : Filter α} {h : α → SL(2, ℂ)}
    {p : α → UpperHalfSpace} (hh : Tendsto h l (𝓝 1))
    (hp : Tendsto (fun a => (p a).t) l atTop) :
    Tendsto (fun a => h a • p a) l (idealNhds ∞) := by
  have hent : ∀ i j, Tendsto (fun a => h a i j) l (𝓝 ((1 : SL(2, ℂ)) i j)) := fun i j =>
    ((continuous_subtype_val.matrix_elem i j).tendsto _).comp hh
  have h00 := hent 0 0
  have h10 := hent 1 0
  simp only [Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_eq, ne_eq, one_ne_zero,
    not_false_eq_true, Matrix.one_apply_ne] at h00 h10
  set v := fun a => h a 1 0 / h a 0 0
  have hv : Tendsto (fun a => ‖v a‖) l (𝓝 0) := by
    simpa [v] using (h10.div h00 one_ne_zero).norm
  set U := fun a => (lower (v a))⁻¹ * h a
  set q := fun a => U a • p a
  have hq : Tendsto (fun a => (q a).t) l atTop := by
    refine tendsto_atTop_mono' l ?_ (hp.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4))
    filter_upwards [h00.norm.eventually_const_lt (by norm_num : (1 / 2 : ℝ) < ‖(1 : ℂ)‖)] with a ha
    have ha0 : h a 0 0 ≠ 0 := norm_pos_iff.1 (by linarith)
    obtain ⟨l00, l01, l10, l11⟩ := lower_apply (v a)
    have u10 : U a 1 0 = 0 := by
      simp only [U, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
        Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, l00, l01, l10, l11]
      simp [v, div_mul_cancel₀ _ ha0]
    have u00 : U a 0 0 = h a 0 0 := by
      simp only [U, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
        Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, l00, l01, l10, l11]
      simp
    have u11 : U a 1 1 = (U a 0 0)⁻¹ := by
      have := det_eq_one (U a)
      rw [u10, mul_zero, sub_zero] at this
      exact eq_inv_of_mul_eq_one_right this
    have hd : denom (U a) (p a) = (‖h a 0 0‖ ^ 2)⁻¹ := by
      simp [denom, u10, u11, u00, Complex.normSq_eq_norm_sq]
    simp only [q]
    rw [smul_t, hd, div_inv_eq_mul, mul_comm (p a).t]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (p a).t_pos.le
  have e : (fun a => h a • p a) = fun a => lower (v a) • q a := by
    funext a
    simp only [q, U, smul_smul, mul_inv_cancel_left]
  rw [e, tendsto_idealNhds_infty_iff, ← Metric.cobounded_eq_cocompact,
    ← tendsto_norm_atTop_iff_cobounded, tendsto_atTop]
  intro b
  filter_upwards [hq.eventually_ge_atTop (4 * |b| + 1),
    hv.eventually_lt_const (show 0 < 1 / (4 * |b| + 1) by positivity)] with a ha hva
  set y : UpperHalfSpace := lower (v a) • q a
  have hy := (norm_sq_le_normSq_add y).2
  have hX := norm_coords_lower_smul (v a) (q a)
  set s := Real.sqrt (Complex.normSq (q a).z + (q a).t ^ 2)
  have hs2 : s ^ 2 = Complex.normSq (q a).z + (q a).t ^ 2 :=
    Real.sq_sqrt (by have := Complex.normSq_nonneg (q a).z; positivity)
  have hts : 4 * |b| + 1 ≤ s := ha.trans (Real.le_sqrt_of_sq_le
    (by nlinarith [Complex.normSq_nonneg (q a).z]))
  have hden : Complex.normSq (v a * (q a).z + 1) + Complex.normSq (v a) * (q a).t ^ 2 ≤
      (‖v a‖ * s + 1) ^ 2 := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    have h1 := norm_add_le (v a * (q a).z) 1
    rw [norm_mul, norm_one] at h1
    have hz : ‖(q a).z‖ ≤ s := Real.le_sqrt_of_sq_le
      (by rw [Complex.normSq_eq_norm_sq]; nlinarith [sq_nonneg (q a).t])
    have e2 : ‖(q a).z‖ ^ 2 + (q a).t ^ 2 = s ^ 2 := by
      rw [hs2, Complex.normSq_eq_norm_sq]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [mul_le_mul_of_nonneg_left hz (norm_nonneg (v a)), sq_nonneg (‖v a‖)]
  rw [lt_div_iff₀ (by positivity)] at hva
  have hdp : 0 < Complex.normSq (v a * (q a).z + 1) + Complex.normSq (v a) * (q a).t ^ 2 := by
    have := denom_pos (lower (v a)) (q a)
    obtain ⟨l00, l01, l10, l11⟩ := lower_apply (v a)
    simpa [denom, l10, l11] using this
  have key : s ^ 2 ≤ 2 * ‖(y.z, y.t)‖ ^ 2 * (‖v a‖ * s + 1) ^ 2 := by
    calc s ^ 2 = (Complex.normSq y.z + y.t ^ 2) *
          (Complex.normSq (v a * (q a).z + 1) + Complex.normSq (v a) * (q a).t ^ 2) := by
          rw [hX, hs2, div_mul_cancel₀ _ hdp.ne']
      _ ≤ (2 * ‖(y.z, y.t)‖ ^ 2) * (‖v a‖ * s + 1) ^ 2 :=
          mul_le_mul hy hden hdp.le (by positivity)
  have hs0 : 0 < s := by linarith [abs_nonneg b]
  have h3 : ‖v a‖ * s + 1 ≤ 2 * (s / (4 * |b| + 1)) := by
    have e1 : ‖v a‖ * s ≤ s / (4 * |b| + 1) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hva.le hs0.le]
    have e2 : 1 ≤ s / (4 * |b| + 1) := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  have h4 : (4 * |b| + 1) ^ 2 ≤ 8 * ‖(y.z, y.t)‖ ^ 2 := by
    have := key.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h3 2)
      (by positivity))
    rw [mul_pow, div_pow] at this
    field_simp at this
    nlinarith
  nlinarith [le_abs_self b, abs_nonneg b, norm_nonneg (y.z, y.t)]

end SurfaceSubgroups.NearlyFuchsian
