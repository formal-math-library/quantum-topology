import Canon.Lemmas.RefinedNotions.AngledVolume.DilogarithmModulus
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Weight

/-!
# The tetrahedral weight for small `b`

The modulus of the weight of a shaped tetrahedron is at most `exp (-V/(2πb²))` up to smaller
factors, where `V` is the volume of the ideal tetrahedron with the angles of the shape, and it
decays exponentially in the argument of the dilogarithm.

## Main results

* `RefinedNotions.AngledVolume.exists_norm_posWeight_le`
-/

noncomputable section

open Complex AndersenKashaev Filter Topology QuantumTeichmuller
open Hyperbolic (lobachevsky)
open scoped Real

namespace RefinedNotions.AngledVolume

/-- The volume of an ideal tetrahedron with two of its angles over `π`. -/
def angleVolume (a₁ a₃ : ℝ) : ℝ :=
  lobachevsky (π * a₁) + lobachevsky (π * a₃) + lobachevsky (π * (1 - a₁ - a₃))

/-- **The modulus of the weight of a shaped tetrahedron for small `b`.** -/
theorem exists_norm_posWeight_le {a₁ a₃ : ℝ} (h₁ : 0 < a₁) (h₃ : 0 < a₃) (h : a₁ + a₃ < 1) {η : ℝ}
    (hη : 0 < η) : ∃ δ b₀ : ℝ, 0 < δ ∧ 0 < b₀ ∧ ∀ b : ℝ, 0 < b → b < b₀ → ∀ u x₀ : ℝ,
      ‖posWeight b (b + b⁻¹) a₁ a₃ u x₀‖ ≤
        Real.exp (-(angleVolume a₁ a₃ - η) / (2 * π * b ^ 2) - δ * |u| / b) := by
  have hπ := Real.pi_pos
  set f : ℝ × ℝ → ℝ := fun q => lobachevsky (π - (1 - a₁) * π * (1 + q.1)) +
    lobachevsky (π * a₃ * (1 + q.1) + q.2) +
    lobachevsky ((1 - a₁) * π * (1 + q.1) - (π * a₃ * (1 + q.1) + q.2)) with hf
  have hfc : Continuous f := by
    have := Hyperbolic.lobachevsky_continuous
    fun_prop
  have hf0 : f (0, 0) = angleVolume a₁ a₃ := by
    simp only [hf, angleVolume]
    ring_nf
  have hev : ∀ g : ℝ × ℝ → ℝ, Continuous g → ∀ v, v < g (0, 0) → ∀ᶠ q in 𝓝 (0, 0), v < g q :=
    fun g hg v hv => hg.continuousAt.eventually_const_lt hv
  have h1 := hev f hfc (angleVolume a₁ a₃ - η / 2) (by rw [hf0]; linarith)
  have h2 := hev (fun q => π * a₃ * (1 + q.1) + q.2) (by fun_prop) 0 (by simpa using mul_pos hπ h₃)
  have h3 := hev (fun q => (1 - a₁) * π * (1 + q.1) - (π * a₃ * (1 + q.1) + q.2)) (by fun_prop) 0
    (by simp; nlinarith)
  have h4 := hev (fun q => (1 - a₁ / 2) * π - (1 - a₁) * π * (1 + q.1)) (by fun_prop) 0
    (by simp; nlinarith)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (h1.and (h2.and (h3.and h4)))
  obtain ⟨C, hC⟩ := QuantisationTheory.FiveTwo.exists_faddeevPhi_semiclassical_strip
    (Y := (1 - a₁ / 2) * π) (by nlinarith)
  set b₀ : ℝ := min (min 1 (ε / 2)) (η / (4 * π * (|C| + 1))) with hb₀
  refine ⟨ε / 2, b₀, by positivity, by positivity, fun b hb hb' u x₀ => ?_⟩
  obtain ⟨hbm, hbη⟩ := lt_min_iff.1 hb'
  obtain ⟨hb1, hbε⟩ := lt_min_iff.1 hbm
  have hb2 : b ^ 2 ≤ b := by nlinarith
  set r : ℝ := 2 * π * b * u with hr
  set c : ℝ := (1 - a₁) * π * (1 + b ^ 2) with hc
  set d : ℝ := if 0 ≤ u then ε / 2 else -(ε / 2) with hd
  have hdr : d * r = ε / 2 * |r| := by
    rw [hd, hr, abs_mul, abs_of_pos (by positivity : 0 < 2 * π * b)]
    split_ifs with h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_neg (not_le.1 h0)]; ring
  have hda : |d| < ε := by
    rw [hd]
    split_ifs
    · rw [abs_of_pos (by positivity)]; linarith
    · rw [abs_neg, abs_of_pos (by positivity)]; linarith
  obtain ⟨q1, q2, q3, q4⟩ := hball (y := (b ^ 2, d)) (by
    rw [Prod.dist_eq, Real.dist_0_eq_abs, Real.dist_0_eq_abs, abs_of_nonneg (sq_nonneg b)]
    exact max_lt (by linarith) hda)
  simp only at q1 q2 q3 q4
  rw [← hc] at q3 q4
  rw [sub_pos] at q3 q4
  have hc0 : 0 < c := by linarith
  have hcπ : c < π := q4.trans (mul_lt_of_lt_one_left hπ (by linarith))
  have hS := lobachevsky_add_le_re_sinhMoment q2 q3 hcπ r
  obtain ⟨R, hR, hΦ⟩ := hC b hb hb1.le (r - c * I) (by
    simpa [abs_of_pos hc0] using q4.le)
  have hb0 : (b : ℂ) ≠ 0 := ofReal_ne_zero.2 hb.ne'
  have hπ0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
  have hz : (u : ℂ) - (1 - a₁) * (((b + b⁻¹ : ℝ) : ℂ) / 2) * I = (r - c * I) / (2 * π * b) := by
    rw [hr, hc]
    push_cast
    field_simp
    ring
  have hnorm : ‖posWeight b (b + b⁻¹) a₁ a₃ u x₀‖ =
      Real.exp (π * (b + b⁻¹) * a₃ * u - ((sinhMoment 0 (r - c * I)).re / b ^ 2 + R.re)) := by
    rw [posWeight, hz, faddeevPhiC_ofReal hb, hΦ, norm_div, norm_exp, norm_exp, ← Real.exp_sub]
    congr 2
    · simp
    · rw [add_re, ← ofReal_pow, div_ofReal_re]
  rw [hnorm]
  refine Real.exp_le_exp.2 ?_
  have hRe : -R.re ≤ |C| * b ^ 2 := (neg_le_abs _).trans ((abs_re_le_norm R).trans
    (hR.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg b))))
  have hCb : |C| * b ^ 2 ≤ η / 2 / (2 * π * b ^ 2) := by
    rw [lt_div_iff₀ (by positivity)] at hbη
    rw [le_div_iff₀ (by positivity)]
    calc |C| * b ^ 2 * (2 * π * b ^ 2) ≤ |C| * b * (2 * π * 1) := by
          gcongr
          exact hb2.trans hb1.le
      _ ≤ b * (4 * π * (|C| + 1)) / 2 := by linarith [mul_pos hb hπ]
      _ ≤ η / 2 := by linarith
  have e1 : π * (b + b⁻¹) * a₃ * u = π * a₃ * (1 + b ^ 2) * r / (2 * π * b ^ 2) := by
    rw [hr]; field_simp; ring
  have e2 : (sinhMoment 0 (r - c * I)).re / b ^ 2 =
      2 * π * (sinhMoment 0 (r - c * I)).re / (2 * π * b ^ 2) := by
    field_simp
  have e3 : ε / 2 * |u| / b = ε / 2 * |r| / (2 * π * b ^ 2) := by
    rw [hr, abs_mul, abs_of_pos (by positivity : 0 < 2 * π * b)]; field_simp
  have key : (π * a₃ * (1 + b ^ 2) * r - 2 * π * (sinhMoment 0 (r - c * I)).re + η / 2) /
      (2 * π * b ^ 2) ≤ (-(angleVolume a₁ a₃ - η) - ε / 2 * |r|) / (2 * π * b ^ 2) :=
    div_le_div_of_nonneg_right (by linarith [hdr, add_mul (π * a₃ * (1 + b ^ 2)) d r])
      (by positivity)
  rw [e1, e2, e3, ← sub_div]
  rw [add_div, sub_div] at key
  linarith

end RefinedNotions.AngledVolume

end
