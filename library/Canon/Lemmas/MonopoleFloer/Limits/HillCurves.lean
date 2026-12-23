/-
Curves near zero in inner product spaces.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Curves near zero

Let `φ n` be curves in an inner product space whose velocities converge in square mean, and let `k`
be a smooth function with `k x = 0` for `1 ≤ x`.  If the radii `δ n` tend to zero, then the
velocities of `k (‖φ n‖² / δ n²) φ n` tend to zero in square mean: where a curve is small, its
velocity is small for most times.

## Main results

* `MonopoleFloer.tendsto_integral_deriv_hill`: the velocities.
* `MonopoleFloer.tendsto_integral_hill`: the same for other derivatives of the curves.
-/

open scoped ContDiff RealInnerProductSpace Topology
open Set MeasureTheory Filter

noncomputable section

namespace MonopoleFloer

variable {E : Type*} [NormedAddCommGroup E]

/-- The factor `(1 + ‖v‖² / r²)^(-1/2)`, which makes vectors shorter than `r`. -/
def shortFactor (r : ℝ) (v : E) : ℝ := (√(1 + ‖v‖ ^ 2 / r ^ 2))⁻¹

theorem shortFactor_nonneg (r : ℝ) (v : E) : 0 ≤ shortFactor r v :=
  inv_nonneg.2 (Real.sqrt_nonneg _)

theorem shortFactor_le_one (r : ℝ) (v : E) : shortFactor r v ≤ 1 :=
  inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (le_add_of_nonneg_right (by positivity)))

variable [InnerProductSpace ℝ E]

/-- Let `a` be a Cauchy sequence and let `b` be bounded by `a` and tend to zero weakly.  Then what is
bounded by their product tends to zero. -/
theorem tendsto_integral_sq_of_weak {a b c : ℕ → ℝ → E} (ha : ∀ n, Continuous (a n))
    (hb : ∀ n, Continuous (b n)) (hc : ∀ n, Continuous (c n)) {C D : ℝ} (hD : 0 ≤ D)
    (hbC : ∀ n t, ‖b n t‖ ≤ C * ‖a n t‖) (hcD : ∀ n t, ‖c n t‖ ^ 2 ≤ D * ⟪a n t, b n t⟫)
    (h1 : Tendsto (fun i : ℕ × ℕ => ∫ t in (0 : ℝ)..1, ‖a i.1 t - a i.2 t‖ ^ 2) atTop (𝓝 0))
    (h2 : ∀ j, Tendsto (fun n => ∫ t in (0 : ℝ)..1, ⟪a j t, b n t⟫) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ t in (0 : ℝ)..1, ‖c n t‖ ^ 2) atTop (𝓝 0) := by
  have hi {f : ℝ → ℝ} (hf : Continuous f) : IntervalIntegrable f volume 0 1 :=
    hf.intervalIntegrable _ _
  have hm {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (h : ∀ t, f t ≤ g t) :
      ∫ t in (0 : ℝ)..1, f t ≤ ∫ t in (0 : ℝ)..1, g t :=
    intervalIntegral.integral_mono_on zero_le_one (hi hf) (hi hg) fun t _ => h t
  have h3 (i j : ℕ) : ∫ t in (0 : ℝ)..1, ‖a i t‖ ^ 2 ≤
      2 * (∫ t in (0 : ℝ)..1, ‖a i t - a j t‖ ^ 2) + 2 * ∫ t in (0 : ℝ)..1, ‖a j t‖ ^ 2 := by
    refine (hm (g := fun t => 2 * ‖a i t - a j t‖ ^ 2 + 2 * ‖a j t‖ ^ 2) (by fun_prop)
      (by fun_prop) fun t => ?_).trans_eq ?_
    · have h4 := norm_add_le (a i t - a j t) (a j t)
      rw [sub_add_cancel] at h4
      nlinarith [sq_nonneg (‖a i t - a j t‖ - ‖a j t‖), norm_nonneg (a i t)]
    · rw [intervalIntegral.integral_add (hi (by fun_prop)) (hi (by fun_prop)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have h4 (ε : ℝ) (hε : 0 < ε) : ∃ N, ∀ n ≥ N, ∀ j ≥ N,
      ∫ t in (0 : ℝ)..1, ‖a n t - a j t‖ ^ 2 ≤ ε := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.eventually_le_const hε)
    exact ⟨max N.1 N.2, fun n hn j hj => hN (n, j)
      ⟨(le_max_left _ _).trans hn, (le_max_right _ _).trans hj⟩⟩
  have h0 (f : ℝ → E) : 0 ≤ ∫ t in (0 : ℝ)..1, ‖f t‖ ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ => sq_nonneg _
  obtain ⟨N₀, hN₀⟩ := h4 1 one_pos
  set M := 2 * 1 + 2 * ∫ t in (0 : ℝ)..1, ‖a N₀ t‖ ^ 2
  have hM0 : 0 < M := by linarith [h0 (a N₀)]
  refine tendsto_order.2 ⟨fun ε hε => .of_forall fun n => hε.trans_le (h0 _), fun ε hε => ?_⟩
  -- the weight in Young's inequality
  set l := ε / (4 * (D + 1) * (C ^ 2 + 1) * M)
  have hl : 0 < l := by positivity
  obtain ⟨N, hN⟩ := h4 (l * ε / (2 * (D + 1))) (by positivity)
  set j := max N₀ N
  filter_upwards [eventually_ge_atTop j,
    (h2 j).eventually_lt_const (show 0 < ε / (4 * (D + 1)) by positivity)] with n hn hn'
  have h5 : ∫ t in (0 : ℝ)..1, ‖c n t‖ ^ 2 ≤ D * ((4 * l)⁻¹ *
      (∫ t in (0 : ℝ)..1, ‖a n t - a j t‖ ^ 2) + l * C ^ 2 * (∫ t in (0 : ℝ)..1, ‖a n t‖ ^ 2) +
        ∫ t in (0 : ℝ)..1, ⟪a j t, b n t⟫) := by
    refine (hm (g := fun t => D * ((4 * l)⁻¹ * ‖a n t - a j t‖ ^ 2 + l * C ^ 2 * ‖a n t‖ ^ 2 +
      ⟪a j t, b n t⟫)) (by fun_prop) (by fun_prop) fun t => (hcD n t).trans
        (mul_le_mul_of_nonneg_left ?_ hD)).trans_eq ?_
    · have h6 : ⟪a n t, b n t⟫ = ⟪a n t - a j t, b n t⟫ + ⟪a j t, b n t⟫ := by
        rw [← inner_add_left, sub_add_cancel]
      have h7 := (real_inner_le_norm (a n t - a j t) (b n t)).trans
        (mul_le_mul_of_nonneg_left (hbC n t) (norm_nonneg _))
      have h8 : (4 * l)⁻¹ * ‖a n t - a j t‖ ^ 2 + l * C ^ 2 * ‖a n t‖ ^ 2 -
          ‖a n t - a j t‖ * (C * ‖a n t‖) =
            (4 * l)⁻¹ * (‖a n t - a j t‖ - 2 * l * (C * ‖a n t‖)) ^ 2 := by
        field_simp
        ring
      have h9 : 0 ≤ (4 * l)⁻¹ * (‖a n t - a j t‖ - 2 * l * (C * ‖a n t‖)) ^ 2 := by positivity
      linarith
    · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
        (hi (by fun_prop)) (hi (by fun_prop)), intervalIntegral.integral_add
        (hi (by fun_prop)) (hi (by fun_prop)), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
  have h6 : ∫ t in (0 : ℝ)..1, ‖a n t‖ ^ 2 ≤ M := (h3 n N₀).trans (add_le_add
    (mul_le_mul_of_nonneg_left (hN₀ n ((le_max_left _ _).trans hn) N₀ le_rfl) zero_le_two) le_rfl)
  refine (h5.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (mul_le_mul_of_nonneg_left
    (hN n ((le_max_right _ _).trans hn) j (le_max_right _ _)) (by positivity))
      (mul_le_mul_of_nonneg_left h6 (by positivity))) hn'.le) hD)).trans_lt ?_
  have h7 : (4 * l)⁻¹ * (l * ε / (2 * (D + 1))) = ε / (D + 1) / 8 := by
    field_simp
    norm_num
  have h8 : l * C ^ 2 * M = ε / (D + 1) / 4 * (C ^ 2 / (C ^ 2 + 1)) := by
    simp only [l]
    field_simp
  have h9 : C ^ 2 / (C ^ 2 + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have h10 : D * (ε / (D + 1)) ≤ ε := by
    rw [mul_div_left_comm]
    exact mul_le_of_le_one_right hε.le ((div_le_one (by positivity)).2 (by linarith))
  have h11 : 0 < ε / (D + 1) := by positivity
  rw [h7, h8, show ε / (4 * (D + 1)) = ε / (D + 1) / 4 by field_simp]
  nlinarith [mul_nonneg hD (mul_nonneg h11.le (sub_nonneg.2 h9))]

/-- Derivatives of small curves are small in the weak sense. -/
theorem tendsto_integral_inner_deriv {ψ : ℝ → E} (hψ : ContDiff ℝ ∞ ψ) {p : ℕ → ℝ → E}
    (hp : ∀ n, ContDiff ℝ ∞ (p n)) {δ : ℕ → ℝ} (hpδ : ∀ n t, ‖p n t‖ ≤ δ n)
    (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => ∫ t in (0 : ℝ)..1, ⟪ψ t, deriv (p n) t⟫) atTop (𝓝 0) := by
  have hc {f : ℝ → E} (hf : ContDiff ℝ ∞ f) : Continuous (deriv f) :=
    (contDiff_infty_iff_deriv.1 hf).2.continuous
  have hd {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (t : ℝ) : HasDerivAt f (deriv f t) t :=
    (hf.differentiable (by simp) t).hasDerivAt
  have hcψ := hc hψ
  have h1 (n : ℕ) : ∫ t in (0 : ℝ)..1, ⟪ψ t, deriv (p n) t⟫ =
      ⟪ψ 1, p n 1⟫ - ⟪ψ 0, p n 0⟫ - ∫ t in (0 : ℝ)..1, ⟪deriv ψ t, p n t⟫ := by
    have hcp := hc (hp n)
    have hψc := hψ.continuous
    have hpc := (hp n).continuous
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (fun t _ => (hd hψ t).inner ℝ (hd (hp n) t)) (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)] at h2
    linarith
  have h2 : Tendsto (fun n => (‖ψ 1‖ + ‖ψ 0‖ + ∫ t in (0 : ℝ)..1, ‖deriv ψ t‖) * δ n) atTop
      (𝓝 0) := by simpa using hδ.const_mul _
  refine squeeze_zero_norm (fun n => ?_) h2
  have h3 (v : E) (t : ℝ) : |⟪v, p n t⟫| ≤ ‖v‖ * δ n :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hpδ n t) (norm_nonneg v))
  have h4 : |∫ t in (0 : ℝ)..1, ⟪deriv ψ t, p n t⟫| ≤ (∫ t in (0 : ℝ)..1, ‖deriv ψ t‖) * δ n := by
    rw [← intervalIntegral.integral_mul_const]
    exact intervalIntegral.norm_integral_le_of_norm_le (f := fun t => ⟪deriv ψ t, p n t⟫)
      (g := fun t => ‖deriv ψ t‖ * δ n)
      zero_le_one (ae_of_all _ fun t _ => h3 (deriv ψ t) t)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [h1, Real.norm_eq_abs]
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add (h3 _ 1) (h3 _ 0)))
    h4).trans_eq (by ring))

section Factor

variable {r : ℝ} (hr : 0 < r)
include hr

theorem norm_shortFactor_smul_le (v : E) : ‖shortFactor r v • v‖ ≤ r := by
  have h1 : 0 < 1 + ‖v‖ ^ 2 / r ^ 2 := by positivity
  rw [shortFactor, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.2 h1),
    inv_mul_le_iff₀ (Real.sqrt_pos.2 h1)]
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, Real.sq_sqrt h1.le]
  field_simp
  linarith [sq_nonneg r]

theorem contDiff_shortFactor : ContDiff ℝ ∞ (shortFactor r : E → ℝ) := by
  have h1 (v : E) : 0 < 1 + ‖v‖ ^ 2 / r ^ 2 := by positivity
  exact ((contDiff_const.add ((contDiff_norm_sq ℝ).div_const _)).sqrt fun v => (h1 v).ne').inv
    fun v => (Real.sqrt_pos.2 (h1 v)).ne'

/-- The scalar product of the velocities of a curve and the shortened curve. -/
theorem exists_deriv_shortFactor_smul {φ : ℝ → E} {φ' : E} {t : ℝ} (hφ : HasDerivAt φ φ' t) :
    ∃ v, HasDerivAt (fun t => shortFactor r (φ t) • φ t) v t ∧ ‖v‖ ≤ 2 * ‖φ'‖ ∧
      shortFactor r (φ t) ^ 3 * ‖φ'‖ ^ 2 ≤ ⟪φ', v⟫ := by
  have h1 : 0 < 1 + ‖φ t‖ ^ 2 / r ^ 2 := by positivity
  have h2 : HasDerivAt (fun t => 1 + ‖φ t‖ ^ 2 / r ^ 2) (2 * ⟪φ t, φ'⟫ / r ^ 2) t :=
    (hφ.norm_sq.div_const _).const_add 1
  have h3 := ((h2.sqrt h1.ne').fun_inv (Real.sqrt_pos.2 h1).ne').smul hφ
  set m := shortFactor r (φ t) with hm
  have hm0 : 0 < m := inv_pos.2 (Real.sqrt_pos.2 h1)
  have hm2 : m ^ 2 * (1 + ‖φ t‖ ^ 2 / r ^ 2) = 1 := by
    rw [hm, shortFactor, inv_pow, Real.sq_sqrt h1.le, inv_mul_cancel₀ h1.ne']
  have hm1 : m ≤ 1 := by
    have : 0 ≤ ‖φ t‖ ^ 2 / r ^ 2 := by positivity
    nlinarith
  have h4 : HasDerivAt (fun t => shortFactor r (φ t) • φ t)
      (m • φ' - (⟪φ t, φ'⟫ / r ^ 2 * m ^ 3) • φ t) t := by
    refine h3.congr_deriv ?_
    rw [sub_eq_add_neg, ← neg_smul]
    congr 2
    have h5 := (Real.sqrt_pos.2 h1).ne'
    rw [hm, shortFactor]
    generalize √(1 + ‖φ t‖ ^ 2 / r ^ 2) = y at h5 ⊢
    field_simp
  have h5 := abs_real_inner_le_norm (φ t) φ'
  have h6 : ⟪φ t, φ'⟫ ^ 2 / r ^ 2 ≤ ‖φ t‖ ^ 2 / r ^ 2 * ‖φ'‖ ^ 2 := by
    rw [div_mul_eq_mul_div, ← mul_pow]
    exact div_le_div_of_nonneg_right (sq_le_sq.2 (h5.trans (le_abs_self _))) (sq_nonneg r)
  have h7 : 0 ≤ ‖φ t‖ ^ 2 / r ^ 2 := by positivity
  refine ⟨_, h4, ?_, ?_⟩
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hm0, abs_mul,
      abs_div, abs_of_nonneg (sq_nonneg r), abs_of_pos (pow_pos hm0 3), two_mul]
    refine add_le_add (mul_le_of_le_one_left (norm_nonneg _) hm1) ?_
    have h8 : |⟪φ t, φ'⟫| / r ^ 2 * m ^ 3 * ‖φ t‖ ≤ ‖φ t‖ ^ 2 / r ^ 2 * m ^ 3 * ‖φ'‖ := by
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right h5 (sq_nonneg r)) (pow_pos hm0 3).le)
          (norm_nonneg _)).trans_eq ?_
      ring
    refine h8.trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
    nlinarith [mul_nonneg h7 (sq_nonneg m)]
  · rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm (φ t)]
    have h8 := mul_le_mul_of_nonneg_right h6 (pow_pos hm0 3).le
    have h9 : m * ‖φ'‖ ^ 2 = m ^ 3 * ‖φ'‖ ^ 2 + ‖φ t‖ ^ 2 / r ^ 2 * ‖φ'‖ ^ 2 * m ^ 3 := by
      linear_combination (-(m * ‖φ'‖ ^ 2)) * hm2
    calc _ = m * ‖φ'‖ ^ 2 - ‖φ t‖ ^ 2 / r ^ 2 * ‖φ'‖ ^ 2 * m ^ 3 := by linarith
      _ ≤ m * ‖φ'‖ ^ 2 - ⟪φ t, φ'⟫ ^ 2 / r ^ 2 * m ^ 3 := by linarith
      _ = _ := by ring

end Factor

variable {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k) (hk1 : ∀ x, 1 ≤ x → k x = 0)
include hk hk1

omit [InnerProductSpace ℝ E] in
variable (E) in
/-- Hills are small where vectors are not short. -/
theorem exists_hill_sq_le : ∃ K, 0 ≤ K ∧ ∀ r > 0, ∀ v : E,
    (|k (‖v‖ ^ 2 / r ^ 2)| + 2 * |deriv k (‖v‖ ^ 2 / r ^ 2)| * (‖v‖ ^ 2 / r ^ 2)) ^ 2 ≤
      K * shortFactor r v ^ 3 := by
  have h1 : Continuous (deriv k) := (contDiff_infty_iff_deriv.1 hk).2.continuous
  have h2 := hk.continuous
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (f := fun x => (|k x| + 2 * |deriv k x| * x) ^ 2) (by fun_prop)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (by simp))
  refine ⟨4 * K, by positivity, fun r hr v => ?_⟩
  have h3 : 0 < 1 + ‖v‖ ^ 2 / r ^ 2 := by positivity
  have h4 : 0 < shortFactor r v := inv_pos.2 (Real.sqrt_pos.2 h3)
  have h5 : shortFactor r v ^ 2 * (1 + ‖v‖ ^ 2 / r ^ 2) = 1 := by
    rw [shortFactor, inv_pow, Real.sq_sqrt h3.le, inv_mul_cancel₀ h3.ne']
  have h6 : 0 ≤ ‖v‖ ^ 2 / r ^ 2 := by positivity
  generalize ‖v‖ ^ 2 / r ^ 2 = x at h5 h6 ⊢
  rcases le_or_gt x 1 with hx | hx
  · have h7 := (le_abs_self _).trans (hK x ⟨h6, hx⟩)
    have h8 : 1 / 2 ≤ shortFactor r v ^ 2 := by nlinarith [sq_nonneg (shortFactor r v)]
    have h9 : 1 / 2 ≤ shortFactor r v := by nlinarith
    have h10 : 1 / 4 ≤ shortFactor r v ^ 3 := by nlinarith
    nlinarith
  · have h7 : k =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds hx] with y hy using hk1 y (le_of_lt hy)
    rw [h7.deriv_eq, h7.self_of_nhds]
    simp only [deriv_const, abs_zero, mul_zero, zero_mul, add_zero, zero_pow two_ne_zero]
    positivity

omit hk1 in
/-- The velocity of a curve on a hill. -/
theorem norm_deriv_hill_le (r : ℝ) {φ : ℝ → E} {φ' : E} {t : ℝ} (hφ : HasDerivAt φ φ' t) :
    ‖deriv (fun t => k (‖φ t‖ ^ 2 / r ^ 2) • φ t) t‖ ≤ (|k (‖φ t‖ ^ 2 / r ^ 2)| +
      2 * |deriv k (‖φ t‖ ^ 2 / r ^ 2)| * (‖φ t‖ ^ 2 / r ^ 2)) * ‖φ'‖ := by
  have h1 : deriv (fun t => k (‖φ t‖ ^ 2 / r ^ 2) • φ t) t = _ :=
    (((hk.differentiable (by simp) _).hasDerivAt.comp t (hφ.norm_sq.div_const (r ^ 2))).smul
      hφ).deriv
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_mul, add_mul]
  refine add_le_add le_rfl ?_
  simp only [Real.norm_eq_abs, abs_div, abs_mul, abs_two, abs_of_nonneg (sq_nonneg r)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) zero_le_two) (sq_nonneg _))
      (abs_nonneg _)) (norm_nonneg _)).trans_eq ?_
  ring

variable {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hδ0 : Tendsto δ atTop (𝓝 0)) {φ : ℕ → ℝ → E}
include hδ hδ0

/-- **Curves near zero have small velocities** for most times: the velocities. -/
theorem tendsto_integral_deriv_hill (hφ : ∀ n, ContDiff ℝ ∞ (φ n))
    (h : Tendsto (fun i : ℕ × ℕ => ∫ t in (0 : ℝ)..1, ‖deriv (φ i.1) t - deriv (φ i.2) t‖ ^ 2) atTop
      (𝓝 0)) :
    Tendsto (fun n => ∫ t in (0 : ℝ)..1,
      ‖deriv (fun t => k (‖φ n t‖ ^ 2 / δ n ^ 2) • φ n t) t‖ ^ 2) atTop (𝓝 0) := by
  obtain ⟨K, hK0, hK⟩ := exists_hill_sq_le E hk hk1
  have hd {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (t : ℝ) : HasDerivAt f (deriv f t) t :=
    (hf.differentiable (by simp) t).hasDerivAt
  have hc {f : ℝ → E} (hf : ContDiff ℝ ∞ f) : Continuous (deriv f) :=
    (contDiff_infty_iff_deriv.1 hf).2.continuous
  have hp (n : ℕ) : ContDiff ℝ ∞ fun t => shortFactor (δ n) (φ n t) • φ n t :=
    ((contDiff_shortFactor (hδ n)).comp (hφ n)).smul (hφ n)
  have hf (n : ℕ) : ContDiff ℝ ∞ fun t => k (‖φ n t‖ ^ 2 / δ n ^ 2) • φ n t :=
    (hk.comp (((hφ n).norm_sq ℝ).div_const _)).smul (hφ n)
  refine tendsto_integral_sq_of_weak (fun n => hc (hφ n)) (fun n => hc (hp n)) (fun n => hc (hf n))
    hK0 (C := 2) (fun n t => ?_) (fun n t => ?_) h fun j => tendsto_integral_inner_deriv
      (contDiff_infty_iff_deriv.1 (hφ j)).2 hp (fun n t => norm_shortFactor_smul_le (hδ n) _) hδ0
  · obtain ⟨v, hv, h1, -⟩ := exists_deriv_shortFactor_smul (hδ n) (hd (hφ n) t)
    rwa [hv.deriv]
  · obtain ⟨v, hv, -, h1⟩ := exists_deriv_shortFactor_smul (hδ n) (hd (hφ n) t)
    rw [hv.deriv]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 hK0)
    rw [← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hK (δ n) (hδ n) (φ n t)) (sq_nonneg _))
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_deriv_hill_le hk (δ n) (hd (hφ n) t)) 2

/-- **Curves near zero have small derivatives** for most times: an operator with an adjoint. -/
theorem tendsto_integral_hill {A B : E → E} (hAB : ∀ v w, ⟪A v, w⟫ = ⟪v, B w⟫)
    (hφ : ∀ n, Continuous (φ n)) (hA : ∀ n, Continuous fun t => A (φ n t))
    (hB : ∀ n, Continuous fun t => B (A (φ n t)))
    (h : Tendsto (fun i : ℕ × ℕ => ∫ t in (0 : ℝ)..1, ‖A (φ i.1 t) - A (φ i.2 t)‖ ^ 2) atTop
      (𝓝 0)) :
    Tendsto (fun n => ∫ t in (0 : ℝ)..1, ‖k (‖φ n t‖ ^ 2 / δ n ^ 2) • A (φ n t)‖ ^ 2) atTop
      (𝓝 0) := by
  obtain ⟨K, hK0, hK⟩ := exists_hill_sq_le E hk hk1
  have hm (n : ℕ) : Continuous fun t => shortFactor (δ n) (φ n t) :=
    (contDiff_shortFactor (hδ n)).continuous.comp (hφ n)
  have hm1 (n : ℕ) (t : ℝ) := And.intro (shortFactor_nonneg (δ n) (φ n t))
    (shortFactor_le_one (δ n) (φ n t))
  have hkc := hk.continuous
  refine tendsto_integral_sq_of_weak (b := fun n t => shortFactor (δ n) (φ n t) • A (φ n t)) hA
    (fun n => (hm n).smul (hA n)) (fun n => ?_) hK0 (C := 1) (fun n t => ?_) (fun n t => ?_) h
      fun j => ?_
  · exact (hkc.comp (((hφ n).norm.pow 2).div_const _)).smul (hA n)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hm1 n t).1]
    exact mul_le_mul_of_nonneg_right (hm1 n t).2 (norm_nonneg _)
  · rw [norm_smul, mul_pow, real_inner_smul_right, real_inner_self_eq_norm_sq, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ ((hK (δ n) (hδ n) (φ n t)).trans
      (mul_le_mul_of_nonneg_left (pow_le_of_le_one (hm1 n t).1 (hm1 n t).2 three_ne_zero) hK0)))
        (sq_nonneg _)
    exact pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_right (by positivity)) 2
  · have h1 : Tendsto (fun n => (∫ t in (0 : ℝ)..1, ‖B (A (φ j t))‖) * δ n) atTop (𝓝 0) := by
      simpa using hδ0.const_mul (∫ t in (0 : ℝ)..1, ‖B (A (φ j t))‖)
    refine squeeze_zero_norm (fun n => ?_) h1
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one (ae_of_all _ fun t _ => ?_)
      (((hB j).norm.mul_const _).intervalIntegrable _ _)
    rw [real_inner_smul_right, real_inner_comm, hAB, ← real_inner_smul_left, real_inner_comm]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (norm_shortFactor_smul_le (hδ n) _) (norm_nonneg _))

end MonopoleFloer
