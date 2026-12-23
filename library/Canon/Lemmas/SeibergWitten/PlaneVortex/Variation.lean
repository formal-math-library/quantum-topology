/-
The holomorphic variations of a vortex.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.LineDerivative

/-!
# The variations of a vortex

Let `P exp g` be a vortex and `R` a polynomial of smaller degree than `P`. In a suitable gauge the
derivative of the vortex in the direction of `R` is `(R + P γ) exp g`, where `γ` is the complex
linear part of the derivative of the potential.

## Main definition

* `SeibergWitten.PlaneVortex.variation`: the function `γ`.

## Main results

* `SeibergWitten.PlaneVortex.laplacian_variation`: its equation.
* `SeibergWitten.PlaneVortex.exists_norm_sq_variation_le`: the variations decay exponentially away
  from the zeros of the vortex, with constants that depend on the degree only.
-/

open Complex Filter InnerProductSpace Laplacian Polynomial StableMappingClass.Moduli Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.PlaneVortex

variable {κ : ℝ} {P R : ℂ[X]} {z : ℂ}

variable (κ P R) in
/-- The complex linear part of the derivative of the potential in the direction of the polynomial
`R`. -/
def variation (z : ℂ) : ℂ :=
  lineDerivPotential κ P R z - I * lineDerivPotential κ P (C I * R) z

theorem contDiff_variation (hκ : 0 < κ) (hP : P.Monic) (hR : R.degree < P.degree) :
    ContDiff ℝ ∞ (variation κ P R) :=
  (ofRealCLM.contDiff.comp (contDiff_lineDerivPotential hκ hP hR)).sub
    (contDiff_const.mul (ofRealCLM.contDiff.comp (contDiff_lineDerivPotential hκ hP
      ((degree_C_mul I_ne_zero).trans_lt hR))))

/-- The linearised equation for the complex derivative. -/
theorem laplacian_variation (hκ : 0 < κ) (hP : P.Monic) (hR : R.degree < P.degree) (z : ℂ) :
    Δ (variation κ P R) z = 2 * κ * Real.exp (2 * potential κ P z) *
      (conj (P.eval z) * (R.eval z + P.eval z * variation κ P R z)) := by
  have h1 := contDiff_lineDerivPotential hκ hP hR
  have h2 := contDiff_lineDerivPotential hκ hP ((degree_C_mul I_ne_zero).trans_lt hR)
  have h3 (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f) : Δ (fun w => (f w : ℂ)) z = Δ f z :=
    (contDiff_infty.1 hf 2).contDiffAt.laplacian_CLM_comp_left (l := ofRealCLM)
  have c1 : ContDiff ℝ 2 fun w => (lineDerivPotential κ P R w : ℂ) :=
    ofRealCLM.contDiff.comp (contDiff_infty.1 h1 2)
  have c2 : ContDiff ℝ 2 fun w => (lineDerivPotential κ P (C I * R) w : ℂ) :=
    ofRealCLM.contDiff.comp (contDiff_infty.1 h2 2)
  have h4 : Δ (variation κ P R) z = Δ (fun w => (lineDerivPotential κ P R w : ℂ)) z -
      I * Δ (fun w => (lineDerivPotential κ P (C I * R) w : ℂ)) z := by
    have h5 : ContDiff ℝ 2 (I • fun w => (lineDerivPotential κ P (C I * R) w : ℂ)) :=
      contDiff_const.smul c2
    exact (c1.contDiffAt.laplacian_sub h5.contDiffAt).trans
      (congrArg _ (laplacian_smul I c2.contDiffAt))
  rw [h4, h3 _ h1, h3 _ h2, laplacian_lineDerivPotential hκ hP hR,
    laplacian_lineDerivPotential hκ hP ((degree_C_mul I_ne_zero).trans_lt hR), variation]
  generalize lineDerivPotential κ P R z = a
  generalize lineDerivPotential κ P (C I * R) z = b
  rw [← normSq_eq_norm_sq, normSq_apply, eval_mul, eval_C]
  apply Complex.ext <;> simp <;> ring

/-- **The variations of a vortex are bounded**, and small where the norm of the vortex is close to
one. The constant depends on the degree only. -/
theorem exists_norm_variation_le (hκ : 0 < κ) (m : ℕ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ {P R : ℂ[X]} {K : ℝ}, P.Monic → P.natDegree = m → R.degree < P.degree → 0 < K →
      (∀ z, ‖R.eval z‖ * Real.exp (potential κ P z) ≤ K) → ∀ z,
        ‖variation κ P R z‖ ≤ A * K ∧
        ‖(R.eval z + P.eval z * variation κ P R z) * Real.exp (potential κ P z)‖ ≤
          A * K * √(1 - ‖P.eval z * Real.exp (potential κ P z)‖ ^ 2) := by
  obtain ⟨A, hA, h⟩ := exists_abs_lineDerivPotential_le hκ m
  refine ⟨4 * A + 2, by positivity, fun {P R K} hP hm hR hK hRK z => ?_⟩
  obtain ⟨a1, a2⟩ := h hP hm hR hK hRK z
  obtain ⟨b1, b2⟩ := h hP hm ((degree_C_mul I_ne_zero).trans_lt hR) hK
    (fun z => by simpa using hRK z) z
  have h1 : ‖variation κ P R z‖ ≤ 2 * A * K := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_I, one_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    linarith
  refine ⟨h1.trans (mul_le_mul_of_nonneg_right (by linarith) hK.le), ?_⟩
  set e := Real.exp (potential κ P z)
  have he : 0 < e := Real.exp_pos _
  set u := 1 - ‖P.eval z * e‖ ^ 2
  set x := (R.eval z + P.eval z * variation κ P R z) * e
  have h2 : ‖P.eval z * e‖ * ‖x‖ ≤ 2 * A * K * √u := by
    have h3 : conj (P.eval z * e) * x =
        (((conj (P.eval z) * R.eval z).re + ‖P.eval z‖ ^ 2 * lineDerivPotential κ P R z) *
          Real.exp (2 * potential κ P z) : ℝ) -
        I * (((conj (P.eval z) * (C I * R).eval z).re + ‖P.eval z‖ ^ 2 *
          lineDerivPotential κ P (C I * R) z) * Real.exp (2 * potential κ P z) : ℝ) := by
      have h4 : Real.exp (2 * potential κ P z) = e * e := by rw [two_mul, Real.exp_add]
      simp only [x, variation]
      rw [h4, ← normSq_eq_norm_sq, normSq_apply, eval_mul, eval_C]
      clear_value e
      generalize lineDerivPotential κ P R z = a
      generalize lineDerivPotential κ P (C I * R) z = b
      apply Complex.ext <;> simp <;> ring
    rw [← norm_conj, ← norm_mul, h3]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_I, one_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul, abs_mul, Real.abs_exp]
    linarith
  have hu : 0 ≤ √u := Real.sqrt_nonneg u
  rcases le_total (1 / 2) ‖P.eval z * e‖ with h3 | h3
  · have h4 := mul_le_mul_of_nonneg_right h3 (norm_nonneg x)
    have h5 : 0 ≤ K * √u := by positivity
    linarith
  · have h4 : ‖x‖ ≤ K + 1 / 2 * (2 * A * K) := by
      have h5 : x = R.eval z * e + P.eval z * e * variation κ P R z := by ring
      rw [h5]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_real, Real.norm_of_nonneg he.le]
        exact hRK z
      · rw [norm_mul]
        exact mul_le_mul h3 h1 (norm_nonneg _) (by norm_num)
    have h5 : 1 / 2 ≤ √u := by
      refine Real.le_sqrt_of_sq_le ?_
      have h6 := mul_le_mul h3 h3 (norm_nonneg _) (by norm_num)
      simp only [u]
      linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ (4 * A + 2) * K by positivity)
    have h7 : 0 ≤ A * K := by positivity
    linarith

private theorem norm_wirtingerBar_le {f : ℂ → ℂ} {M : ℝ} (hM : ‖fderiv ℝ f z‖ ≤ M) :
    ‖wirtingerBar f z‖ ≤ M := by
  have h1 := ContinuousLinearMap.le_of_opNorm_le _ hM 1
  have h2 := ContinuousLinearMap.le_of_opNorm_le _ hM I
  rw [norm_one, mul_one] at h1
  rw [norm_I, mul_one] at h2
  rw [wirtingerBar, norm_div, norm_ofNat, div_le_iff₀ two_pos]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_I, one_mul]
  linarith

/-- The derivative of a variation at a point `z` is small if the norm of the vortex is close to one
near `z`. -/
private theorem norm_wirtingerBar_variation_le (hκ : 0 < κ) (hP : P.Monic)
    (hR : R.degree < P.degree) {N T : ℝ} (hN : 0 ≤ N)
    (hγ : ∀ w, ‖variation κ P R w‖ ≤ N ∧
      ‖(R.eval w + P.eval w * variation κ P R w) * Real.exp (potential κ P w)‖ ≤
        N * √(1 - ‖P.eval w * Real.exp (potential κ P w)‖ ^ 2))
    (hT : ∀ w ∈ Metric.closedBall z 2, 1 - ‖P.eval w * Real.exp (potential κ P w)‖ ^ 2 ≤ T) :
    ‖wirtingerBar (variation κ P R) z‖ ≤ (4 + 2 * κ) * N * √(2 * T) := by
  have hs := contDiff_variation hκ hP hR
  have hα (w : ℂ) : ‖P.eval w * Real.exp (potential κ P w)‖ ≤ 1 :=
    (potential_spec hκ hP).2.norm_le_one w
  have hΔ {w : ℂ} {M : ℝ} (h : ‖(R.eval w + P.eval w * variation κ P R w) *
      Real.exp (potential κ P w)‖ ≤ M) : ‖Δ (variation κ P R) w‖ ≤ 2 * κ * M := by
    have h1 : ‖Δ (variation κ P R) w‖ = 2 * κ * (‖P.eval w * Real.exp (potential κ P w)‖ *
        ‖(R.eval w + P.eval w * variation κ P R w) * Real.exp (potential κ P w)‖) := by
      rw [laplacian_variation hκ hP hR, two_mul (potential κ P w), Real.exp_add]
      simp only [norm_mul, norm_conj, norm_real, Real.norm_eq_abs, Real.abs_exp, abs_of_pos hκ,
        ofReal_mul, norm_ofNat]
      ring
    have h2 := mul_le_mul (hα w) h (norm_nonneg _) zero_le_one
    rw [one_mul] at h2
    rw [h1]
    gcongr
  rcases le_total (1 / 2) T with h1 | h1
  · have h2 : 1 ≤ √(2 * T) := Real.one_le_sqrt.2 (by linarith)
    refine norm_wirtingerBar_le ((LaplacianDecay.norm_fderiv_le (M := N) (N := 2 * κ * N)
      (contDiff_infty.1 hs 2) (fun w _ => (hγ w).1) fun w _ => hΔ ?_).trans ?_)
    · exact (hγ w).2.trans
        (mul_le_of_le_one_right hN (Real.sqrt_le_one.2 (sub_le_self _ (sq_nonneg _))))
    · have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (4 + 2 * κ) * N by positivity)
      linarith
  · have hα' {w : ℂ} (hw : w ∈ Metric.closedBall z 2) :
        1 / 2 ≤ ‖P.eval w * Real.exp (potential κ P w)‖ ^ 2 := by linarith [hT w hw]
    have hU : IsOpen {w : ℂ | P.eval w ≠ 0} := isOpen_ne_fun P.continuous continuous_const
    have hzU {w : ℂ} (hw : w ∈ Metric.closedBall z 2) : P.eval w ≠ 0 := fun h2 => by
      have h3 := hα' hw
      rw [h2, zero_mul, norm_zero] at h3
      norm_num at h3
    have hRP {w : ℂ} (hw : P.eval w ≠ 0) : AnalyticAt ℂ (fun w => R.eval w / P.eval w) w :=
      (R.differentiable.analyticAt w).div (P.differentiable.analyticAt w) hw
    have h2 : wirtingerBar (variation κ P R) z =
        wirtingerBar (fun w => R.eval w / P.eval w + variation κ P R w) z := by
      have h3 := (hRP (hzU (Metric.mem_closedBall_self zero_le_two))).differentiableAt
      rw [(wirtinger_add (h3.restrictScalars ℝ) (hs.differentiable (by simp) z)).2,
        (wirtinger_of_differentiableAt h3).2, zero_add]
    have hx {w : ℂ} (hw : w ∈ Metric.closedBall z 2) : ‖(R.eval w + P.eval w * variation κ P R w) *
        Real.exp (potential κ P w)‖ ≤ N * √T := (hγ w).2.trans (by
      gcongr
      exact hT w hw)
    rw [h2]
    refine norm_wirtingerBar_le ((LaplacianDecay.norm_fderiv_le_of_contDiffOn
      (M := N * √(2 * T)) (N := 2 * κ * (N * √(2 * T))) two_pos hU (fun w => hzU) (fun w hw => ?_)
        (fun w hw => ?_) fun w hw => ?_).trans ?_)
    · exact (((hRP hw).contDiffAt.restrict_scalars ℝ).add
        (contDiff_infty.1 hs 2).contDiffAt).contDiffWithinAt
    · have h3 : (R.eval w + P.eval w * variation κ P R w) * Real.exp (potential κ P w) =
          P.eval w * Real.exp (potential κ P w) * (R.eval w / P.eval w + variation κ P R w) := by
        have h4 := hzU hw
        field_simp
      have h4 := hx hw
      rw [h3, norm_mul] at h4
      have h5 : 1 ≤ √2 * ‖P.eval w * Real.exp (potential κ P w)‖ := by
        refine (one_le_sq_iff₀ (by positivity)).1 ?_
        rw [mul_pow, Real.sq_sqrt zero_le_two]
        linarith [hα' hw]
      rw [Real.sqrt_mul zero_le_two]
      linarith [mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg 2), mul_le_mul_of_nonneg_right h5
        (norm_nonneg (R.eval w / P.eval w + variation κ P R w))]
    · have h3 := (hRP (hzU hw)).harmonicAt
      have h4 : Δ (fun w => R.eval w / P.eval w + variation κ P R w) w = Δ (variation κ P R) w :=
        (h3.1.laplacian_add (contDiff_infty.1 hs 2).contDiffAt).trans (by
          rw [h3.2.self_of_nhds, Pi.zero_apply, zero_add])
      rw [h4]
      refine hΔ ((hx hw).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hN))
      linarith [hT w hw, pow_le_one₀ (n := 2) (norm_nonneg _) (hα w)]
    · have h3 : 0 ≤ N * √(2 * T) := by positivity
      rw [finrank_real_complex]
      push_cast
      linarith

/-- **The variations of a vortex decay exponentially** away from its zeros, with constants that
depend on the degree only. -/
theorem exists_norm_sq_variation_le (hκ : 0 < κ) (m : ℕ) : ∃ c B : ℝ, 0 < c ∧ 0 ≤ B ∧
    ∀ {P R : ℂ[X]} {K : ℝ}, P.Monic → P.natDegree = m → R.degree < P.degree → 0 < K →
      (∀ z, ‖R.eval z‖ * Real.exp (potential κ P z) ≤ K) → ∀ z,
        ‖(R.eval z + P.eval z * variation κ P R z) * Real.exp (potential κ P z)‖ ^ 2 ≤
          B * K ^ 2 * (P.roots.map fun a => Real.exp (-c * ‖z - a‖)).sum ∧
        ‖wirtingerBar (variation κ P R) z‖ ^ 2 ≤
          B * K ^ 2 * (P.roots.map fun a => Real.exp (-c * ‖z - a‖)).sum := by
  obtain ⟨A, hA, h⟩ := exists_norm_variation_le hκ m
  obtain ⟨c, B, hc, hB, hle⟩ := exists_one_sub_norm_sq_le hκ m
  refine ⟨c, A ^ 2 * B + ((4 + 2 * κ) * A) ^ 2 * (2 * (Real.exp (2 * c) * B)), hc, by positivity,
    fun {P R K} hP hm hR hK hRK z => ?_⟩
  obtain ⟨hg, hv⟩ := potential_spec hκ hP
  obtain ⟨S, hS⟩ : ∃ S : ℂ → ℝ, S = fun z => (P.roots.map fun a => Real.exp (-c * ‖z - a‖)).sum :=
    ⟨_, rfl⟩
  have hu (z : ℂ) : 1 - ‖P.eval z * Real.exp (potential κ P z)‖ ^ 2 ≤ B * S z := by
    refine (hle hv hP hm (u := fun z => potential κ P z) (ofRealCLM.contDiff.comp hg)
      (fun z => by rw [ofReal_exp]) z).trans_eq ?_
    rw [hS, ← Multiset.sum_map_mul_left]
  have hSw {w : ℂ} (hw : w ∈ Metric.closedBall z 2) : S w ≤ Real.exp (2 * c) * S z := by
    rw [hS, ← Multiset.sum_map_mul_left]
    refine Multiset.sum_map_le_sum_map _ _ fun a _ => ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    have h1 : ‖z - a‖ ≤ 2 + ‖w - a‖ := by
      have h2 := norm_sub_le_norm_sub_add_norm_sub z w a
      rw [mem_closedBall_iff_norm'] at hw
      linarith
    linarith [mul_le_mul_of_nonneg_left h1 hc.le]
  have hAK : 0 ≤ A * K := by positivity
  have h0 : 0 ≤ S z := by
    rw [hS]
    exact Multiset.sum_nonneg (Multiset.forall_mem_map_iff.2 fun a _ => (Real.exp_pos _).le)
  have h1 : 0 ≤ A ^ 2 * K ^ 2 * (B * S z) := by positivity
  have h2 : 0 ≤ ((4 + 2 * κ) * A) ^ 2 * (2 * Real.exp (2 * c)) * K ^ 2 * (B * S z) := by positivity
  rw [← congrFun hS z]
  constructor
  · have h3 := pow_le_pow_left₀ (norm_nonneg _) ((h hP hm hR hK hRK z).2.trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hu z)) hAK)) 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h3
    linarith
  · have h3 := pow_le_pow_left₀ (norm_nonneg _) (norm_wirtingerBar_variation_le hκ hP hR hAK
      (h hP hm hR hK hRK) fun w hw =>
        (hu w).trans (mul_le_mul_of_nonneg_left (hSw hw) hB)) 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h3
    linarith

end SeibergWitten.PlaneVortex
