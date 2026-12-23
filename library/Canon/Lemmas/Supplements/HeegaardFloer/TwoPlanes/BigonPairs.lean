/-
The pairs of functions of the disc that solve a sheared Cauchy-Riemann equation between real axes
and punctured circles.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Model.Bigon
import Canon.Lemmas.HeegaardFloer.BigonUnique
import Canon.Lemmas.Supplements.HeegaardFloer.LiftedArc
import Mathlib.Algebra.Polynomial.Div

/-!
# Pairs of functions for a sheared Cauchy-Riemann equation

Let `b` be the bigon between the real axis and the unit circle and `q` a real polynomial.  Two
functions `u`, `v` of the closed unit disc, real on the right arc and of modulus one on the left
one, solve the sheared equation when `u` and `v + q(b) ū` are holomorphic.  With `u` from `-1` to
`1` and `v` from `1` to `-1` the solutions correspond to the roots `r` of `q - 1` between `-1` and
`1`: the function `u` is `(b - r) / (1 - r b)`, and `u v = q(b) (1 - |u|²) - 1`.

## Main results

* `Supplements.BigonPairs.exists_eq_first_second`: every solution comes from a root.
-/

noncomputable section

open Metric Set Complex HeegaardFloer HeegaardFloer.ModelDisk Polynomial
open scoped Real Topology ComplexConjugate

namespace Supplements.BigonPairs

/-- The polynomial `q` at the bigon. -/
def coefficient (q : ℝ[X]) (z : ℂ) : ℂ := aeval (bigonMap z) q

/-- The translate of the bigon that vanishes where the bigon has the value `r`. -/
def first (r : ℝ) (z : ℂ) : ℂ := (bigonMap z - r) / (1 - r * bigonMap z)

/-- The second function of the pair for a root `r` of `q - 1`. -/
def second (q : ℝ[X]) (r : ℝ) (z : ℂ) : ℂ :=
  aeval (bigonMap z) ((q - 1) /ₘ (X - C r)) * (1 - r * bigonMap z) -
    coefficient q z * conj (first r z)

variable {q : ℝ[X]} {r : ℝ}

theorem norm_bigonMap_le {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖bigonMap z‖ ≤ 1 :=
  (FloerAnalysis.Orientation.bigonMap_mem_upperHalfDisc hz).1

theorem one_sub_mul_ne_zero (hr : |r| < 1) {w : ℂ} (hw : ‖w‖ ≤ 1) : 1 - r * w ≠ 0 := fun h => by
  have h1 : ‖(r : ℂ) * w‖ < 1 := by
    rw [norm_mul, norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg r) hw).trans_lt hr
  rw [← sub_eq_zero.1 h, norm_one] at h1
  exact lt_irrefl _ h1

theorem continuousOn_coefficient : ContinuousOn (coefficient q) (closedBall 0 1) :=
  (Polynomial.continuous_aeval q).comp_continuousOn continuousOn_bigonMap

theorem differentiableOn_coefficient : DifferentiableOn ℂ (coefficient q) (ball 0 1) := by
  unfold coefficient
  exact (Polynomial.differentiable_aeval q).comp_differentiableOn differentiableOn_bigonMap

theorem continuousOn_first (hr : |r| < 1) : ContinuousOn (first r) (closedBall 0 1) :=
  (continuousOn_bigonMap.sub continuousOn_const).div
    (continuousOn_const.sub (continuousOn_const.mul continuousOn_bigonMap))
    fun _ hz => one_sub_mul_ne_zero hr (norm_bigonMap_le (mem_closedBall_zero_iff.1 hz))

theorem differentiableOn_first (hr : |r| < 1) : DifferentiableOn ℂ (first r) (ball 0 1) :=
  (differentiableOn_bigonMap.sub (differentiableOn_const _)).div
    ((differentiableOn_const _).sub ((differentiableOn_const _).mul differentiableOn_bigonMap))
    fun _ hz => one_sub_mul_ne_zero hr (norm_bigonMap_le (mem_ball_zero_iff.1 hz).le)

theorem continuousOn_second (hr : |r| < 1) : ContinuousOn (second q r) (closedBall 0 1) :=
  (((Polynomial.continuous_aeval _).comp_continuousOn continuousOn_bigonMap).mul
    (continuousOn_const.sub (continuousOn_const.mul continuousOn_bigonMap))).sub
      (continuousOn_coefficient.mul (continuous_conj.comp_continuousOn (continuousOn_first hr)))

/-- The second function solves the sheared Cauchy-Riemann equation. -/
theorem differentiableOn_second :
    DifferentiableOn ℂ (fun z => second q r z + coefficient q z * conj (first r z)) (ball 0 1) := by
  refine (((Polynomial.differentiable_aeval ((q - 1) /ₘ (X - C r))).comp_differentiableOn
    differentiableOn_bigonMap).mul ((differentiableOn_const 1).sub
      ((differentiableOn_const (r : ℂ)).mul differentiableOn_bigonMap))).congr fun z _ => ?_
  simp [second]

/-- The product of the two functions. -/
theorem first_mul_second (hr : |r| < 1) (hq : q.eval r = 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    first r z * second q r z = coefficient q z * (1 - first r z * conj (first r z)) - 1 := by
  have h : (X - C r) * ((q - 1) /ₘ (X - C r)) = q - 1 :=
    mul_divByMonic_eq_iff_isRoot.2 (by simp [hq])
  have h1 := congrArg (aeval (bigonMap z)) h
  simp only [map_mul, map_sub, aeval_X, aeval_C, map_one, coe_algebraMap] at h1
  have h2 := one_sub_mul_ne_zero hr (norm_bigonMap_le hz)
  have h3 : first r z * (1 - r * bigonMap z) = bigonMap z - r := div_mul_cancel₀ _ h2
  rw [second]
  simp only [coefficient]
  linear_combination aeval (bigonMap z) ((q - 1) /ₘ (X - C r)) * h3 + h1

theorem first_I (hr : |r| < 1) : first r I = 1 := by
  have h := one_sub_mul_ne_zero hr (w := 1) (by simp)
  rw [mul_one] at h
  rw [first, bigonMap_I, mul_one, div_self h]

theorem first_neg_I (hr : |r| < 1) : first r (-I) = -1 := by
  have h := one_sub_mul_ne_zero hr (w := -1) (by simp)
  rw [first, bigonMap_neg_I, div_eq_iff h]
  ring

theorem second_I (hr : |r| < 1) (hq : q.eval r = 1) : second q r I = -1 := by
  have h := first_mul_second hr hq (z := I) (by simp)
  rw [first_I hr] at h
  simpa using h

theorem second_neg_I (hr : |r| < 1) (hq : q.eval r = 1) : second q r (-I) = 1 := by
  have h := first_mul_second hr hq (z := -I) (by simp)
  rw [first_neg_I hr] at h
  simpa using h

theorem im_aeval_ofReal (p : ℝ[X]) (w : ℂ) (hw : w.im = 0) : (aeval w p).im = 0 := by
  rw [show w = (w.re : ℂ) from Complex.ext rfl (by simp [hw])]
  have := Polynomial.aeval_algebraMap_apply ℂ w.re p
  rw [coe_algebraMap] at this
  rw [this]
  simp

theorem im_first {z : ℂ} (hz : ‖z‖ = 1) (hre : 0 ≤ z.re) : (first r z).im = 0 := by
  have h : bigonMap z = ((bigonMap z).re : ℂ) :=
    Complex.ext rfl (by simp [im_bigonMap_of_re_nonneg hz hre])
  rw [first, h]
  norm_cast

theorem im_second {z : ℂ} (hz : ‖z‖ = 1) (hre : 0 ≤ z.re) : (second q r z).im = 0 := by
  have h := im_bigonMap_of_re_nonneg hz hre
  simp [second, coefficient, Complex.mul_im, im_aeval_ofReal _ _ h, im_first hz hre, h]

/-- On the left arc the first function runs through the upper half of the circle. -/
theorem norm_first (hr : |r| < 1) {z : ℂ} (hz : ‖z‖ = 1) (hre : z.re ≤ 0) :
    ‖first r z‖ = 1 ∧ 0 ≤ (first r z).im := by
  have h1 := norm_bigonMap_of_re_nonpos hz hre
  have h2 := im_bigonMap_nonneg_of_re_nonpos hz hre
  have h3 := one_sub_mul_ne_zero hr h1.le
  have h4 : normSq (bigonMap z) = 1 := by rw [normSq_eq_norm_sq, h1, one_pow]
  have h5 : bigonMap z * conj (bigonMap z) = 1 := by rw [mul_conj, h4, ofReal_one]
  have h6 : (bigonMap z - r) * conj (1 - r * bigonMap z) =
      bigonMap z - 2 * r + r ^ 2 * conj (bigonMap z) := by
    simp only [map_sub, map_one, map_mul, conj_ofReal]
    linear_combination -(r : ℂ) * h5
  constructor
  · rw [first, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 h3),
      ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
    have h7 : (normSq (bigonMap z - r) : ℂ) = normSq (1 - r * bigonMap z) := by
      rw [← mul_conj, ← mul_conj]
      simp only [map_sub, map_one, map_mul, conj_ofReal]
      linear_combination (1 - (r : ℂ) ^ 2) * h5
    exact_mod_cast h7
  · rw [first, div_eq_mul_inv, inv_def, ← mul_assoc, h6, im_mul_ofReal]
    have h8 : (bigonMap z - 2 * r + r ^ 2 * conj (bigonMap z)).im =
        (1 - r ^ 2) * (bigonMap z).im := by
      rw [← ofReal_pow]
      simp [Complex.add_im, Complex.mul_im, -ofReal_pow]
      ring
    rw [h8]
    exact mul_nonneg (mul_nonneg (by nlinarith [abs_nonneg r, sq_abs r]) h2)
      (inv_nonneg.2 (normSq_nonneg _))

theorem norm_second (hr : |r| < 1) (hq : q.eval r = 1) {z : ℂ} (hz : ‖z‖ = 1) (hre : z.re ≤ 0) :
    ‖second q r z‖ = 1 ∧ 0 ≤ (second q r z).im := by
  have h := first_mul_second hr hq hz.le
  obtain ⟨h1, h2⟩ := norm_first hr hz hre
  rw [mul_conj, normSq_eq_norm_sq, h1] at h
  have h3 : second q r z = -conj (first r z) := by
    have h4 : first r z * conj (first r z) = 1 := by
      rw [mul_conj, normSq_eq_norm_sq, h1]; simp
    have h5 : first r z * second q r z = -1 := by rw [h]; simp
    linear_combination conj (first r z) * h5 - second q r z * h4
  rw [h3, norm_neg, RCLike.norm_conj, neg_im, conj_im, neg_neg]
  exact ⟨h1, h2⟩

/-- A bigon composed with a translation of the disc is one of the functions `first r`, and `r` is
the value of the bigon where this one vanishes. -/
theorem exists_eq_first {u : ℂ → ℂ} (hu : ContinuousOn u (closedBall 0 1))
    (hdu : DifferentiableOn ℂ u (ball 0 1)) (hα : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → (u z).im = 0)
    (hβ : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → ‖u z‖ = 1 ∧ u z ≠ -I) (hm : u (-I) = -1) (hp : u I = 1) :
    ∃ (r : ℝ) (z₁ : ℂ), |r| < 1 ∧ ‖z₁‖ = 1 ∧ 0 ≤ z₁.re ∧ bigonMap z₁ = r ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, u z = first r z := by
  obtain ⟨c, hc, huc⟩ := exists_eq_bigonMap_comp_diskTranslationFun hu hdu hα hβ hm hp
  have hc' : |-c| < 1 := by rwa [abs_neg]
  set z₁ := diskTranslationFun (-c) 1 with hz₁
  have hn : ‖z₁‖ = 1 := norm_diskTranslationFun_eq hc' norm_one
  have hre : 0 < z₁.re := by
    rw [hz₁, re_diskTranslationFun, one_re, mul_one]
    exact div_pos (by nlinarith [abs_lt.1 hc']) (normSq_pos.2 (one_add_I_mul_ne_zero hc' (by simp)))
  have hr : bigonMap z₁ = ((bigonMap z₁).re : ℂ) :=
    Complex.ext rfl (by simp [im_bigonMap_of_re_nonneg hn hre.le])
  set r := (bigonMap z₁).re
  have hr1 : |r| < 1 := by
    refine lt_of_le_of_ne ?_ fun h => ?_
    · have := norm_bigonMap_le hn.le
      rwa [hr, norm_real, Real.norm_eq_abs] at this
    · rcases (abs_eq zero_le_one).1 h with h | h <;> rw [h] at hr
      · have := injective_bigonMap (a₁ := z₁) (a₂ := I) (by rw [hr, bigonMap_I, ofReal_one])
        simp [this] at hre
      · have := injective_bigonMap (a₁ := z₁) (a₂ := -I) (by
          rw [hr, bigonMap_neg_I, ofReal_neg, ofReal_one])
        simp [this] at hre
  refine ⟨r, z₁, hr1, hn, hre.le, hr, fun z hz => ?_⟩
  obtain ⟨d, hd, hfd⟩ := exists_eq_bigonMap_comp_diskTranslationFun (continuousOn_first hr1)
    (differentiableOn_first hr1) (fun z hz hre => im_first hz hre)
    (fun z hz hre => ⟨(norm_first hr1 hz hre).1, fun h => by
      have := (norm_first hr1 hz hre).2
      rw [h] at this
      norm_num at this⟩) (first_neg_I hr1) (first_I hr1)
  have h1 : diskTranslationFun d z₁ = 1 := injective_bigonMap (by
    rw [← hfd z₁ (mem_closedBall_zero_iff.2 hn.le), first, hr, sub_self, zero_div,
      ModelDisk.bigonMap_one])
  have h2 : diskTranslationFun c z₁ = 1 := by
    rw [hz₁, diskTranslationFun_comp hc hc' (by simp)]
    simp [diskTranslationFun_zero]
  have h3 : d = c := by
    rw [diskTranslationFun, div_eq_one_iff_eq (one_add_I_mul_ne_zero hd hn.le)] at h1
    rw [diskTranslationFun, div_eq_one_iff_eq (one_add_I_mul_ne_zero hc hn.le)] at h2
    have h4 : I * (1 + z₁) * ((d : ℂ) - c) = 0 := by linear_combination h2 - h1
    rcases mul_eq_zero.1 h4 with h5 | h5
    · rcases mul_eq_zero.1 h5 with h6 | h6
      · exact absurd h6 I_ne_zero
      · have := congrArg Complex.re h6
        simp only [add_re, one_re, zero_re] at this
        linarith
    · exact_mod_cast sub_eq_zero.1 h5
  rw [huc z hz, hfd z hz, h3]

/-- **The solutions.**  Every pair of functions of the disc that solves the sheared equation with
real values on the right arc, values in the circle without `-i` on the left arc and the given ends
comes from a root of `q - 1` between `-1` and `1`. -/
theorem exists_eq_first_second {u v : ℂ → ℂ} (hu : ContinuousOn u (closedBall 0 1))
    (hv : ContinuousOn v (closedBall 0 1)) (hdu : DifferentiableOn ℂ u (ball 0 1))
    (hdv : DifferentiableOn ℂ (fun z => v z + coefficient q z * conj (u z)) (ball 0 1))
    (hα : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → (u z).im = 0 ∧ (v z).im = 0)
    (hβ : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → (‖u z‖ = 1 ∧ u z ≠ -I) ∧ ‖v z‖ = 1 ∧ v z ≠ -I)
    (hum : u (-I) = -1) (hup : u I = 1) (hvm : v (-I) = 1) (hvp : v I = -1) :
    ∃ r : ℝ, |r| < 1 ∧ q.eval r = 1 ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, u z = first r z ∧ v z = second q r z := by
  obtain ⟨r, z₁, hr, hz₁, hre, hb, hur⟩ := exists_eq_first hu hdu (fun z hz h => (hα z hz h).1)
    (fun z hz h => (hβ z hz h).1) hum hup
  set G : ℂ → ℂ := fun z => coefficient q z - u z * (v z + coefficient q z * conj (u z)) with hG
  have hGc : ContinuousOn G (closedBall 0 1) := continuousOn_coefficient.sub
    (hu.mul (hv.add (continuousOn_coefficient.mul (continuous_conj.comp_continuousOn hu))))
  have hGd : DifferentiableOn ℂ G (ball 0 1) := differentiableOn_coefficient.sub (hdu.mul hdv)
  have hGα : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → (G z).im = 0 := fun z hz h => by
    have h1 := im_aeval_ofReal q _ (im_bigonMap_of_re_nonneg hz h)
    simp [hG, coefficient, Complex.mul_im, h1, (hα z hz h).1, (hα z hz h).2]
  have hmem : ∀ t : ℝ, exp (t * I) ∈ closedBall (0 : ℂ) 1 := fun t => by
    simp [norm_exp_ofReal_mul_I]
  have hβt : ∀ t ∈ Icc (π / 2) (3 * π / 2), (‖u (exp (t * I))‖ = 1 ∧ u (exp (t * I)) ≠ -I) ∧
      ‖v (exp (t * I))‖ = 1 ∧ v (exp (t * I)) ≠ -I := fun t ht =>
    hβ _ (norm_exp_ofReal_mul_I t) (by
      rw [exp_ofReal_mul_I_re]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2]))
  have hslit : ∀ w : ℂ, ‖w‖ = 1 → w ≠ -I → -I * w ∈ slitPlane := fun w hw h => by
    rw [mem_slitPlane_iff]
    by_contra! h1
    have h2 : w.re = 0 := by simpa using h1.2
    have h3 : w.im ≤ 0 := by simpa using h1.1
    have h4 : w.im ^ 2 = 1 := by
      have := normSq_eq_norm_sq w
      rw [hw, normSq_apply, h2] at this
      linarith
    exact h (Complex.ext (by simp [h2]) (by
      rcases sq_eq_one_iff.1 h4 with h5 | h5
      · linarith
      · simp [h5]))
  have hconst := StripCount.eq_of_lift hGc hGd (fun z hz h => Or.inl (hGα z hz h))
    (a := fun t => arg (-I * u (exp (t * I))) + arg (-I * v (exp (t * I)))) ?_ ?_ ?_
  · have hG1 : ∀ z ∈ closedBall (0 : ℂ) 1, G z = 1 := fun z hz => by
      rw [hconst z hz]
      simp [hG, hum, hvm]
    have hqr : q.eval r = 1 := by
      have h1 := hG1 z₁ (mem_closedBall_zero_iff.2 hz₁.le)
      have h2 : u z₁ = 0 := by
        rw [hur z₁ (mem_closedBall_zero_iff.2 hz₁.le), first, hb, sub_self, zero_div]
      have h3 := aeval_algebraMap_apply ℂ r q
      rw [coe_algebraMap] at h3
      simp only [hG, h2, zero_mul, sub_zero, coefficient, hb, h3] at h1
      exact_mod_cast h1
    have hv' : EqOn v (second q r) (closedBall 0 1) := by
      refine Set.EqOn.of_subset_closure (s := ball 0 1) (fun z hz => ?_) hv
        (continuousOn_second hr) ball_subset_closedBall (closure_ball (0 : ℂ) one_ne_zero).ge
      have hz' := ball_subset_closedBall hz
      have h1 := first_mul_second hr hqr (mem_closedBall_zero_iff.1 hz')
      have h2 := hG1 z hz'
      simp only [hG, hur z hz'] at h2
      have h3 : first r z ≠ 0 := fun h => by
        rw [first, div_eq_zero_iff, or_iff_left (one_sub_mul_ne_zero hr (norm_bigonMap_le
          (mem_closedBall_zero_iff.1 hz'))), sub_eq_zero, ← hb] at h
        have := mem_ball_zero_iff.1 hz
        rw [injective_bigonMap h, hz₁] at this
        exact lt_irrefl _ this
      refine mul_left_cancel₀ h3 ?_
      linear_combination -h2 - h1
    exact ⟨r, hr, hqr, fun z hz => ⟨hur z hz, hv' hz⟩⟩
  · have hc : Continuous fun t : ℝ => exp (t * I) := by fun_prop
    have hcont : ∀ w : ℂ → ℂ, ContinuousOn w (closedBall 0 1) →
        (∀ t ∈ Icc (π / 2) (3 * π / 2), ‖w (exp (t * I))‖ = 1 ∧ w (exp (t * I)) ≠ -I) →
        ContinuousOn (fun t : ℝ => arg (-I * w (exp (t * I)))) (Icc (π / 2) (3 * π / 2)) :=
      fun w hw h => ContinuousOn.comp (t := slitPlane)
        (fun z hz => (continuousAt_arg hz).continuousWithinAt)
        (continuous_const.mul (hw.comp_continuous hc hmem)).continuousOn
        fun t ht => hslit _ (h t ht).1 (h t ht).2
    exact (hcont u hu fun t ht => (hβt t ht).1).add (hcont v hv fun t ht => (hβt t ht).2)
  · intro t ht
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hβt t ht
    have h5 : u (exp (t * I)) * conj (u (exp (t * I))) = 1 := by
      rw [mul_conj, normSq_eq_norm_sq, h1]; simp
    push_cast
    rw [add_mul, Complex.exp_add, exp_arg_mul_I (slitPlane_ne_zero (hslit _ h1 h2)),
      exp_arg_mul_I (slitPlane_ne_zero (hslit _ h3 h4))]
    simp only [hG, norm_mul, norm_neg, norm_I, h1, h3, mul_one, ofReal_one, div_one]
    linear_combination -coefficient q (exp (t * I)) * h5 -
      u (exp (t * I)) * v (exp (t * I)) * I_mul_I
  · simp only [exp_pi_div_two_mul_I', exp_three_pi_div_two_mul_I, hum, hup, hvm, hvp]
    simp [add_comm]

end Supplements.BigonPairs
