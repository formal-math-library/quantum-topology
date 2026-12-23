/-
Rotating a ray of integration, and integrals over the sides of a convex polygon.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Rotating a ray of integration

A holomorphic function on a convex set has a primitive there, so its integrals along segments are
differences of the values of the primitive.  If the function decays exponentially in a sector, its
integrals along the two sides of the sector agree.  An integral along a ray can be folded to one
over a unit interval.

## Main results

* `HolomorphicBlocks.integral_segment`: integrals along segments.
* `HolomorphicBlocks.integral_ray_eq`: integrals along the sides of a sector.
* `HolomorphicBlocks.integral_gaussian_ray`: the case of a half of the real line.
* `HolomorphicBlocks.integral_Ioi_eq_integral_tsum`: folding an integral along a ray.
-/

noncomputable section

open Complex Filter MeasureTheory Set

open scoped Real Topology

namespace HolomorphicBlocks

/-- Along a segment in a set on which `g` is a primitive of `f`, the integral of `f` is the
difference of the values of `g`. -/
theorem integral_segment {f g : ℂ → ℂ} {S : Set ℂ} (hf : ContinuousOn f S)
    (hg : ∀ z ∈ S, HasDerivWithinAt g (f z) S z) {x v : ℂ} {T : ℝ} (hT : 0 ≤ T)
    (hS : ∀ t ∈ Icc 0 T, x + t * v ∈ S) :
    v * ∫ t in (0 : ℝ)..T, f (x + t * v) = g (x + T * v) - g x := by
  have hγ : Continuous fun t : ℝ => x + t * v := by fun_prop
  have hc : ContinuousOn (fun t : ℝ => f (x + t * v)) (Icc 0 T) :=
    hf.comp hγ.continuousOn hS
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
    (f := fun t : ℝ => g (x + t * v)) (f' := fun t : ℝ => f (x + t * v) * v)
    (ContinuousOn.comp (fun z hz => (hg z hz).continuousWithinAt) hγ.continuousOn hS)
    (fun t ht => ?_) ((hc.mul continuousOn_const).intervalIntegrable_of_Icc hT)
  · rw [← intervalIntegral.integral_const_mul]
    simpa [mul_comm v] using h
  · have h1 : HasDerivWithinAt (fun t : ℝ => x + t * v) v (Icc 0 T) t := by
      simpa using ((ofRealCLM.hasDerivAt (x := t)).mul_const v).const_add x |>.hasDerivWithinAt
    have h2 := (hg _ (hS t (Ioo_subset_Icc_self ht))).scomp t h1 hS
    refine (h2.congr_deriv ?_).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    rw [smul_eq_mul, mul_comm]

/-- The closed sector with apex `x` spanned by `v` and `w`. -/
def sector (x v w : ℂ) : Set ℂ := {z | ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ z = x + α * v + β * w}

/-- A sector is convex. -/
theorem convex_sector (x v w : ℂ) : Convex ℝ (sector x v w) := by
  rintro _ ⟨α, β, hα, hβ, rfl⟩ _ ⟨α', β', hα', hβ', rfl⟩ s t hs ht hst
  refine ⟨s * α + t * α', s * β + t * β', by positivity, by positivity, ?_⟩
  have : (s : ℂ) + t = 1 := by exact_mod_cast hst
  simp only [real_smul]
  push_cast
  linear_combination x * this

/-- A function that is continuous on a ray and decays exponentially is integrable there. -/
theorem integrableOn_ray {f : ℂ → ℂ} {x v : ℂ} {C κ : ℝ} (hκ : 0 < κ)
    (hf : ContinuousOn (fun t : ℝ => f (x + t * v)) (Ici 0))
    (hle : ∀ t : ℝ, 0 ≤ t → ‖f (x + t * v)‖ ≤ C * Real.exp (-κ * t)) :
    IntegrableOn (fun t : ℝ => f (x + t * v)) (Ioi 0) := by
  refine ((exp_neg_integrableOn_Ioi 0 hκ).const_mul C).mono'
    ((hf.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact hle t (mem_Ioi.1 ht).le

/-- **Rotating a ray.**  The integrals of a holomorphic function along the two sides of a sector in
which it decays exponentially agree. -/
theorem integral_ray_eq {f : ℂ → ℂ} {x v w : ℂ} {C κ : ℝ} (hκ : 0 < κ)
    (hf : DifferentiableOn ℂ f (sector x v w))
    (hle : ∀ α β : ℝ, 0 ≤ α → 0 ≤ β →
      ‖f (x + α * v + β * w)‖ ≤ C * Real.exp (-κ * (α + β))) :
    v * ∫ t in Ioi (0 : ℝ), f (x + t * v) = w * ∫ t in Ioi (0 : ℝ), f (x + t * w) := by
  obtain ⟨g, hg⟩ := (convex_sector x v w).exists_forall_hasDerivWithinAt hf
  have hv : ∀ t : ℝ, 0 ≤ t → x + t * v ∈ sector x v w := fun t ht =>
    ⟨t, 0, ht, le_rfl, by simp⟩
  have hw : ∀ t : ℝ, 0 ≤ t → x + t * w ∈ sector x v w := fun t ht =>
    ⟨0, t, le_rfl, ht, by simp⟩
  have hlev : ∀ t : ℝ, 0 ≤ t → ‖f (x + t * v)‖ ≤ C * Real.exp (-κ * t) := fun t ht => by
    simpa using hle t 0 ht le_rfl
  have hlew : ∀ t : ℝ, 0 ≤ t → ‖f (x + t * w)‖ ≤ C * Real.exp (-κ * t) := fun t ht => by
    simpa using hle 0 t le_rfl ht
  have hcv : Continuous fun t : ℝ => x + t * v := by fun_prop
  have hcw : Continuous fun t : ℝ => x + t * w := by fun_prop
  have h1 := ((intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_ray hκ
    (hf.continuousOn.comp hcv.continuousOn fun t ht => hv t ht) hlev) tendsto_id).const_mul v)
  have h2 := ((intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_ray hκ
    (hf.continuousOn.comp hcw.continuousOn fun t ht => hw t ht) hlew) tendsto_id).const_mul w)
  refine sub_eq_zero.1 (tendsto_nhds_unique (h1.sub h2) ?_)
  have h3 : Tendsto (fun T : ℝ => C * Real.exp (-κ * T) * (T * ‖v - w‖)) atTop (𝓝 0) := by
    have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.const_mul_atTop hκ)
    have := this.const_mul (C * ‖v - w‖ / κ)
    rw [mul_zero] at this
    refine this.congr fun T => ?_
    simp only [Function.comp, id, pow_one, neg_mul]
    field_simp
  refine squeeze_zero_norm' ?_ h3
  filter_upwards [eventually_ge_atTop 0] with T hT
  simp only [id]
  rw [integral_segment hf.continuousOn hg hT fun t ht => hv t ht.1,
    integral_segment hf.continuousOn hg hT fun t ht => hw t ht.1, sub_sub_sub_cancel_right]
  -- on the segment between the two ends the function is small
  have hseg : ∀ z ∈ segment ℝ (x + T * w) (x + T * v), ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α + β = T ∧
      z = x + α * v + β * w := by
    rintro _ ⟨s, t, hs, ht, hst, rfl⟩
    refine ⟨t * T, s * T, by positivity, by positivity, by rw [← add_mul, add_comm t, hst, one_mul],
      ?_⟩
    have : (s : ℂ) + t = 1 := by exact_mod_cast hst
    simp only [real_smul]
    push_cast
    linear_combination x * this
  have hsub : segment ℝ (x + T * w) (x + T * v) ⊆ sector x v w := fun z hz => by
    obtain ⟨α, β, h0, h1, -, h2⟩ := hseg z hz
    exact ⟨α, β, h0, h1, h2⟩
  have h := (convex_segment (x + T * w) (x + T * v)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := C * Real.exp (-κ * T)) (fun z hz => (hg z (hsub hz)).mono hsub) (fun z hz => by
      obtain ⟨α, β, h0, h1, h2, rfl⟩ := hseg z hz
      simpa [h2] using hle α β h0 h1) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  refine h.trans_eq ?_
  rw [add_sub_add_left_eq_sub, ← mul_sub, norm_mul, norm_real, Real.norm_of_nonneg hT]

/-- Between the direction `σ = ±1` of the real line and a direction `w` above it in which
`exp (σπix²)` decays, `exp (σπix² + 2πvx)` decays exponentially if the apex is high enough. -/
theorem exists_norm_gaussian_le {σ : ℝ} (hσ : σ ^ 2 = 1) {x w v : ℂ} (hw : 0 < w.im)
    (hσw : 0 < σ * w.re) (hx : |v.re| < x.im) :
    ∃ C κ : ℝ, 0 < κ ∧ ∀ α β : ℝ, 0 ≤ α → 0 ≤ β →
      ‖exp (σ * π * I * (x + α * σ + β * w) ^ 2 + 2 * π * v * (x + α * σ + β * w))‖ ≤
        C * Real.exp (-κ * (α + β)) := by
  have hp := Real.pi_pos
  set A : ℝ := 2 * π * (x.im - |v.re|) with hA
  set B : ℝ := 2 * π * (σ * w.re * w.im) with hB
  set E : ℝ := 2 * π * (v.re * w.re - v.im * w.im - σ * (x.re * w.im + w.re * x.im)) with hE
  set E₀ : ℝ := 2 * π * (v.re * x.re - v.im * x.im - σ * (x.re * x.im)) with hE₀
  have hA0 : 0 < A := by have := sub_pos.2 hx; positivity
  have hB0 : 0 < B := by positivity
  refine ⟨Real.exp (E₀ + (E + min A 1) ^ 2 / (4 * B)), min A 1, lt_min hA0 one_pos,
    fun α β hα hβ => ?_⟩
  rw [norm_exp, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hre : (σ * π * I * (x + α * σ + β * w) ^ 2 + 2 * π * v * (x + α * σ + β * w)).re =
      E₀ + E * β - B * β ^ 2 - 2 * π * (x.im - σ * v.re) * α - 2 * π * (α * β * w.im) := by
    simp only [sq, add_re, mul_re, mul_im, add_im, ofReal_re, ofReal_im, I_re, I_im, re_ofNat,
      im_ofNat]
    rw [hE, hE₀, hB]
    linear_combination (-2 * π * α * (x.im + β * w.im)) * hσ
  have h1 : σ * v.re ≤ |v.re| := by
    rcases mul_self_eq_one_iff.1 (sq σ ▸ hσ) with rfl | rfl
    · rw [one_mul]; exact le_abs_self _
    · rw [neg_one_mul]; exact neg_le_abs _
  have h2 : E * β - B * β ^ 2 + min A 1 * β ≤ (E + min A 1) ^ 2 / (4 * B) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (E + min A 1 - 2 * B * β)]
  have h3 : min A 1 * α ≤ 2 * π * (x.im - σ * v.re) * α :=
    mul_le_mul_of_nonneg_right ((min_le_left _ _).trans
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))) hα
  have h4 : 0 ≤ 2 * π * (α * β * w.im) := by positivity
  rw [hre]
  linarith

/-- **Rotating a half of the real line** to a direction in which a Gaussian function decays. -/
theorem integral_gaussian_ray {σ : ℝ} (hσ : σ ^ 2 = 1) {x w v : ℂ} (hw : 0 < w.im)
    (hσw : 0 < σ * w.re) (hx : |v.re| < x.im) {g : ℂ → ℂ} {M : ℝ}
    (hg : DifferentiableOn ℂ g (sector x σ w)) (hM : ∀ z ∈ sector x σ w, ‖g z‖ ≤ M) :
    let f := fun z => g z * exp (σ * π * I * z ^ 2 + 2 * π * v * z)
    (σ * ∫ t in Ioi (0 : ℝ), f (x + t * σ) = w * ∫ t in Ioi (0 : ℝ), f (x + t * w)) ∧
      IntegrableOn (fun t : ℝ => f (x + t * σ)) (Ioi 0) ∧
        IntegrableOn (fun t : ℝ => f (x + t * w)) (Ioi 0) := by
  intro f
  obtain ⟨C, κ, hκ, hle⟩ := exists_norm_gaussian_le hσ hw hσw hx
  have hf : DifferentiableOn ℂ f (sector x σ w) := hg.mul (by fun_prop)
  have hb (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
      ‖f (x + α * σ + β * w)‖ ≤ M * C * Real.exp (-κ * (α + β)) := by
    have h := hM _ ⟨α, β, hα, hβ, rfl⟩
    rw [norm_mul, mul_assoc M]
    exact mul_le_mul h (hle α β hα hβ) (norm_nonneg _) ((norm_nonneg _).trans h)
  have hc (z : ℂ) : Continuous fun t : ℝ => x + t * z := by fun_prop
  refine ⟨integral_ray_eq hκ hf hb, integrableOn_ray hκ (C := M * C) (hf.continuousOn.comp
    (hc σ).continuousOn fun t ht => ⟨t, 0, ht, le_rfl, by simp⟩) fun t ht => ?_,
    integrableOn_ray hκ (C := M * C) (hf.continuousOn.comp (hc w).continuousOn
      fun t ht => ⟨0, t, le_rfl, ht, by simp⟩) fun t ht => ?_⟩
  · simpa using hb t 0 ht le_rfl
  · simpa using hb 0 t le_rfl ht

/-- The integral over a half-line is the sum of the integrals over its unit intervals. -/
theorem hasSum_integral_Ioi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (hf : IntegrableOn f (Ioi 0)) :
    HasSum (fun n : ℕ => ∫ t in Ioc (0 : ℝ) 1, f (t + n)) (∫ t in Ioi 0, f t) := by
  have hU : ⋃ n : ℕ, Ioc (n : ℝ) (n + 1) = Ioi 0 := by
    ext x
    simp only [mem_iUnion, mem_Ioc, mem_Ioi]
    refine ⟨fun ⟨n, h, _⟩ => n.cast_nonneg.trans_lt h, fun h => ⟨⌈x⌉₊ - 1, ?_, ?_⟩⟩
    · rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 h).ne'), Nat.cast_one]
      linarith [Nat.ceil_lt_add_one h.le]
    · rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 h).ne'), Nat.cast_one,
        sub_add_cancel]
      exact Nat.le_ceil x
  have h := hasSum_integral_iUnion (μ := volume) (fun n : ℕ => measurableSet_Ioc)
    (fun m n hmn => ?_) (hU ▸ hf)
  · rw [hU] at h
    refine h.congr_fun fun n => ?_
    have e := intervalIntegral.integral_comp_add_right (a := 0) (b := 1) f (n : ℝ)
    rw [zero_add, add_comm 1 (n : ℝ)] at e
    rwa [intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le (by linarith)] at e
  · have := pairwise_disjoint_Ioc_intCast ℝ (i := m) (j := n) (by exact_mod_cast hmn)
    simpa [Function.onFun] using this

/-- **Unfolding** an integral over a half-line. -/
theorem integral_Ioi_eq_integral_tsum {f : ℝ → ℂ} (hf : IntegrableOn f (Ioi 0)) :
    ∫ t in Ioi 0, f t = ∫ t in (0 : ℝ)..1, ∑' n : ℕ, f (t + n) := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_tsum_of_summable_integral_norm,
    (hasSum_integral_Ioi hf).tsum_eq]
  · intro n
    have h : IntervalIntegrable f volume (0 + n) (1 + n) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).2
        (hf.mono_set fun t ht => lt_of_le_of_lt (by positivity) ht.1)
    have h' := h.comp_add_right (n : ℝ)
    simp only [add_sub_cancel_right] at h'
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 h'
  · exact (hasSum_integral_Ioi hf.norm).summable

end HolomorphicBlocks

end
