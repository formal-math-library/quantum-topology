/-
The residue theorem for a double pole in a parallelogram.
-/
import Canon.Lemmas.StatementNotions.HolomorphicBlocks.Rotation
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# A double pole in a parallelogram

For two complex numbers `p` and `r` with `Im (p r̄) > 0` and a corner `x` the parallelogram with the
sides `r` and `p` is run through along `r` first.

## Main results

* `HolomorphicBlocks.cellIntegral_div_sq`: if the origin lies in the parallelogram, on a diagonal,
  then the integral of `k(t) / t²` over the boundary is `2πi k'(0)`.
-/

noncomputable section

open Complex Filter MeasureTheory Set

open scoped ComplexConjugate Real Topology

namespace HolomorphicBlocks

/-- The integral over the boundary of the parallelogram with corner `x` and the sides `r` and `p`,
run through along `r` first. -/
def cellIntegral (p r x : ℂ) (f : ℂ → ℂ) : ℂ :=
  ((r * ∫ t in (0 : ℝ)..1, f (x + t * r)) - r * ∫ t in (0 : ℝ)..1, f (x + p + t * r)) +
    ((p * ∫ t in (0 : ℝ)..1, f (x + r + t * p)) - p * ∫ t in (0 : ℝ)..1, f (x + t * p))

/-- The open parallelogram of the points `σ p + τ r` with `|σ|, |τ| < 1`. -/
def openCell (p r : ℂ) : Set ℂ :=
  {z | |(z * conj r).im| < (p * conj r).im ∧ |(z * conj p).im| < (p * conj r).im}

variable {p r : ℂ}

/-- The coordinates in the basis `p`, `r`. -/
theorem im_mul_conj (σ τ : ℝ) :
    ((σ * p + τ * r) * conj r).im = σ * (p * conj r).im ∧
      ((σ * p + τ * r) * conj p).im = -τ * (p * conj r).im := by
  simp only [mul_im, add_im, add_re, mul_re, ofReal_re, ofReal_im, conj_re, conj_im]
  constructor <;> ring

/-- The open cell in coordinates. -/
theorem mem_openCell (h : 0 < (p * conj r).im) {σ τ : ℝ} (hσ : |σ| < 1) (hτ : |τ| < 1) :
    (σ * p + τ * r : ℂ) ∈ openCell p r := by
  obtain ⟨h1, h2⟩ := im_mul_conj (p := p) (r := r) σ τ
  refine ⟨?_, ?_⟩
  · rw [h1, abs_mul, abs_of_pos h]; exact mul_lt_of_lt_one_left h hσ
  · rw [h2, abs_mul, abs_of_pos h, abs_neg]; exact mul_lt_of_lt_one_left h hτ

theorem isOpen_openCell (p r : ℂ) : IsOpen (openCell p r) := by
  have h (w : ℂ) : IsOpen {z : ℂ | |(z * conj w).im| < (p * conj r).im} :=
    isOpen_lt (by fun_prop) continuous_const
  exact (h r).inter (h p)

theorem convex_openCell (p r : ℂ) : Convex ℝ (openCell p r) := by
  have h (w : ℂ) : Convex ℝ {z : ℂ | |(z * conj w).im| < (p * conj r).im} := by
    have : {z : ℂ | |(z * conj w).im| < (p * conj r).im} =
        (imLm.comp ((LinearMap.mulRight ℝ (conj w)) : ℂ →ₗ[ℝ] ℂ)) ⁻¹'
          Ioo (-(p * conj r).im) (p * conj r).im := by
      ext z
      simp only [mem_ofPred_eq, abs_lt, mem_preimage, mem_Ioo]
      rfl
    rw [this]
    exact (convex_Ioo _ _).linear_preimage _
  exact (h r).inter (h p)

section Sides

variable {β : ℝ}

/-- The four sides of the parallelogram with corner `-β (p + r)`. -/
theorem side_mem_openCell (h : 0 < (p * conj r).im) (h0 : 0 < β) (h1 : β < 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    -(β * (p + r)) + t * r ∈ openCell p r ∧ -(β * (p + r)) + p + t * r ∈ openCell p r ∧
      -(β * (p + r)) + r + t * p ∈ openCell p r ∧ -(β * (p + r)) + t * p ∈ openCell p r := by
  have e : |t - β| < 1 := by
    rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]
  have e1 : |-β| < 1 := by rw [abs_lt]; constructor <;> linarith
  have e2 : |1 - β| < 1 := by rw [abs_lt]; constructor <;> linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert mem_openCell h e1 e using 1; push_cast; ring
  · convert mem_openCell h e2 e using 1; push_cast; ring
  · convert mem_openCell h e e2 using 1; push_cast; ring
  · convert mem_openCell h e e1 using 1; push_cast; ring

/-- No side meets the origin. -/
theorem side_ne_zero (h : 0 < (p * conj r).im) (h0 : 0 < β) (h1 : β < 1) (t : ℝ) :
    -(β * (p + r)) + t * r ≠ 0 ∧ -(β * (p + r)) + p + t * r ≠ 0 ∧
      -(β * (p + r)) + r + t * p ≠ 0 ∧ -(β * (p + r)) + t * p ≠ 0 := by
  have key (σ τ : ℝ) (hne : σ ≠ 0 ∨ τ ≠ 0) : (σ * p + τ * r : ℂ) ≠ 0 := fun e => by
    obtain ⟨h1, h2⟩ := im_mul_conj (p := p) (r := r) σ τ
    rw [e, zero_mul, zero_im] at h1 h2
    rcases hne with hne | hne
    · exact hne ((mul_eq_zero.1 h1.symm).resolve_right h.ne')
    · exact hne (neg_eq_zero.1 ((mul_eq_zero.1 h2.symm).resolve_right h.ne'))
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert key (-β) (t - β) (Or.inl (by linarith)) using 1; push_cast; ring
  · convert key (1 - β) (t - β) (Or.inl (by linarith)) using 1; push_cast; ring
  · convert key (t - β) (1 - β) (Or.inr (by linarith)) using 1; push_cast; ring
  · convert key (t - β) (-β) (Or.inr (by linarith)) using 1; push_cast; ring

end Sides

/-- A function with a primitive has integral zero over the boundary. -/
theorem cellIntegral_eq_zero {f g : ℂ → ℂ} {S : Set ℂ} {x : ℂ} (hf : ContinuousOn f S)
    (hg : ∀ z ∈ S, HasDerivWithinAt g (f z) S z)
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, x + t * r ∈ S ∧ x + p + t * r ∈ S ∧ x + r + t * p ∈ S ∧
      x + t * p ∈ S) :
    cellIntegral p r x f = 0 := by
  rw [cellIntegral, integral_segment hf hg zero_le_one fun t ht => (hS t ht).1,
    integral_segment hf hg zero_le_one fun t ht => (hS t ht).2.1,
    integral_segment hf hg zero_le_one fun t ht => (hS t ht).2.2.1,
    integral_segment hf hg zero_le_one fun t ht => (hS t ht).2.2.2]
  simp only [ofReal_one, one_mul]
  rw [add_right_comm x r p]
  ring

/-- The integral of `1 / t` along a segment which is not on a line through the origin. -/
theorem integral_inv_segment {x v : ℂ} (h : (v / x).im ≠ 0) :
    (v * ∫ t in (0 : ℝ)..1, (x + t * v)⁻¹) = log (1 + v / x) := by
  have hx : x ≠ 0 := by rintro rfl; simp at h
  set S : Set ℂ := {z | z / x ∈ slitPlane}
  have hne : ∀ z ∈ S, z ≠ 0 := by
    rintro z hz rfl
    exact slitPlane_ne_zero (show (0 : ℂ) / x ∈ slitPlane from hz) (zero_div _)
  have hg : ∀ z ∈ S, HasDerivWithinAt (fun z => log (z / x)) z⁻¹ S z := fun z hz => by
    refine (((hasDerivAt_id z).div_const x).clog hz).hasDerivWithinAt.congr_deriv ?_
    have := hne z hz
    simp only [id]
    field_simp
  rw [integral_segment (f := fun z => z⁻¹) (continuousOn_id.inv₀ hne) hg zero_le_one
    fun t ht => ?_]
  · rw [div_self hx, log_one, sub_zero, ofReal_one, one_mul, add_div, div_self hx]
  · change (x + t * v) / x ∈ slitPlane
    rw [add_div, div_self hx, mul_div_assoc]
    rcases eq_or_ne t 0 with rfl | h0
    · simp
    · exact Or.inr (by simp [h0, h])

/-- The integral of `1 / t` over the boundary is `2πi`. -/
theorem cellIntegral_inv (h : 0 < (p * conj r).im) {β : ℝ} (h0 : 0 < β) (h1 : β < 1) :
    cellIntegral p r (-(β * (p + r))) (fun t => t⁻¹) = 2 * π * I := by
  set x : ℂ := -(β * (p + r)) with hx
  have hs := side_ne_zero h h0 h1
  simp only [← hx] at hs
  have n1 : x ≠ 0 := by simpa using (hs 0).1
  have n2 : x + p ≠ 0 := by simpa using (hs 0).2.1
  have n3 : x + r ≠ 0 := by simpa using (hs 0).2.2.1
  have n4 : x + p + r ≠ 0 := by simpa using (hs 1).2.1
  -- the sign of the angle under which a side is seen
  have him (v w : ℂ) : (v / w).im = (v * conj w).im / normSq w := by
    rw [div_eq_mul_inv, inv_def, ← mul_assoc, im_mul_ofReal, div_eq_mul_inv]
  have e1 : (r * conj x).im = β * (p * conj r).im := by
    simp only [hx, map_neg, map_mul, map_add, conj_ofReal, mul_im, neg_re, neg_im, mul_re, add_re,
      add_im, ofReal_re, ofReal_im, conj_re, conj_im]
    ring
  have e2 : (r * conj (x + p)).im = -((1 - β) * (p * conj r).im) := by
    simp only [hx, map_neg, map_mul, map_add, conj_ofReal, mul_im, neg_re, neg_im, mul_re, add_re,
      add_im, ofReal_re, ofReal_im, conj_re, conj_im]
    ring
  have e3 : (p * conj (x + r)).im = (1 - β) * (p * conj r).im := by
    simp only [hx, map_neg, map_mul, map_add, conj_ofReal, mul_im, neg_re, neg_im, mul_re, add_re,
      add_im, ofReal_re, ofReal_im, conj_re, conj_im]
    ring
  have e4 : (p * conj x).im = -(β * (p * conj r).im) := by
    simp only [hx, map_neg, map_mul, map_add, conj_ofReal, mul_im, neg_re, neg_im, mul_re, add_re,
      add_im, ofReal_re, ofReal_im, conj_re, conj_im]
    ring
  have p1 : 0 < (r / x).im := by
    rw [him, e1]; exact div_pos (mul_pos h0 h) (normSq_pos.2 n1)
  have p2 : (r / (x + p)).im < 0 := by
    rw [him, e2]
    exact div_neg_of_neg_of_pos (neg_lt_zero.2 (mul_pos (sub_pos.2 h1) h)) (normSq_pos.2 n2)
  have p3 : 0 < (p / (x + r)).im := by
    rw [him, e3]; exact div_pos (mul_pos (sub_pos.2 h1) h) (normSq_pos.2 n3)
  have p4 : (p / x).im < 0 := by
    rw [him, e4]
    exact div_neg_of_neg_of_pos (neg_lt_zero.2 (mul_pos h0 h)) (normSq_pos.2 n1)
  rw [cellIntegral, integral_inv_segment p1.ne', integral_inv_segment p2.ne,
    integral_inv_segment p3.ne', integral_inv_segment p4.ne]
  -- the four angles are between `0` and `π`, so their sum is a multiple of `2π` below `4π`
  have hpos {z : ℂ} (hz : 0 < z.im) : 0 < (log (1 + z)).im ∧ (log (1 + z)).im < π := by
    have hz' : 0 < (1 + z).im := by simpa using hz
    rw [log_im]
    exact ⟨(arg_nonneg_iff.2 hz'.le).lt_of_ne fun e => hz'.ne' (arg_eq_zero_iff.1 e.symm).2,
      arg_lt_pi_iff.2 (Or.inr hz'.ne')⟩
  have hneg {z : ℂ} (hz : z.im < 0) : -π < (log (1 + z)).im ∧ (log (1 + z)).im < 0 := by
    rw [log_im]
    exact ⟨neg_pi_lt_arg _, arg_neg_iff.2 (by simpa using hz)⟩
  have hexp {v w : ℂ} (hw : w ≠ 0) (hvw : w + v ≠ 0) : exp (log (1 + v / w)) = (w + v) / w := by
    rw [exp_log, add_div, div_self hw]
    rw [← div_self hw, ← add_div]
    exact div_ne_zero hvw hw
  set L := log (1 + r / x) - log (1 + r / (x + p)) + (log (1 + p / (x + r)) - log (1 + p / x))
    with hL
  have hL1 : exp L = 1 := by
    rw [hL, exp_add, exp_sub, exp_sub, hexp n1 n3, hexp n2 n4, hexp n3 (by rwa [add_right_comm]),
      hexp n1 n2]
    field_simp
    ring
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 hL1
  have hi : L.im = n * (2 * π) := by
    rw [hn]
    simp
  have hi' : 0 < L.im ∧ L.im < 4 * π := by
    rw [hL]
    simp only [add_im, sub_im]
    constructor <;> linarith [(hpos p1).1, (hpos p1).2, (hneg p2).1, (hneg p2).2, (hpos p3).1,
      (hpos p3).2, (hneg p4).1, (hneg p4).2]
  have hn1 : n = 1 := by
    have hp := Real.pi_pos
    rw [hi] at hi'
    have a1 : (0 : ℝ) < n := pos_of_mul_pos_left hi'.1 (by positivity)
    have a2 : (n : ℝ) < 2 := by nlinarith [hi'.2]
    have a1' : 0 < n := by exact_mod_cast a1
    have a2' : n < 2 := by exact_mod_cast a2
    omega
  rw [hn, hn1, Int.cast_one, one_mul]

/-- **The residue theorem for a double pole in a parallelogram.** -/
theorem cellIntegral_div_sq (h : 0 < (p * conj r).im) {β : ℝ} (h0 : 0 < β) (h1 : β < 1)
    {k : ℂ → ℂ} (hk : DifferentiableOn ℂ k (openCell p r)) :
    cellIntegral p r (-(β * (p + r))) (fun t => k t / t ^ 2) = 2 * π * I * deriv k 0 := by
  have hn : openCell p r ∈ 𝓝 (0 : ℂ) := (isOpen_openCell p r).mem_nhds (by simpa [openCell] using h)
  set k₁ := dslope k 0 with hk₁
  set k₂ := dslope k₁ 0 with hk₂
  have hd1 : DifferentiableOn ℂ k₁ (openCell p r) := (differentiableOn_dslope hn).2 hk
  have hd2 : DifferentiableOn ℂ k₂ (openCell p r) := (differentiableOn_dslope hn).2 hd1
  have hsplit : ∀ t : ℂ, t ≠ 0 → k t / t ^ 2 = k 0 * (t ^ 2)⁻¹ + deriv k 0 * t⁻¹ + k₂ t := by
    intro t ht
    have e1 := sub_smul_dslope k 0 t
    have e2 := sub_smul_dslope k₁ 0 t
    rw [sub_zero, smul_eq_mul, ← hk₁] at e1
    rw [sub_zero, smul_eq_mul, ← hk₂, hk₁, dslope_same, ← hk₁] at e2
    field_simp
    linear_combination -e1 - t * e2
  obtain ⟨g, hg⟩ := (convex_openCell p r).exists_forall_hasDerivWithinAt hd2
  have hs := side_ne_zero h h0 h1
  have hm := fun (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) => side_mem_openCell h h0 h1 ht
  have hz2 := cellIntegral_eq_zero hd2.continuousOn hg hm
  have hc0 : ContinuousOn (fun t : ℂ => (t ^ 2)⁻¹) {0}ᶜ :=
    ContinuousOn.inv₀ (by fun_prop) fun t ht => pow_ne_zero 2 ht
  have hc1 : ContinuousOn (fun t : ℂ => t⁻¹) {0}ᶜ := ContinuousOn.inv₀ (by fun_prop) fun t ht => ht
  have hz0 := cellIntegral_eq_zero (g := fun t => -t⁻¹) hc0
    (fun t ht => ((hasDerivAt_inv ht).fun_neg.congr_deriv (neg_neg _)).hasDerivWithinAt)
    fun t _ => hs t
  have hz1 := cellIntegral_inv h h0 h1
  -- the three parts are continuous on the sides
  have hi {x v : ℂ} {f : ℂ → ℂ} {S : Set ℂ} (hf : ContinuousOn f S)
      (hS : ∀ t ∈ Icc (0 : ℝ) 1, x + t * v ∈ S) :
      IntervalIntegrable (fun t : ℝ => f (x + t * v)) volume 0 1 :=
    (hf.comp (by fun_prop : Continuous fun t : ℝ => x + t * v).continuousOn
      hS).intervalIntegrable_of_Icc zero_le_one
  have key {x v : ℂ} (hne : ∀ t : ℝ, x + t * v ≠ 0)
      (hm : ∀ t ∈ Icc (0 : ℝ) 1, x + t * v ∈ openCell p r) :
      (∫ t in (0 : ℝ)..1, k (x + t * v) / (x + t * v) ^ 2) =
        k 0 * (∫ t in (0 : ℝ)..1, ((x + t * v) ^ 2)⁻¹) +
          deriv k 0 * (∫ t in (0 : ℝ)..1, (x + t * v)⁻¹) + ∫ t in (0 : ℝ)..1, k₂ (x + t * v) := by
    have i0 := hi hc0 fun t _ => hne t
    have i1 := hi hc1 fun t _ => hne t
    have i2 := hi hd2.continuousOn hm
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (i0.const_mul _) (i1.const_mul _),
      ← intervalIntegral.integral_add ((i0.const_mul _).add (i1.const_mul _)) i2]
    exact intervalIntegral.integral_congr fun t _ => hsplit _ (hne t)
  simp only [cellIntegral] at hz0 hz1 hz2 ⊢
  rw [key (fun t => (hs t).1) fun t ht => (hm t ht).1,
    key (fun t => (hs t).2.1) fun t ht => (hm t ht).2.1,
    key (fun t => (hs t).2.2.1) fun t ht => (hm t ht).2.2.1,
    key (fun t => (hs t).2.2.2) fun t ht => (hm t ht).2.2.2]
  linear_combination k 0 * hz0 + deriv k 0 * hz1 + hz2

end HolomorphicBlocks

end
