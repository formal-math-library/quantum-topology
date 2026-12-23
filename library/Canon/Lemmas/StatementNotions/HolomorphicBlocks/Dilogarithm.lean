/-
The quantum dilogarithm as a quotient of two entire functions.
-/
import Canon.Lemmas.Checks.StateIntegral.FaddeevProduct
import Canon.Lemmas.StatementNotions.HolomorphicBlocks.InfiniteProduct

/-!
# The quantum dilogarithm as a quotient of entire functions

For a parameter `a` in the open first quadrant the quantum dilogarithm is a quotient of two infinite
products.  Both are entire, so the inversion relation of the quantum dilogarithm becomes one between
entire functions and holds on the whole plane.

## Main results

* `HolomorphicBlocks.numer_mul_numer_neg`: the inversion relation of the products.
* `HolomorphicBlocks.faddeevPhiC_mul_numer_neg`: a second formula for the quantum dilogarithm, for
  points at which both products may vanish.
* `HolomorphicBlocks.exists_norm_div_le`: the quotients are bounded on the left.
-/

noncomputable section

open Complex Filter Set

open scoped Real Topology

namespace HolomorphicBlocks

/-- The product in the numerator of the quantum dilogarithm. -/
def numer (a x : ℂ) : ℂ :=
  qProd (exp (2 * π * I * a ^ 2)) (exp (2 * π * a * (x + I / 2 * (a + a⁻¹))))

/-- The product in the denominator of the quantum dilogarithm. -/
def denom (a x : ℂ) : ℂ :=
  qProd (exp (-2 * π * I * a⁻¹ ^ 2)) (exp (2 * π * a⁻¹ * (x - I / 2 * (a + a⁻¹))))

variable {a : ℂ}

/-- The inverse of a point of the first quadrant is in the fourth. -/
theorem inv_quadrant (ha : 0 < a.re) (him : 0 < a.im) : 0 < a⁻¹.re ∧ a⁻¹.im < 0 := by
  have h : 0 < normSq a := normSq_pos.2 fun h => by simp [h] at ha
  rw [inv_re, inv_im]
  exact ⟨div_pos ha h, div_neg_of_neg_of_pos (neg_lt_zero.2 him) h⟩

/-- Both nomes are in the unit disc. -/
theorem norm_nome_lt (ha : 0 < a.re) (him : 0 < a.im) :
    ‖exp (2 * π * I * a ^ 2)‖ < 1 ∧ ‖exp (-2 * π * I * a⁻¹ ^ 2)‖ < 1 := by
  obtain ⟨h1, h2⟩ := inv_quadrant ha him
  have e (s : ℝ) (z : ℂ) : (s * π * I * z ^ 2).re = -(s * π * (2 * z.re * z.im)) := by
    rw [sq]
    simp only [mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    ring
  rw [norm_exp, norm_exp, Real.exp_lt_one_iff, Real.exp_lt_one_iff]
  have e1 := e 2 a
  have e2 := e (-2) a⁻¹
  push_cast at e1 e2
  rw [e1, e2]
  constructor
  · have := mul_pos ha him
    have := mul_pos Real.pi_pos this
    linarith
  · have := mul_neg_of_pos_of_neg h1 h2
    have := mul_neg_of_pos_of_neg Real.pi_pos this
    linarith

theorem differentiable_numer (ha : 0 < a.re) (him : 0 < a.im) : Differentiable ℂ (numer a) :=
  (differentiable_qProd (norm_nome_lt ha him).1).comp (by fun_prop)

theorem differentiable_denom (ha : 0 < a.re) (him : 0 < a.im) : Differentiable ℂ (denom a) :=
  (differentiable_qProd (norm_nome_lt ha him).2).comp (by fun_prop)

/-- The quantum dilogarithm is the quotient of the products. -/
theorem faddeevPhiC_mul_denom (ha : 0 < a.re) (him : 0 < a.im) {x : ℂ}
    (hx : |x.im| < (a + a⁻¹).re / 2) : faddeevPhiC a x * denom a x = numer a x :=
  Checks.FaddeevProduct.faddeevPhiC_mul_tprod ha him hx

/-- Holomorphic functions on a convex open neighbourhood of the origin which agree on the real line
are equal. -/
theorem eqOn_of_real {U : Set ℂ} (hU : IsOpen U) (hc : Convex ℝ U) (h0 : (0 : ℂ) ∈ U) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U) (h : ∀ x : ℝ, f x = g x) :
    EqOn f g U := by
  refine (hf.analyticOnNhd hU).eqOn_of_preconnected_of_frequently_eq (hg.analyticOnNhd hU)
    hc.isPreconnected h0 ?_
  refine (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩ : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[>] 0)
    (𝓝[≠] (0 : ℂ))).frequently (Eventually.of_forall h).frequently
  · exact (continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with r hr
    simpa using (mem_Ioi.1 hr).ne'

/-- **The second formula for the quantum dilogarithm**, from its inversion relation. -/
theorem faddeevPhiC_mul_numer_neg (ha : 0 < a.re) (him : 0 < a.im) {x : ℂ}
    (hx : |x.im| < (a + a⁻¹).re / 2) :
    faddeevPhiC a x * numer a (-x) =
      exp (π * I * (a ^ 2 + (a ^ 2)⁻¹) / 12) * exp (π * I * x ^ 2) * denom a (-x) := by
  have hpos : 0 < (a + a⁻¹).re / 2 := by
    rw [add_re]; linarith [(inv_quadrant ha him).1]
  have hn := differentiable_numer ha him
  have hd := differentiable_denom ha him
  refine eqOn_of_real (U := {x : ℂ | |x.im| < (a + a⁻¹).re / 2})
    (f := fun x => faddeevPhiC a x * numer a (-x))
    (g := fun x => exp (π * I * (a ^ 2 + (a ^ 2)⁻¹) / 12) * exp (π * I * x ^ 2) * denom a (-x))
    (isOpen_lt (by fun_prop) continuous_const) ?_ (by simpa using hpos) ?_
    (by fun_prop) (fun t => ?_) hx
  · have : {x : ℂ | |x.im| < (a + a⁻¹).re / 2} =
        imLm ⁻¹' Ioo (-((a + a⁻¹).re / 2)) ((a + a⁻¹).re / 2) := by
      ext z
      simp only [mem_ofPred_eq, abs_lt, mem_preimage, mem_Ioo]
      rfl
    rw [this]
    exact (convex_Ioo _ _).linear_preimage _
  · refine DifferentiableOn.mul (fun z hz => ?_) (by fun_prop)
    rw [add_re] at hz
    refine ((AndersenKashaev.hasDerivAt_logPhi ha (AndersenKashaev.isHeight_default ha).2
      hz).differentiableAt.cexp.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [(isOpen_lt (by fun_prop : Continuous fun x : ℂ => |x.im|)
      continuous_const).mem_nhds hz] with w hw
    exact AndersenKashaev.faddeevPhiC_eq_exp_faddeevPhiLog ha hw
  · have h := AndersenKashaev.faddeevPhiC_mul_neg ha t
    have ht : |(-t : ℂ).im| < (a + a⁻¹).re / 2 := by simpa using hpos
    have := faddeevPhiC_mul_denom ha him ht
    rw [← this, ← h]
    ring

/-- **The inversion relation of the products.** -/
theorem numer_mul_numer_neg (ha : 0 < a.re) (him : 0 < a.im) (x : ℂ) :
    numer a x * numer a (-x) =
      exp (π * I * (a ^ 2 + (a ^ 2)⁻¹) / 12) * exp (π * I * x ^ 2) *
        (denom a x * denom a (-x)) := by
  have hpos : 0 < (a + a⁻¹).re / 2 := by
    rw [add_re]; linarith [(inv_quadrant ha him).1]
  have hn := differentiable_numer ha him
  have hd := differentiable_denom ha him
  refine eqOn_of_real (f := fun x => numer a x * numer a (-x))
    (g := fun x => exp (π * I * (a ^ 2 + (a ^ 2)⁻¹) / 12) * exp (π * I * x ^ 2) *
      (denom a x * denom a (-x))) isOpen_univ convex_univ (mem_univ _) (by fun_prop) (by fun_prop)
    (fun t => ?_) (mem_univ x)
  have ht : |(t : ℂ).im| < (a + a⁻¹).re / 2 := by simpa using hpos
  have h1 := faddeevPhiC_mul_denom ha him ht
  have h2 := faddeevPhiC_mul_numer_neg ha him ht
  rw [← h1]
  linear_combination denom a t * h2

/-- Far to the left the products and their inverses are bounded. -/
theorem exists_norm_div_le (ha : 0 < a.re) (him : 0 < a.im) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℝ, ∀ x : ℂ, (a * (x + I / 2 * (a + a⁻¹))).re ≤ -δ →
      (a⁻¹ * (x - I / 2 * (a + a⁻¹))).re ≤ -δ →
        numer a x ≠ 0 ∧ denom a x ≠ 0 ∧ ‖numer a x / denom a x‖ ≤ M ∧
          ‖denom a x / numer a x‖ ≤ M := by
  obtain ⟨h1, h2⟩ := norm_nome_lt ha him
  set ρ := Real.exp (-(2 * π * δ))
  have hρ : ρ < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 (by positivity))
  obtain ⟨c₁, hc₁, hle₁⟩ := exists_le_norm_qProd h1 hρ
  obtain ⟨c₂, hc₂, hle₂⟩ := exists_le_norm_qProd h2 hρ
  have hnorm {s x : ℂ} (h : (s * x).re ≤ -δ) : ‖exp (2 * π * s * x)‖ ≤ ρ := by
    rw [norm_exp, mul_assoc, show (2 : ℂ) * π = ((2 * π : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2 * π)
    linarith
  set B₁ := Real.exp (1 / (1 - ‖exp (2 * π * I * a ^ 2)‖))
  set B₂ := Real.exp (1 / (1 - ‖exp (-2 * π * I * a⁻¹ ^ 2)‖))
  refine ⟨max (B₁ / c₂) (B₂ / c₁), fun x hx hx' => ?_⟩
  have k1 := hle₁ _ (hnorm hx)
  have k2 := hle₂ _ (hnorm hx')
  have u1 : ‖numer a x‖ ≤ B₁ := (norm_qProd_le h1 _).trans <| Real.exp_le_exp.2 <|
    div_le_div_of_nonneg_right ((hnorm hx).trans hρ.le) (sub_pos.2 h1).le
  have u2 : ‖denom a x‖ ≤ B₂ := (norm_qProd_le h2 _).trans <| Real.exp_le_exp.2 <|
    div_le_div_of_nonneg_right ((hnorm hx').trans hρ.le) (sub_pos.2 h2).le
  refine ⟨norm_pos_iff.1 (hc₁.trans_le k1), norm_pos_iff.1 (hc₂.trans_le k2), ?_, ?_⟩
  · rw [norm_div]
    exact (div_le_div₀ (Real.exp_nonneg _) u1 hc₂ k2).trans (le_max_left _ _)
  · rw [norm_div]
    exact (div_le_div₀ (Real.exp_nonneg _) u2 hc₁ k1).trans (le_max_right _ _)

end HolomorphicBlocks

end
