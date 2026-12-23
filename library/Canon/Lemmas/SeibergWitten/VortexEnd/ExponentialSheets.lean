/-
Sheets that are holomorphic functions of an exponential.
-/
import Canon.Lemmas.EmbeddedContact.Ends.Composition
import Canon.Lemmas.Manifold.Propagator.TwoPointQuotient
import Canon.Lemmas.SeibergWitten.VortexEnd.Hessian

/-!
# Sheets that are functions of an exponential

Let `h` be holomorphic near zero. The function `exp (-μ b) h (exp (-2 π b))` of `b` is a sheet over
a half-cylinder that closes up after one turn, up to a rotation by the angle `μ`. If several such
functions have different values at zero, then the distances of their sheets are comparable to their
size.

## Main definition

* `SeibergWitten.VortexEnd.expSheet`: these functions.

## Main results

* `SeibergWitten.VortexEnd.exists_isSheets_expSheet`: they are sheets.
* `SeibergWitten.VortexEnd.hasDecay_expSheet`: they decay exponentially.
-/

open Complex EmbeddedContact.Ends Filter Topology
open scoped ContDiff Real

noncomputable section

namespace SeibergWitten.VortexEnd

/-- The function `exp (-μ b) h (exp (-2 π b))`. -/
def expSheet (μ : ℝ) (h : ℂ → ℂ) (b : ℂ) : ℂ := exp (-(μ * b)) * h (exp (-(2 * π * b)))

variable {μ : ℝ} {h : ℂ → ℂ}

theorem expSheet_add_I (b : ℂ) : expSheet μ h (b + I) = exp (-(μ * I)) * expSheet μ h b := by
  have h1 : exp (-(2 * π * (b + I))) = exp (-(2 * π * b)) :=
    exp_eq_exp_iff_exists_int.2 ⟨-1, by push_cast; ring⟩
  rw [expSheet, expSheet, h1, ← mul_assoc, ← exp_add]
  ring_nf

theorem tendsto_exp_neg_two_pi_mul :
    Tendsto (fun b : ℂ => exp (-(2 * π * b))) (comap re atTop) (𝓝 0) := by
  refine tendsto_exp_comap_re_atBot.comp (tendsto_comap_iff.2 ?_)
  refine (tendsto_comap.const_mul_atTop_of_neg (r := -(2 * π)) ?_).congr fun b => by simp
  linarith [Real.two_pi_pos]

/-- **Functions of an exponential are sheets.** They decay at one rate. -/
theorem exists_isSheets_expSheet (hμ : 0 < μ) {n : ℕ} {h : Fin n → ℂ → ℂ}
    (hh : ∀ j, AnalyticAt ℂ (h j) 0) (h0 : ∀ j, h j 0 ≠ 0) (hi : Function.Injective (h · 0)) :
    ∃ S, IsSheets 1 μ S (fun j => expSheet μ (h j)) ∧
      (∀ j b, S < b.re → expSheet μ (h j) b ≠ 0) ∧ HasRate μ S (fun j => expSheet μ (h j)) n := by
  obtain ⟨c, hc, hc0⟩ : ∃ c : ℝ, (∀ i j, i ≠ j → c * ‖h i 0‖ < ‖h i 0 - h j 0‖) ∧ 0 < c := by
    refine Eventually.exists (f := 𝓝[>] 0) (.and (nhdsWithin_le_nhds ?_) self_mem_nhdsWithin)
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hij : i = j
    · exact .of_forall fun c h => absurd hij h
    · refine ((continuous_id.mul continuous_const).continuousAt.eventually_lt_const ?_).mono
        fun c hc _ => hc
      simpa using sub_ne_zero.2 (hi.ne hij)
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ j, 1 < B * ‖h j 0‖ ∧ ‖h j 0‖ < B :=
    (eventually_all.2 fun j => ((tendsto_id.atTop_mul_const
      (norm_pos_iff.2 (h0 j))).eventually_gt_atTop 1).and (eventually_gt_atTop ‖h j 0‖)).exists
  have h1 : ∀ᶠ x in 𝓝 (0 : ℂ), (∀ j, DifferentiableAt ℂ (h j) x ∧ 1 < B * ‖h j x‖ ∧ ‖h j x‖ < B) ∧
      ∀ i j, i ≠ j → c * ‖h i x‖ < ‖h i x - h j x‖ := by
    refine (eventually_all.2 fun j => ((hh j).eventually_analyticAt.mono fun x hx =>
      hx.differentiableAt).and (((continuousAt_const.mul
        (hh j).continuousAt.norm).eventually_const_lt (hB j).1).and
          ((hh j).continuousAt.norm.eventually_lt_const (hB j).2))).and
      (eventually_all.2 fun i => eventually_all.2 fun j => ?_)
    by_cases hij : i = j
    · exact .of_forall fun c h => absurd hij h
    · exact ((continuousAt_const.mul (hh i).continuousAt.norm).eventually_lt
        ((hh i).continuousAt.sub (hh j).continuousAt).norm (hc i j hij)).mono fun x hx _ => hx
  obtain ⟨S, hS⟩ := eventually_atTop.1 (eventually_comap.1
    (tendsto_exp_neg_two_pi_mul.eventually h1))
  refine ⟨S, ⟨fun j b hb => ?_, ⟨1, fun j b _ => ?_⟩, fun j => ?_, c, hc0, fun i j hij b hb => ?_⟩,
    fun j b hb => mul_ne_zero (exp_ne_zero _) fun h => ?_,
    .univ, B, Finset.card_fin n, fun j hj => absurd (Finset.mem_univ j) hj, fun j _ b hb => ?_⟩
  · exact (((differentiableAt_id.const_mul (μ : ℂ)).neg.cexp).mul
      (((hS b.re (le_of_lt hb) b rfl).1 j).1.comp b
        ((differentiableAt_id.const_mul (2 * π : ℂ)).neg.cexp))).differentiableWithinAt
  · simpa using expSheet_add_I (μ := μ) (h := h j) b
  · have h2 : Tendsto (fun b : ℂ => exp (-(μ * b))) (comap re atTop) (𝓝 0) := by
      refine tendsto_exp_comap_re_atBot.comp (tendsto_comap_iff.2 ?_)
      refine (tendsto_comap.const_mul_atTop_of_neg (r := -μ) (by linarith)).congr fun b => ?_
      simp
    have h3 := h2.mul ((hh j).continuousAt.tendsto.comp tendsto_exp_neg_two_pi_mul)
    rwa [zero_mul] at h3
  · rw [expSheet, expSheet, ← mul_sub, norm_mul, norm_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((hS b.re hb.le b rfl).2 i j hij).le (norm_nonneg _)
  · have h2 := ((hS b.re hb.le b rfl).1 j).2.1
    rw [h, norm_zero, mul_zero] at h2
    exact h2.not_gt one_pos
  · obtain ⟨-, h2, h3⟩ := (hS b.re hb.le b rfl).1 j
    have h4 : ‖exp (-(μ * b))‖ = Real.exp (-(μ * b.re)) := by rw [norm_exp]; simp
    simp only [expSheet, norm_mul, h4]
    have h5 := Real.exp_pos (-(μ * b.re))
    constructor <;> nlinarith

/-- **Functions of an exponential decay** in the coordinates of a tube in which the flow is a
rotation by the angle `μ`, up to full turns. -/
theorem hasDecay_expSheet (hh : AnalyticAt ℂ h 0) (m : ℤ) : HasDecay μ fun x : ℝ × ℝ =>
    exp ((μ + 2 * π * m) * x.2 * I) * expSheet μ h ⟨x.1, x.2⟩ := by
  obtain ⟨g, hg, hgh⟩ := Hadamard.exists_contDiff_eventuallyEq_of_contDiffAt (g := h) (p := 0)
    (hh.eventually_analyticAt.mono fun x hx => hx.contDiffAt.restrict_scalars ℝ)
  have he (c : ℂ) : ContDiff ℝ ∞ fun t : ℝ => exp (c * t * I) :=
    ((contDiff_const.mul ofRealCLM.contDiff).mul contDiff_const).cexp
  have hep (n : ℤ) (t : ℝ) : exp (2 * π * n * (t + 1 : ℝ) * I) = exp (2 * π * n * t * I) :=
    exp_eq_exp_iff_exists_int.2 ⟨n, by push_cast; ring⟩
  have h1 := (hasDecay_exp (-(2 * π))).comp_periodic (by simp [Real.pi_nonneg])
    (Φ := fun p : ℝ × ℝ =>
      exp (2 * π * m * p.1 * I) * (g (p.2 * exp (2 * π * (-1 : ℤ) * p.1 * I)) - g 0)) (by
      refine ((he _).comp contDiff_fst).mul ((hg.comp ?_).sub contDiff_const)
      exact (ofRealCLM.contDiff.comp contDiff_snd).mul ((he _).comp contDiff_fst))
    (fun t x => by simp only [hep]) (fun t => by simp)
  have h2 : HasDecay 0 fun z : ℝ × ℝ => exp (2 * π * m * z.2 * I) * g 0 :=
    hasDecay_of_periodic (f := fun t : ℝ => exp (2 * π * m * t * I) * g 0)
      ((he _).mul contDiff_const) fun t => by simp only [hep]
  have h3 := (hasDecay_exp (-μ)).bilin ((h1.mono (by simp [Real.pi_nonneg])).add h2) (.lsmul ℝ ℝ)
  rw [neg_neg, add_zero] at h3
  refine h3.congr ?_
  have h4 : Tendsto (fun x : ℝ × ℝ => (⟨x.1, x.2⟩ : ℂ)) (comap Prod.fst atTop) (comap re atTop) :=
    tendsto_comap_iff.2 tendsto_comap
  filter_upwards [(tendsto_exp_neg_two_pi_mul.comp h4).eventually hgh] with x hx
  have h5 (c : ℝ) : exp (-(c * ⟨x.1, x.2⟩)) = Real.exp (-c * x.1) * exp (-(c * x.2 * I)) := by
    rw [ofReal_exp, ← exp_add, ← re_add_im ⟨x.1, x.2⟩]
    push_cast
    ring_nf
  have h6 := h5 (2 * π)
  push_cast at h6
  have h7 : exp ((μ + 2 * π * m) * x.2 * I) * exp (-(μ * x.2 * I)) = exp (2 * π * m * x.2 * I) := by
    rw [← exp_add]
    ring_nf
  have h8 : exp (2 * π * (-1 : ℤ) * x.2 * I) = exp (-(2 * π * x.2 * I)) := by
    push_cast
    ring_nf
  change g (exp (-(2 * π * ⟨x.1, x.2⟩))) = h (exp (-(2 * π * ⟨x.1, x.2⟩))) at hx
  rw [h6] at hx
  simp only [ContinuousLinearMap.lsmul_apply, real_smul]
  rw [expSheet, h5, h6, h8, ← hx, ← h7]
  push_cast
  ring

end SeibergWitten.VortexEnd
