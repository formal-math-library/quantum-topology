/-
Logarithms of quotients of functions with values in half planes.
-/
import Canon.Lemmas.Topology.LogChange
import Canon.Lemmas.Topology.LogPieces
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Logarithms between half planes

When two functions without zeros keep to closed half planes bounded by the real line, the
imaginary part of a logarithm of their quotient is, up to a constant, the difference of their
arguments.  At two points of both of two connected sets, on one of which the half planes are the
opposite ones, the imaginary part is therefore the same.

## Main definitions

* `Complex.halfArg`: the argument in a closed half plane.

## Main results

* `Complex.im_log_eq_of_half_planes`: the comparison.
* `Complex.continuous_logChange`: the change of the logarithm along a continuous family.
-/

open Set
open scoped ComplexConjugate

noncomputable section

namespace Complex

/-- The argument in the closed half plane `0 ≤ s * im`, from `0` to `π` if `0 < s` and from `-π`
to `0` otherwise. -/
def halfArg (s : ℝ) (z : ℂ) : ℝ :=
  if 0 < s then arg z else -arg (conj z)

/-- It is an argument. -/
theorem norm_mul_exp_halfArg (s : ℝ) (z : ℂ) : ‖z‖ * exp (halfArg s z * I) = z := by
  rw [halfArg]
  split_ifs
  · exact norm_mul_exp_arg_mul_I z
  · have := congrArg conj (norm_mul_exp_arg_mul_I (conj z))
    rw [map_mul, ← exp_conj, map_mul, conj_ofReal, conj_ofReal, conj_I, conj_conj, norm_conj]
      at this
    conv_rhs => rw [← this]
    congr 2
    push_cast
    ring

/-- It is continuous in its half plane. -/
theorem continuousOn_halfArg {s : ℝ} (hs : s ≠ 0) :
    ContinuousOn (halfArg s) {z | z ≠ 0 ∧ 0 ≤ s * z.im} := by
  have hup : ContinuousOn arg {z | z ≠ 0 ∧ 0 ≤ z.im} := fun z hz => by
    by_cases h : z ∈ slitPlane
    · exact (continuousAt_arg h).continuousWithinAt
    · rw [mem_slitPlane_iff, not_or, not_lt, not_not] at h
      exact (continuousWithinAt_arg_of_re_neg_of_im_zero
        (lt_of_le_of_ne h.1 fun e => hz.1 (Complex.ext e h.2)) h.2).mono fun w hw => hw.2
  rcases hs.lt_or_gt with h | h
  · have e : halfArg s = fun z => -arg (conj z) := funext fun z => if_neg h.not_gt
    rw [e]
    refine (hup.comp continuous_conj.continuousOn fun z hz => ⟨?_, ?_⟩).neg
    · simpa using hz.1
    · rw [conj_im]
      nlinarith [hz.2]
  · have e : halfArg s = arg := funext fun z => if_pos h
    rw [e]
    exact hup.mono fun z hz => ⟨hz.1, nonneg_of_mul_nonneg_right hz.2 h⟩

/-- On the real line the two arguments are opposite. -/
theorem halfArg_neg {s : ℝ} (hs : s ≠ 0) {z : ℂ} (hz : z.im = 0) :
    halfArg (-s) z = -halfArg s z := by
  have : conj z = z := conj_eq_iff_im.2 hz
  rcases hs.lt_or_gt with h | h <;> simp [halfArg, h, h.not_gt, this]

variable {A : Type*} [TopologicalSpace A] {F₀ F₁ ℓ : A → ℂ} {P Q : A}

/-- In one connected set with values in half planes, a logarithm of the quotient follows the
arguments. -/
theorem im_log_sub_eq_of_half_plane {H : Set A} (hH : IsPreconnected H)
    (hF₀ : ContinuousOn F₀ H) (h₀ : ∀ a ∈ H, F₀ a ≠ 0)
    (hF₁ : ContinuousOn F₁ H) (h₁ : ∀ a ∈ H, F₁ a ≠ 0)
    (hℓ : ContinuousOn ℓ H) (he : ∀ a ∈ H, exp (ℓ a) * F₀ a = F₁ a)
    {s₀ s₁ : ℝ} (hs₀ : s₀ ≠ 0) (hs₁ : s₁ ≠ 0) (hi₀ : ∀ a ∈ H, 0 ≤ s₀ * (F₀ a).im)
    (hi₁ : ∀ a ∈ H, 0 ≤ s₁ * (F₁ a).im) (hP : P ∈ H) (hQ : Q ∈ H) :
    (ℓ Q).im - (ℓ P).im = (halfArg s₁ (F₁ Q) - halfArg s₀ (F₀ Q)) -
      (halfArg s₁ (F₁ P) - halfArg s₀ (F₀ P)) := by
  let μ : A → ℂ := fun a => (Real.log ‖F₁ a‖ - Real.log ‖F₀ a‖ : ℝ) +
    (halfArg s₁ (F₁ a) - halfArg s₀ (F₀ a) : ℝ) * I
  have hμc : ContinuousOn μ H := by
    have a₁ := (continuousOn_halfArg hs₁).comp hF₁ fun a ha => ⟨h₁ a ha, hi₁ a ha⟩
    have a₀ := (continuousOn_halfArg hs₀).comp hF₀ fun a ha => ⟨h₀ a ha, hi₀ a ha⟩
    exact (continuous_ofReal.comp_continuousOn
      ((hF₁.norm.log fun a ha => norm_ne_zero_iff.2 (h₁ a ha)).sub
        (hF₀.norm.log fun a ha => norm_ne_zero_iff.2 (h₀ a ha)))).add
      ((continuous_ofReal.comp_continuousOn (a₁.sub a₀)).mul continuousOn_const)
  have hμ : ∀ a ∈ H, exp (ℓ a) = exp (μ a) := fun a ha => by
    refine mul_right_cancel₀ (h₀ a ha) ((he a ha).trans ?_)
    have n₁ : (‖F₁ a‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h₁ a ha))
    have n₀ : (‖F₀ a‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h₀ a ha))
    conv_rhs => rw [← norm_mul_exp_halfArg s₀ (F₀ a)]
    simp only [μ, ofReal_sub, exp_add, exp_sub, sub_mul, ← ofReal_exp,
      Real.exp_log (norm_pos_iff.2 (h₀ a ha)), Real.exp_log (norm_pos_iff.2 (h₁ a ha))]
    field_simp
    exact (norm_mul_exp_halfArg s₁ (F₁ a)).symm
  have := congrArg Complex.im (log_sub_log_eq_of_isPreconnected hH hℓ hμc hμ hP hQ)
  simpa [μ] using this

/-- **Two connected sets with opposite half planes.**  At two common points a logarithm of the
quotient has the same imaginary part. -/
theorem im_log_eq_of_half_planes {H H' : Set A} (hH : IsPreconnected H) (hH' : IsPreconnected H')
    (hF₀ : ContinuousOn F₀ (H ∪ H')) (h₀ : ∀ a ∈ H ∪ H', F₀ a ≠ 0)
    (hF₁ : ContinuousOn F₁ (H ∪ H')) (h₁ : ∀ a ∈ H ∪ H', F₁ a ≠ 0)
    (hℓ : ContinuousOn ℓ (H ∪ H')) (he : ∀ a ∈ H ∪ H', exp (ℓ a) * F₀ a = F₁ a)
    {s₀ s₁ : ℝ} (hs₀ : s₀ ≠ 0) (hs₁ : s₁ ≠ 0)
    (hi₀ : ∀ a ∈ H, 0 ≤ s₀ * (F₀ a).im) (hi₁ : ∀ a ∈ H, 0 ≤ s₁ * (F₁ a).im)
    (hi₀' : ∀ a ∈ H', s₀ * (F₀ a).im ≤ 0) (hi₁' : ∀ a ∈ H', s₁ * (F₁ a).im ≤ 0)
    (hP : P ∈ H ∩ H') (hQ : Q ∈ H ∩ H') : (ℓ Q).im = (ℓ P).im := by
  have hl : H ⊆ H ∪ H' := subset_union_left
  have hr : H' ⊆ H ∪ H' := subset_union_right
  have e := im_log_sub_eq_of_half_plane hH (hF₀.mono hl) (fun a ha => h₀ a (hl ha))
    (hF₁.mono hl) (fun a ha => h₁ a (hl ha)) (hℓ.mono hl) (fun a ha => he a (hl ha)) hs₀ hs₁ hi₀
    hi₁ hP.1 hQ.1
  have e' := im_log_sub_eq_of_half_plane hH' (hF₀.mono hr) (fun a ha => h₀ a (hr ha))
    (hF₁.mono hr) (fun a ha => h₁ a (hr ha)) (hℓ.mono hr) (fun a ha => he a (hr ha))
    (neg_ne_zero.2 hs₀) (neg_ne_zero.2 hs₁) (fun a ha => by linarith [hi₀' a ha])
    (fun a ha => by linarith [hi₁' a ha]) hP.2 hQ.2
  have z₀ : ∀ a ∈ H ∩ H', (F₀ a).im = 0 := fun a ha =>
    (mul_eq_zero.1 (le_antisymm (hi₀' a ha.2) (hi₀ a ha.1))).resolve_left hs₀
  have z₁ : ∀ a ∈ H ∩ H', (F₁ a).im = 0 := fun a ha =>
    (mul_eq_zero.1 (le_antisymm (hi₁' a ha.2) (hi₁ a ha.1))).resolve_left hs₁
  rw [halfArg_neg hs₁ (z₁ Q hQ), halfArg_neg hs₁ (z₁ P hP), halfArg_neg hs₀ (z₀ Q hQ),
    halfArg_neg hs₀ (z₀ P hP)] at e'
  linarith

/-- **Along a continuous family** the change of the logarithm is continuous. -/
theorem continuous_logChange {G : unitInterval × A → ℂ} (hG : Continuous G)
    (h0 : ∀ q, G q ≠ 0) : Continuous fun a => logChange fun t => G (t, a) := by
  let G' : unitInterval × A → ℂ := fun q => (G (0, q.2))⁻¹ * G q
  have hG' : Continuous G' :=
    ((hG.comp (continuous_const.prodMk continuous_snd)).inv₀ fun q => h0 _).mul hG
  obtain ⟨U, hU, hexp, hU0⟩ := exists_continuous_log_homotopy hG'
    (fun q => mul_ne_zero (inv_ne_zero (h0 _)) (h0 q)) (u := fun _ : A => (0 : ℂ))
    continuous_const fun a => by simp [G', inv_mul_cancel₀ (h0 (0, a))]
  have : (fun a => logChange fun t => G (t, a)) = fun a => U (1, a) - U (0, a) := funext fun a => by
    rw [← logChange_const_mul (γ := fun t => G (t, a)) (inv_ne_zero (h0 (0, a)))
      (hG.comp (continuous_id.prodMk continuous_const)) fun t => h0 (t, a)]
    exact logChange_eq (hU.comp (continuous_id.prodMk continuous_const)) fun t => hexp (t, a)
  rw [this]
  exact (hU.comp (continuous_const.prodMk continuous_id)).sub
    (hU.comp (continuous_const.prodMk continuous_id))

end Complex

end
