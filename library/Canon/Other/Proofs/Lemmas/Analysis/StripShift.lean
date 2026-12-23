import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Moving a horizontal line of integration across simple poles

The boundary integral of a quotient over a rectangle is the sum of its residues times the boundary
integrals of the simple fractions. Hence the change of the integral along a horizontal line, when
the line moves across finitely many simple poles, depends only on the residues.

## Main results

* `Complex.rectIntegral_div_eq_sum`
* `Complex.lineIntegral_sub_eq_of_residues_eq`
-/

noncomputable section

open Complex MeasureTheory Filter Topology Set

namespace Complex

/-- The integral over the boundary of the rectangle `[-T, T] × [a, b]`. -/
def rectIntegral (f : ℂ → ℂ) (a b T : ℝ) : ℂ :=
  (∫ x : ℝ in -T..T, f (x + a * I)) - (∫ x : ℝ in -T..T, f (x + b * I)) +
    I * (∫ y : ℝ in a..b, f (T + y * I)) - I * ∫ y : ℝ in a..b, f (-T + y * I)

variable {f g D : ℂ → ℂ} {a b T : ℝ}

/-- The boundary integral of the difference of a function and a combination of others, all
continuous on the boundary, is the difference of the boundary integrals. -/
theorem rectIntegral_sub_sum {ι : Type*} (s : Finset ι) (r : ι → ℂ) (h : ι → ℂ → ℂ)
    (hab : a ≤ b) (hT : 0 ≤ T) {E : Set ℂ}
    (hE : ∀ z : ℂ, |z.re| ≤ T → a ≤ z.im → z.im ≤ b →
      |z.re| = T ∨ z.im = a ∨ z.im = b → z ∈ E)
    (hf : ∀ z ∈ E, ContinuousAt f z) (hh : ∀ i ∈ s, ∀ z ∈ E, ContinuousAt (h i) z) :
    rectIntegral (fun z => f z - ∑ i ∈ s, r i * h i z) a b T =
      rectIntegral f a b T - ∑ i ∈ s, r i * rectIntegral (h i) a b T := by
  have key : ∀ (u v : ℝ) (γ : ℝ → ℂ), Continuous γ → (∀ x ∈ uIcc u v, γ x ∈ E) →
      ∫ x in u..v, (f (γ x) - ∑ i ∈ s, r i * h i (γ x)) =
        (∫ x in u..v, f (γ x)) - ∑ i ∈ s, r i * ∫ x in u..v, h i (γ x) := by
    intro u v γ hγ hm
    have hc : ∀ φ : ℂ → ℂ, (∀ z ∈ E, ContinuousAt φ z) →
        IntervalIntegrable (fun x => φ (γ x)) volume u v := fun φ hφ =>
      ContinuousOn.intervalIntegrable fun x hx =>
        ((hφ _ (hm x hx)).comp hγ.continuousAt).continuousWithinAt
    have hsum := hc (fun z => ∑ i ∈ s, r i * h i z) fun z hz =>
      tendsto_finsetSum s fun i hi => (continuousAt_const.mul (hh i hi z hz))
    rw [intervalIntegral.integral_sub (hc f hf) hsum,
      intervalIntegral.integral_finsetSum fun i hi => (hc (h i) (hh i hi)).const_mul (r i)]
    simp only [intervalIntegral.integral_const_mul]
  have hx : ∀ x ∈ uIcc (-T) T, |x| ≤ T := fun x hx => by
    rw [uIcc_of_le (by linarith)] at hx
    exact abs_le.2 hx
  have hy : ∀ y ∈ uIcc a b, a ≤ y ∧ y ≤ b := fun y hy => by rwa [uIcc_of_le hab] at hy
  simp only [rectIntegral]
  rw [key (-T) T (fun x => x + a * I) (by fun_prop) fun x h => hE _ (by simpa using hx x h)
      (by simp) (by simp [hab]) (Or.inr (Or.inl (by simp))),
    key (-T) T (fun x => x + b * I) (by fun_prop) fun x h => hE _ (by simpa using hx x h)
      (by simp [hab]) (by simp) (Or.inr (Or.inr (by simp))),
    key a b (fun y => T + y * I) (by fun_prop) fun y h => hE _ (by simp [abs_of_nonneg hT])
      (by simpa using (hy y h).1) (by simpa using (hy y h).2)
      (Or.inl (by simp [abs_of_nonneg hT])),
    key a b (fun y => -T + y * I) (by fun_prop) fun y h => hE _ (by simp [abs_of_nonneg hT])
      (by simpa using (hy y h).1) (by simpa using (hy y h).2)
      (Or.inl (by simp [abs_of_nonneg hT]))]
  simp only [mul_sub, mul_add, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    mul_left_comm I]
  ring

/-- The boundary integral of `g / D` over a rectangle on whose boundary `D` has no zero and in
which its zeros are simple. -/
theorem rectIntegral_div_eq_sum_of_differentiableOn {U : Set ℂ} (hU : IsOpen U)
    (hmemU : ∀ z : ℂ, |z.re| ≤ T → a ≤ z.im → z.im ≤ b → z ∈ U)
    (hg : DifferentiableOn ℂ g U) (hD : Differentiable ℂ D)
    {S : Finset ℂ} (hab : a ≤ b) (hT : 0 ≤ T)
    (hS : ∀ c ∈ S, a < c.im ∧ c.im < b ∧ |c.re| < T)
    (hzero : ∀ z : ℂ, |z.re| ≤ T → a ≤ z.im → z.im ≤ b → D z = 0 → z ∈ S)
    (hsimple : ∀ c ∈ S, D c = 0 ∧ deriv D c ≠ 0) :
    rectIntegral (fun z => g z / D z) a b T =
      ∑ c ∈ S, g c / deriv D c * rectIntegral (fun z => (z - c)⁻¹) a b T := by
  classical
  set K : ℂ → ℂ := fun z => g z / D z - ∑ c ∈ S, g c / deriv D c * (z - c)⁻¹
  have hgat : ∀ z : ℂ, |z.re| ≤ T → a ≤ z.im → z.im ≤ b → DifferentiableAt ℂ g z :=
    fun z h1 h2 h3 => hg.differentiableAt (hU.mem_nhds (hmemU z h1 h2 h3))
  have hlim : ∀ c ∈ S, ∃ v, Tendsto K (𝓝[≠] c) (𝓝 v) := by
    intro c hc
    have hd : DifferentiableAt ℂ (dslope D c) c :=
      ((Complex.differentiableOn_dslope univ_mem).2 hD.differentiableOn).differentiableAt univ_mem
    have hne : dslope D c c ≠ 0 := by rw [dslope_same]; exact (hsimple c hc).2
    set G : ℂ → ℂ := fun z => g z / dslope D c z
    have hG : DifferentiableAt ℂ G c :=
      (hgat c (hS c hc).2.2.le (hS c hc).1.le (hS c hc).2.1.le).div hd hne
    have h1 : ContinuousAt
        (fun z => dslope G c z - ∑ e ∈ S.erase c, g e / deriv D e * (z - e)⁻¹) c := by
      refine (continuousAt_dslope_same.2 hG).sub (tendsto_finsetSum _ fun e he => ?_)
      exact continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).inv₀
        (sub_ne_zero.2 (Finset.ne_of_mem_erase he).symm))
    refine ⟨_, (h1.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hzc : z - c ≠ 0 := sub_ne_zero.2 hz
    have e : g z / D z = G z / (z - c) := by
      simp only [G, dslope_of_ne _ hz, slope_def_field, (hsimple c hc).1, sub_zero]
      field_simp
    simp only [K, ← Finset.add_sum_erase S _ hc, e, dslope_of_ne _ hz, slope_def_field,
      show G c = g c / deriv D c by simp [G, dslope_same]]
    field_simp
    ring
  choose v hv using hlim
  set K' : ℂ → ℂ := fun z => if h : z ∈ S then v z h else K z
  have hK' : ∀ {z : ℂ}, z ∉ S → K z = K' z := fun h => by simp [K', h]
  have hnhds : ∀ z, ∀ᶠ w in 𝓝[≠] z, w ∉ S := fun z => by
    filter_upwards [nhdsWithin_le_nhds ((S.erase z).finite_toSet.isClosed.isOpen_compl.mem_nhds
      (Finset.notMem_erase z S)), self_mem_nhdsWithin] with w hw hne h
    exact hw (Finset.mem_erase.2 ⟨hne, h⟩)
  have hKd : ∀ z : ℂ, |z.re| ≤ T → a ≤ z.im → z.im ≤ b → z ∉ S → DifferentiableAt ℂ K' z := by
    intro z h1 h2 h3 hz
    have hDz : D z ≠ 0 := fun h => hz (hzero z h1 h2 h3 h)
    have hK : DifferentiableAt ℂ K z := ((hgat z h1 h2 h3).div hD.differentiableAt hDz).sub
      (DifferentiableAt.fun_sum fun c hc => (differentiableAt_id.sub_const c).inv
        (sub_ne_zero.2 fun h : z = c => hz (h ▸ hc)) |>.const_mul _)
    refine hK.congr_of_eventuallyEq ?_
    filter_upwards [S.finite_toSet.isClosed.isOpen_compl.mem_nhds hz] with w hw
    exact dif_neg hw
  have hKc : ∀ c ∈ S, ContinuousAt K' c := by
    intro c hc
    rw [← continuousWithinAt_compl_self, ContinuousWithinAt, show K' c = v c hc from dif_pos hc]
    exact (hv c hc).congr' ((hnhds c).mono fun w hw => by simp [K', hw])
  have hmem : ∀ {z : ℂ}, z ∈ uIcc (-T) T ×ℂ uIcc a b → |z.re| ≤ T ∧ a ≤ z.im ∧ z.im ≤ b := by
    intro z hz
    rw [mem_reProdIm, uIcc_of_le (by linarith), uIcc_of_le hab] at hz
    exact ⟨abs_le.2 hz.1, hz.2.1, hz.2.2⟩
  have h0 := integral_boundary_rect_eq_zero_of_differentiable_on_off_countable K'
    (-T + a * I) (T + b * I) (S : Set ℂ) S.countable_toSet ?_ ?_
  rotate_left
  · intro z hz
    have hz' := hmem (z := z) (by simpa using hz)
    by_cases h : z ∈ S
    · exact (hKc z h).continuousWithinAt
    · exact (hKd z hz'.1 hz'.2.1 hz'.2.2 h).continuousAt.continuousWithinAt
  · intro z hz
    have hz1 := hz.1
    simp only [mem_reProdIm, add_re, neg_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, add_zero, add_im, neg_im, neg_zero, mul_im, zero_add, sub_self,
      min_eq_left hab, max_eq_right hab, min_eq_left (neg_le_self hT),
      max_eq_right (neg_le_self hT), Set.mem_Ioo] at hz1
    exact hKd z (abs_le.2 ⟨hz1.1.1.le, hz1.1.2.le⟩) hz1.2.1.le hz1.2.2.le hz.2
  have hedge : ∀ z : ℂ, |z.re| ≤ T → a ≤ z.im → z.im ≤ b →
      |z.re| = T ∨ z.im = a ∨ z.im = b → z ∉ S := fun z h1 h2 h3 h4 h => by
    obtain ⟨e1, e2, e3⟩ := hS z h
    rcases h4 with h4 | h4 | h4 <;> linarith
  simp only [add_re, neg_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    add_zero, add_im, neg_im, neg_zero, mul_im, zero_add, sub_self, ofReal_neg] at h0
  have hK0 : rectIntegral K a b T = 0 := by
    rw [← h0]
    have hx : ∀ x ∈ uIcc (-T) T, ∀ c ∈ ({a, b} : Set ℝ), (x + c * I : ℂ) ∉ S := by
      intro x hx c hc
      rw [uIcc_of_le (by linarith)] at hx
      rcases hc with rfl | rfl
      · exact hedge _ (by simpa using abs_le.2 hx) (by simp) (by simp [hab])
          (Or.inr (Or.inl (by simp)))
      · exact hedge _ (by simpa using abs_le.2 hx) (by simp [hab]) (by simp)
          (Or.inr (Or.inr (by simp)))
    have hy : ∀ y ∈ uIcc a b, ∀ c : ℂ, c.im = 0 → |c.re| = T → c + y * I ∉ S := by
      intro y hy c hc hc'
      rw [uIcc_of_le hab] at hy
      exact hedge _ (by simp [hc']) (by simp [hc, hy.1]) (by simp [hc, hy.2])
        (Or.inl (by simp [hc']))
    simp only [rectIntegral, smul_eq_mul]
    congr 1
    · congr 1
      · congr 1
        · exact intervalIntegral.integral_congr fun x h => hK' (hx x h a (Or.inl rfl))
        · exact intervalIntegral.integral_congr fun x h => hK' (hx x h b (Or.inr rfl))
      · congr 1
        exact intervalIntegral.integral_congr fun y h =>
          hK' (hy y h T (by simp) (by simp [abs_of_nonneg hT]))
    · congr 1
      exact intervalIntegral.integral_congr fun y h =>
        hK' (hy y h (-T) (by simp) (by simp [abs_of_nonneg hT]))
  have hsub := rectIntegral_sub_sum (f := fun z => g z / D z) S (fun c => g c / deriv D c)
    (fun c z => (z - c)⁻¹) hab hT (E := {z | z ∉ S ∧ D z ≠ 0 ∧ DifferentiableAt ℂ g z})
    (fun z h1 h2 h3 h4 => ⟨hedge z h1 h2 h3 h4,
      fun h => hedge z h1 h2 h3 h4 (hzero z h1 h2 h3 h), hgat z h1 h2 h3⟩)
    (fun z hz => (hz.2.2.div hD.differentiableAt hz.2.1).continuousAt)
    (fun c hc z hz => (continuousAt_id.sub continuousAt_const).inv₀
      (sub_ne_zero.2 fun h : z = c => hz.1 (h ▸ hc)))
  change rectIntegral (fun z => g z / D z - ∑ c ∈ S, g c / deriv D c * (z - c)⁻¹) a b T = 0 at hK0
  rw [hsub] at hK0
  exact sub_eq_zero.1 hK0

/-- The boundary integral of a quotient by entire functions, over a rectangle on whose boundary the
denominator has no zero and in which its zeros are simple. -/
theorem rectIntegral_div_eq_sum (hg : Differentiable ℂ g) (hD : Differentiable ℂ D)
    {S : Finset ℂ} (hab : a ≤ b) (hT : 0 ≤ T)
    (hS : ∀ c ∈ S, a < c.im ∧ c.im < b ∧ |c.re| < T)
    (hzero : ∀ z : ℂ, |z.re| ≤ T → a ≤ z.im → z.im ≤ b → D z = 0 → z ∈ S)
    (hsimple : ∀ c ∈ S, D c = 0 ∧ deriv D c ≠ 0) :
    rectIntegral (fun z => g z / D z) a b T =
      ∑ c ∈ S, g c / deriv D c * rectIntegral (fun z => (z - c)⁻¹) a b T :=
  rectIntegral_div_eq_sum_of_differentiableOn isOpen_univ (fun z _ _ _ => mem_univ z)
    hg.differentiableOn hD hab hT hS hzero hsimple

/-- Around a point inside the rectangle the boundary integral of the simple fraction is `2 π i`. -/
theorem rectIntegral_inv_sub {c : ℂ} (ha : a < c.im) (hb : c.im < b) (hc : |c.re| < T) :
    rectIntegral (fun z => (z - c)⁻¹) a b T = 2 * Real.pi * I := by
  obtain ⟨hc1, hc2⟩ := abs_lt.1 hc
  have horiz : ∀ y : ℝ, y ≠ c.im → ∫ x : ℝ in -T..T, ((x : ℂ) + y * I - c)⁻¹ =
      log (T + y * I - c) - log (-T + y * I - c) := by
    intro y hy
    have hs : ∀ x : ℝ, (x : ℂ) + y * I - c ∈ slitPlane := fun x =>
      mem_slitPlane_iff.2 (Or.inr (by simpa [sub_eq_zero] using hy))
    have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => log ((x : ℂ) + y * I - c))
        ((x : ℂ) + y * I - c)⁻¹ x := fun x => by
      simpa using ((((hasDerivAt_id (x : ℂ)).add_const ((y : ℂ) * I)).sub_const c).clog
        (hs x)).comp_ofReal
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)]
    · push_cast
      rfl
    · exact (Continuous.inv₀ (by fun_prop) fun x => slitPlane_ne_zero (hs x)).intervalIntegrable _ _
  have hvert : ∀ x : ℝ, ∀ σ : ℂ, (∀ y : ℝ, σ * ((x : ℂ) + y * I - c) ∈ slitPlane) →
      I * ∫ y : ℝ in a..b, ((x : ℂ) + y * I - c)⁻¹ =
        log (σ * (x + b * I - c)) - log (σ * (x + a * I - c)) := by
    intro x σ hs
    have hσ : σ ≠ 0 := left_ne_zero_of_mul (slitPlane_ne_zero (hs 0))
    have hd : ∀ y : ℝ, HasDerivAt (fun y : ℝ => log (σ * ((x : ℂ) + y * I - c)))
        (I * ((x : ℂ) + y * I - c)⁻¹) y := fun y => by
      have h := (((((hasDerivAt_id (y : ℂ)).mul_const I).const_add (x : ℂ)).sub_const c).const_mul
        σ).clog (hs y)
      refine h.comp_ofReal.congr_deriv ?_
      have := right_ne_zero_of_mul (slitPlane_ne_zero (hs y))
      simp only [id]
      field_simp
    rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)]
    exact (continuous_const.mul (Continuous.inv₀ (by fun_prop) fun y =>
      right_ne_zero_of_mul (slitPlane_ne_zero (hs y)))).intervalIntegrable _ _
  have hR := hvert T 1 fun y => mem_slitPlane_iff.2 (Or.inl (by simp; linarith))
  have hL := hvert (-T) (-1) fun y => mem_slitPlane_iff.2 (Or.inl (by simp; linarith))
  push_cast at hL
  simp only [one_mul, neg_one_mul] at hR hL
  simp only [rectIntegral]
  rw [horiz a ha.ne, horiz b hb.ne', hR, hL]
  have hA : log (-(-(T : ℂ) + a * I - c)) = log (-(T : ℂ) + a * I - c) + Real.pi * I := by
    rw [log, log, norm_neg, arg_neg_eq_arg_add_pi_of_im_neg (by simp; linarith)]
    push_cast
    ring
  have hB : log (-(-(T : ℂ) + b * I - c)) = log (-(T : ℂ) + b * I - c) - Real.pi * I := by
    rw [log, log, norm_neg, arg_neg_eq_arg_sub_pi_of_im_pos (by simp; linarith)]
    push_cast
    ring
  rw [hA, hB]
  ring

/-- Boundary integrals over rectangles that widen to a strip tend to the difference of the two
line integrals. -/
theorem tendsto_rectIntegral (ha : Integrable fun x : ℝ => f (x + a * I))
    (hb : Integrable fun x : ℝ => f (x + b * I)) {B : ℝ → ℝ}
    (hbound : ∀ᶠ x : ℝ in atTop, ∀ y ∈ uIoc a b, ‖f (x + y * I)‖ ≤ B x ∧ ‖f (-x + y * I)‖ ≤ B x)
    (hB : Tendsto B atTop (𝓝 0)) :
    Tendsto (rectIntegral f a b) atTop
      (𝓝 ((∫ x : ℝ, f (x + a * I)) - ∫ x : ℝ, f (x + b * I))) := by
  have hlim : ∀ {c : ℝ}, Integrable (fun x : ℝ => f (x + c * I)) →
      Tendsto (fun T : ℝ => ∫ x : ℝ in -T..T, f (x + c * I)) atTop (𝓝 (∫ x : ℝ, f (x + c * I))) :=
    fun h => intervalIntegral_tendsto_integral h tendsto_neg_atTop_atBot tendsto_id
  have hB' : Tendsto (fun T => B T * |b - a|) atTop (𝓝 0) := by simpa using hB.mul_const |b - a|
  have h1 : Tendsto (fun T : ℝ => ∫ y : ℝ in a..b, f (T + y * I)) atTop (𝓝 0) :=
    squeeze_zero_norm' (hbound.mono fun T h =>
      intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => (h y hy).1) hB'
  have h2 : Tendsto (fun T : ℝ => ∫ y : ℝ in a..b, f (-T + y * I)) atTop (𝓝 0) :=
    squeeze_zero_norm' (hbound.mono fun T h =>
      intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => (h y hy).2) hB'
  unfold rectIntegral
  simpa using
    (((hlim ha).sub (hlim hb)).add (h1.const_mul I)).sub (h2.const_mul I)

/-- The change of the line integral across a strip is the same for two quotients with the same
denominator whose numerators agree at its zeros in the strip. -/
theorem lineIntegral_sub_eq_of_residues_eq {g₁ g₂ : ℂ → ℂ} (hg₁ : Differentiable ℂ g₁)
    (hg₂ : Differentiable ℂ g₂) (hD : Differentiable ℂ D) {S : Finset ℂ} (hab : a ≤ b)
    (hS : ∀ c ∈ S, a < c.im ∧ c.im < b)
    (hzero : ∀ z : ℂ, a ≤ z.im → z.im ≤ b → D z = 0 → z ∈ S)
    (hsimple : ∀ c ∈ S, D c = 0 ∧ deriv D c ≠ 0) (heq : ∀ c ∈ S, g₁ c = g₂ c) {L₁ L₂ : ℂ}
    (h₁ : Tendsto (rectIntegral (fun z => g₁ z / D z) a b) atTop (𝓝 L₁))
    (h₂ : Tendsto (rectIntegral (fun z => g₂ z / D z) a b) atTop (𝓝 L₂)) : L₁ = L₂ := by
  refine tendsto_nhds_unique (h₁.congr' ?_) h₂
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    S.eventually_all.2 fun c _ => eventually_gt_atTop |c.re|] with T hT hre
  rw [rectIntegral_div_eq_sum hg₁ hD hab hT (fun c hc => ⟨(hS c hc).1, (hS c hc).2, hre c hc⟩)
      (fun z _ => hzero z) hsimple,
    rectIntegral_div_eq_sum hg₂ hD hab hT (fun c hc => ⟨(hS c hc).1, (hS c hc).2, hre c hc⟩)
      (fun z _ => hzero z) hsimple]
  exact Finset.sum_congr rfl fun c hc => by rw [heq c hc]

end Complex

end
