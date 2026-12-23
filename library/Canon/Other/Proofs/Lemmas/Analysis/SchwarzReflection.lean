import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Analytic.Order

/-!
# The Schwarz reflection principle

A function that is continuous on the part of a symmetric open set in the closed upper half plane,
holomorphic above the real axis and real on it extends holomorphically across the axis by
conjugation.
-/

noncomputable section

open Complex Set Metric MeasureTheory
open scoped ComplexConjugate Topology

namespace Canon

/-- The extension of a function to the lower half plane by conjugation. -/
def schwarzExtension (f : ℂ → ℂ) (z : ℂ) : ℂ := if 0 ≤ z.im then f z else conj (f (conj z))

/-- On the upper half plane the extension is the function. -/
lemma schwarzExtension_of_nonneg {f : ℂ → ℂ} {z : ℂ} (h : 0 ≤ z.im) :
    schwarzExtension f z = f z := if_pos h

/-- On the lower half plane the extension is the reflected function. -/
lemma schwarzExtension_of_nonpos {f : ℂ → ℂ} {z : ℂ} (hr : z.im = 0 → (f z).im = 0)
    (h : z.im ≤ 0) : schwarzExtension f z = conj (f (conj z)) := by
  rcases h.lt_or_eq with h' | h'
  · exact if_neg (not_le.2 h')
  · rw [schwarzExtension_of_nonneg h'.ge, conj_eq_iff_im.2 h', conj_eq_iff_im.2 (hr h')]

/-- A continuous function whose integral over rectangle boundaries vanishes on each side of the
real axis has vanishing integral over all rectangle boundaries. -/
lemma wedgeIntegral_eq_neg_of_split {g : ℂ → ℂ} {z w : ℂ} (hc : ContinuousOn g (Rectangle z w))
    (h : ∀ a b, Rectangle a b ⊆ Rectangle z w → (0 ≤ a.im ∧ 0 ≤ b.im) ∨ (a.im ≤ 0 ∧ b.im ≤ 0) →
      wedgeIntegral a b g = -wedgeIntegral b a g) :
    wedgeIntegral z w g = -wedgeIntegral w z g := by
  rcases le_total 0 z.im with hz | hz <;> rcases le_total 0 w.im with hw | hw
  · exact h z w subset_rfl (.inl ⟨hz, hw⟩)
  on_goal 3 => exact h z w subset_rfl (.inr ⟨hz, hw⟩)
  all_goals
    have hm : (0 : ℝ) ∈ uIcc z.im w.im := by rw [mem_uIcc]; tauto
    set p : ℂ := ⟨w.re, 0⟩
    set q : ℂ := ⟨z.re, 0⟩
    have hsub₁ : Rectangle z p ⊆ Rectangle z w :=
      reProdIm_subset_iff.2 (prod_mono subset_rfl (uIcc_subset_uIcc_left hm))
    have hsub₂ : Rectangle q w ⊆ Rectangle z w :=
      reProdIm_subset_iff.2 (prod_mono subset_rfl (uIcc_subset_uIcc_right hm))
    have e₁ := h z p hsub₁ (by simp [p]; tauto)
    have e₂ := h q w hsub₂ (by simp [q]; tauto)
    rw [← add_eq_zero_iff_eq_neg, wedgeIntegral_add_wedgeIntegral_eq] at e₁ e₂ ⊢
    have hv : ∀ x ∈ uIcc z.re w.re, ContinuousOn (fun y : ℝ => g (x + y * I)) (uIcc z.im w.im) :=
      fun x hx => hc.comp (by fun_prop) fun y hy => by simp [Rectangle, mem_reProdIm, hx, hy]
    have hi : ∀ x ∈ uIcc z.re w.re, (∫ y : ℝ in z.im..w.im, g (x + y * I)) =
        (∫ y : ℝ in z.im..0, g (x + y * I)) + ∫ y : ℝ in (0 : ℝ)..w.im, g (x + y * I) := by
      intro x hx
      exact (intervalIntegral.integral_add_adjacent_intervals
        (((hv x hx).mono (uIcc_subset_uIcc_left hm)).intervalIntegrable)
        (((hv x hx).mono (uIcc_subset_uIcc_right hm)).intervalIntegrable)).symm
    simp only [p, q] at e₁ e₂
    rw [hi _ right_mem_uIcc, hi _ left_mem_uIcc, smul_add, smul_add]
    linear_combination (norm := (simp only [smul_eq_mul]; ring)) e₁ + e₂

/-- **Schwarz reflection**: the extension by conjugation of a function real on the real axis is
holomorphic. -/
theorem differentiableOn_schwarzExtension {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hs : ∀ z ∈ U, conj z ∈ U) (hc : ContinuousOn f (U ∩ {z | 0 ≤ z.im}))
    (hd : DifferentiableOn ℂ f (U ∩ {z | 0 < z.im}))
    (hr : ∀ z ∈ U, z.im = 0 → (f z).im = 0) :
    DifferentiableOn ℂ (schwarzExtension f) U := by
  set g := schwarzExtension f with hg
  have hp : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  have hn : IsOpen {z : ℂ | z.im < 0} := isOpen_lt continuous_im continuous_const
  have hcu : ContinuousOn g (U ∩ {z | 0 ≤ z.im}) :=
    hc.congr fun z hz => schwarzExtension_of_nonneg hz.2
  have hcl : ContinuousOn g (U ∩ {z | z.im ≤ 0}) := by
    refine (continuous_conj.comp_continuousOn (hc.comp continuous_conj.continuousOn
      fun z hz => ⟨hs z hz.1, ?_⟩)).congr fun z hz => schwarzExtension_of_nonpos (hr z hz.1) hz.2
    simpa using hz.2
  have hcg : ContinuousOn g U := by
    intro z hz
    have h₁ : ContinuousWithinAt g (U ∩ {z | 0 ≤ z.im}) z := by
      by_cases h : 0 ≤ z.im
      · exact hcu z ⟨hz, h⟩
      · exact continuousWithinAt_of_notMem_closure fun hmem => h <|
          (isClosed_le continuous_const continuous_im).closure_subset
            (closure_mono inter_subset_right hmem)
    have h₂ : ContinuousWithinAt g (U ∩ {z | z.im ≤ 0}) z := by
      by_cases h : z.im ≤ 0
      · exact hcl z ⟨hz, h⟩
      · exact continuousWithinAt_of_notMem_closure fun hmem => h <|
          (isClosed_le continuous_im continuous_const).closure_subset
            (closure_mono inter_subset_right hmem)
    exact (h₁.union h₂).mono fun x hx =>
      (le_total 0 x.im).imp (fun h => ⟨hx, h⟩) fun h => ⟨hx, h⟩
  have hdu : ∀ z ∈ U, 0 < z.im → DifferentiableAt ℂ g z := fun z hz h =>
    (hd.differentiableAt ((hU.inter hp).mem_nhds ⟨hz, h⟩)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hp.mem_nhds h) fun x hx => schwarzExtension_of_nonneg
        (le_of_lt hx))
  have hdl : ∀ z ∈ U, z.im < 0 → DifferentiableAt ℂ g z := fun z hz h => by
    have hz' : DifferentiableAt ℂ f (conj z) :=
      hd.differentiableAt ((hU.inter hp).mem_nhds ⟨hs z hz, by simpa using h⟩)
    have h' := hz'.conj_conj
    rw [conj_conj] at h'
    refine h'.congr_of_eventuallyEq (Filter.eventually_of_mem (hn.mem_nhds h) fun x hx => ?_)
    exact if_neg (not_le.2 hx)
  refine (isConservativeOn_and_continuousOn_iff_isDifferentiableOn hU).1 ⟨?_, hcg⟩
  intro z w hzw
  refine wedgeIntegral_eq_neg_of_split (hcg.mono hzw) fun a b hab h => ?_
  have hsub := hab.trans hzw
  rw [← add_eq_zero_iff_eq_neg, wedgeIntegral_add_wedgeIntegral_eq]
  refine integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn g a b
    (hcg.mono hsub) fun x hx => ?_
  have hxU : x ∈ U := hsub ⟨Ioo_subset_Icc_self hx.1, Ioo_subset_Icc_self hx.2⟩
  have hxi := hx.2
  simp only [mem_preimage, mem_Ioo] at hxi
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact (hdu x hxU ((le_min ha hb).trans_lt hxi.1)).differentiableWithinAt
  · exact (hdl x hxU (hxi.2.trans_le (max_le ha hb))).differentiableWithinAt

/-- A holomorphic function that takes the upper half plane near a real point into the upper half
plane and is real there has non-zero derivative there. -/
theorem deriv_ne_zero_of_im_pos {g : ℂ → ℂ} {x₀ : ℂ} (hx : x₀.im = 0) (hgx : (g x₀).im = 0)
    (hg : AnalyticAt ℂ g x₀) (h : ∀ᶠ z in 𝓝 x₀, 0 < z.im → 0 < (g z).im) :
    deriv g x₀ ≠ 0 := by
  intro h₀
  set h' : ℂ → ℂ := fun z => g z - g x₀ with hh'
  have hh : AnalyticAt ℂ h' x₀ := hg.sub analyticAt_const
  have hne : analyticOrderAt h' x₀ ≠ ⊤ := fun htop => by
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1
      ((analyticOrderAt_eq_top.1 htop).and h)
    have hz : x₀ + (ε / 2 : ℝ) * I ∈ ball x₀ ε := by
      simp [abs_of_pos hε, hε]
    obtain ⟨e, hp⟩ := hb _ hz
    have hp' := hp (by simp [hx, hε])
    rw [show g (x₀ + (ε / 2 : ℝ) * I) = g x₀ from sub_eq_zero.1 e, hgx] at hp'
    exact lt_irrefl _ hp'
  set n := analyticOrderNatAt h' x₀ with hn
  obtain ⟨u, hu, hu₀, hfac⟩ := (hh.analyticOrderAt_eq_natCast).1
    (Nat.cast_analyticOrderNatAt hne).symm
  have hn2 : 2 ≤ n := by
    by_contra hlt
    rw [← hn] at hfac
    rcases (show n = 0 ∨ n = 1 by omega) with hn' | hn'
    · rw [hn'] at hfac
      exact hu₀ (by simpa [hh'] using hfac.self_of_nhds.symm)
    · rw [hn'] at hfac
      have hd : HasDerivAt (fun z => (z - x₀) ^ 1 • u z) (u x₀) x₀ := by
        simpa using ((hasDerivAt_id x₀).sub_const x₀).fun_mul hu.differentiableAt.hasDerivAt
      have := (hd.congr_of_eventuallyEq hfac).deriv
      simp [hh', h₀] at this
      exact hu₀ this.symm
  obtain ⟨θ, hθ, hneg⟩ : ∃ θ ∈ Ioo 0 Real.pi, (Complex.exp ((n * θ : ℝ) * I) * u x₀).im < 0 := by
    set φ := -Real.pi / 2 - Complex.arg (u x₀) with hφ
    have hval : ∀ t : ℝ, (∃ k : ℤ, t = φ + k * (2 * Real.pi)) →
        (Complex.exp (t * I) * u x₀).im < 0 := by
      rintro t ⟨k, rfl⟩
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (u x₀)]
      rw [mul_left_comm, ← Complex.exp_add, Complex.im_ofReal_mul, ← add_mul, ← Complex.ofReal_add,
        Complex.exp_ofReal_mul_I_im, show φ + k * (2 * Real.pi) + Complex.arg (u x₀) =
          -(Real.pi / 2) + k * (2 * Real.pi) by rw [hφ]; ring, Real.sin_add_int_mul_two_pi]
      simpa using norm_pos_iff.2 hu₀
    have h2 : (0 : ℝ) < 2 * Real.pi := by positivity
    obtain hlt | heq := (toIcoMod_mem_Ico h2 0 φ).1.lt_or_eq
    · have hhi := (toIcoMod_mem_Ico h2 0 φ).2
      refine ⟨toIcoMod h2 0 φ / n, ⟨by positivity, ?_⟩, hval _ ⟨-toIcoDiv h2 0 φ, ?_⟩⟩
      · have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
        rw [div_lt_iff₀ (by positivity)]
        nlinarith [Real.pi_pos]
      · rw [mul_div_cancel₀ _ (by positivity)]
        have := toIcoMod_add_toIcoDiv_zsmul h2 0 φ
        rw [zsmul_eq_mul] at this
        push_cast
        linarith
    · -- the angle is a multiple of a full turn: shift it by a small amount
      have hc : ContinuousAt (fun t : ℝ => (Complex.exp (t * I) * u x₀).im) 0 := by fun_prop
      have h00 : (Complex.exp ((0 : ℝ) * I) * u x₀).im < 0 := hval 0 ⟨-toIcoDiv h2 0 φ, by
        have := toIcoMod_add_toIcoDiv_zsmul h2 0 φ
        rw [zsmul_eq_mul, ← heq] at this
        push_cast
        linarith⟩
      obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 (hc.eventually_lt continuousAt_const h00)
      have h1n : (1 : ℝ) ≤ n := by exact_mod_cast (one_le_two.trans hn2)
      refine ⟨min (δ / (2 * n)) 1, ⟨by positivity, (min_le_right _ _).trans_lt
        (by linarith [Real.two_le_pi])⟩, hb ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
      calc (n : ℝ) * min (δ / (2 * n)) 1 ≤ n * (δ / (2 * n)) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
        _ < δ := by field_simp; linarith
  have hcont : ContinuousAt (fun t : ℝ => x₀ + (t : ℂ) * Complex.exp (θ * I)) 0 := by fun_prop
  have hU : ∀ᶠ t : ℝ in 𝓝 0, (0 < (x₀ + (t : ℂ) * Complex.exp (θ * I)).im →
      0 < (g (x₀ + (t : ℂ) * Complex.exp (θ * I))).im) ∧
      h' (x₀ + (t : ℂ) * Complex.exp (θ * I)) = (x₀ + (t : ℂ) * Complex.exp (θ * I) - x₀) ^ n •
        u (x₀ + (t : ℂ) * Complex.exp (θ * I)) ∧
      (Complex.exp ((n * θ : ℝ) * I) * u (x₀ + (t : ℂ) * Complex.exp (θ * I))).im < 0 := by
    have hc' : ContinuousAt (fun z => (Complex.exp ((n * θ : ℝ) * I) * u z).im) x₀ :=
      Complex.continuous_im.continuousAt.comp (continuousAt_const.mul hu.continuousAt)
    rw [← hn] at hfac
    refine (show Filter.Tendsto _ (𝓝 (0 : ℝ)) (𝓝 x₀) by simpa using hcont.tendsto).eventually
      (h.and (hfac.and
      (show ∀ᶠ z in 𝓝 x₀, (Complex.exp ((n * θ : ℝ) * I) * u z).im < 0 from ?_)))
    exact hc'.eventually_lt continuousAt_const hneg
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 hU
  obtain ⟨hp, he, hn'⟩ := hb (y := ε / 2) (by simp [abs_of_pos hε, hε])
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hp' := hp (by
    rw [Complex.add_im, hx, zero_add, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    positivity)
  have e' : (g (x₀ + ((ε / 2 : ℝ) : ℂ) * Complex.exp (θ * I))).im =
      (ε / 2) ^ n * (Complex.exp ((n * θ : ℝ) * I) *
        u (x₀ + ((ε / 2 : ℝ) : ℂ) * Complex.exp (θ * I))).im := by
    have := congrArg Complex.im he
    rw [hh', Complex.sub_im, hgx, sub_zero, add_sub_cancel_left, smul_eq_mul, mul_pow,
      ← Complex.exp_nat_mul, ← Complex.ofReal_pow, mul_assoc, Complex.im_ofReal_mul] at this
    rw [this]
    push_cast
    ring_nf
  rw [e'] at hp'
  exact not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn'.le) hp'

end Canon
