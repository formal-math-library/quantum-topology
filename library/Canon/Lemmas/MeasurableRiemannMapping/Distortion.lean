/-
Distortion bounds for normalised quasiconformal diffeomorphisms.
-/
import Canon.Lemmas.MeasurableRiemannMapping.CircleLength
import Canon.Lemmas.MeasurableRiemannMapping.Normalised
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Distortion of normalised quasiconformal maps

The spherical energy of a normalised map is bounded, so some circle in a long annulus has short
spherical image.  If the annulus is about `0` the image circle then lies near `∞`, since otherwise
a small disc would contain the images of `0` and `1`.  Hence normalised maps of one dilatation
tend to `∞` uniformly, by the inverse they are uniformly bounded on discs, and by short circles
again they are uniformly equicontinuous on discs.

## Main results

* `MeasurableRiemann.exists_forall_le_norm`: uniform behaviour at `∞`.
* `MeasurableRiemann.exists_forall_norm_le`: the uniform bound on discs.
* `MeasurableRiemann.exists_forall_norm_sub_le`: equicontinuity on discs.
* `MeasurableRiemann.exists_forall_setLIntegral_sq_le`: the energy on discs.
-/

open Complex MeasureTheory Set Function Metric Filter
open scoped Real
open StableMappingClass.Moduli

noncomputable section

namespace MeasurableRiemann

variable {k : ℝ} {e : ℂ ≃ₜ ℂ}

/-- The complement of a closed disc is preconnected. -/
theorem isPreconnected_compl_closedBall (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    IsPreconnected (closedBall c r)ᶜ := by
  have h : (closedBall c r)ᶜ = (fun p : ℝ × ℝ => circleMap c p.1 p.2) '' (Ioi r ×ˢ univ) := by
    ext w
    simp only [mem_compl_iff, mem_closedBall, not_le, mem_image, mem_prod, mem_Ioi, mem_univ,
      and_true, Prod.exists]
    constructor
    · exact fun hw => ⟨dist w c, arg (w - c), hw, by
        rw [circleMap, dist_eq_norm, norm_mul_exp_arg_mul_I, add_sub_cancel]⟩
    · rintro ⟨s, θ, hs, rfl⟩
      rw [dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos (hr.trans_lt hs)]
      exact hs
  rw [h]
  refine (isPreconnected_Ioi.prod isPreconnected_univ).image _ ?_
  unfold circleMap
  fun_prop

/-- A homeomorphism of the plane carrying a circle into a closed disc carries the closed disc it
bounds into the same one. -/
theorem image_closedBall_subset (e : ℂ ≃ₜ ℂ) {z₀ q : ℂ} {s δ : ℝ} (hδ : 0 ≤ δ)
    (h : e '' sphere z₀ s ⊆ closedBall q δ) : e '' closedBall z₀ s ⊆ closedBall q δ := by
  set C : Set ℂ := (closedBall q δ)ᶜ
  have hC : IsPreconnected (e.symm '' C) :=
    (isPreconnected_compl_closedBall q hδ).image _ e.symm.continuous.continuousOn
  have hsub : e.symm '' C ⊆ ball z₀ s ∪ (closedBall z₀ s)ᶜ := by
    rintro _ ⟨w, hw, rfl⟩
    rcases lt_trichotomy (dist (e.symm w) z₀) s with hlt | heq | hgt
    · exact Or.inl hlt
    · exact absurd (h ⟨e.symm w, heq, e.apply_symm_apply w⟩) hw
    · exact Or.inr (not_le.2 hgt : ¬dist (e.symm w) z₀ ≤ s)
  rcases isPreconnected_iff_subset_of_disjoint.1 hC _ _ isOpen_ball isClosed_closedBall.isOpen_compl
    hsub (by rw [(disjoint_compl_right.mono_left ball_subset_closedBall).inter_eq, inter_empty])
    with hb | hb
  · have hbd : Bornology.IsBounded C := by
      refine ((isCompact_closedBall z₀ s).image e.continuous).isBounded.subset fun w hw => ?_
      exact ⟨e.symm w, ball_subset_closedBall (hb ⟨w, hw, rfl⟩), e.apply_symm_apply w⟩
    have hu := hbd.union (isBounded_closedBall (x := q) (r := δ))
    rw [compl_union_self] at hu
    exact absurd hu (NormedSpace.unbounded_univ ℝ ℂ)
  · rintro _ ⟨z, hz, rfl⟩
    by_contra hne
    exact hb ⟨e z, hne, e.symm_apply_apply z⟩ hz

/-- A homeomorphism of the plane fixing `0` which moves a circle about `0` outside the disc of
radius `M` moves everything outside that circle outside that disc. -/
theorem le_norm_of_forall_sphere (e : ℂ ≃ₜ ℂ) (h0 : e 0 = 0) {s M : ℝ} (hs : 0 < s) (hM : 0 < M)
    (h : ∀ z ∈ sphere (0 : ℂ) s, M ≤ ‖e z‖) {z : ℂ} (hz : s ≤ ‖z‖) : M ≤ ‖e z‖ := by
  rcases hz.eq_or_lt with heq | hlt
  · exact h z (mem_sphere_zero_iff_norm.2 heq.symm)
  by_contra! hzM
  have hC : IsPreconnected (e.symm '' ball 0 M) :=
    (convex_ball _ _).isPreconnected.image _ e.symm.continuous.continuousOn
  have hsub : e.symm '' ball 0 M ⊆ ball 0 s ∪ (closedBall 0 s)ᶜ := by
    rintro _ ⟨w, hw, rfl⟩
    rcases lt_trichotomy ‖e.symm w‖ s with hlt | heq | hgt
    · exact Or.inl (mem_ball_zero_iff.2 hlt)
    · have := h _ (mem_sphere_zero_iff_norm.2 heq)
      rw [e.apply_symm_apply] at this
      exact absurd (mem_ball_zero_iff.1 hw) this.not_gt
    · exact Or.inr fun hc => hgt.not_ge (mem_closedBall_zero_iff.1 hc)
  rcases isPreconnected_iff_subset_of_disjoint.1 hC _ _ isOpen_ball isClosed_closedBall.isOpen_compl
    hsub (by rw [(disjoint_compl_right.mono_left ball_subset_closedBall).inter_eq, inter_empty])
    with hb | hb
  · exact hlt.not_gt <| mem_ball_zero_iff.1 <|
      hb ⟨e z, mem_ball_zero_iff.2 hzM, e.symm_apply_apply z⟩
  · exact hb ⟨e 0, by rw [h0]; exact mem_ball_self hM, e.symm_apply_apply 0⟩
      (mem_closedBall_self hs.le)

/-- The image of a circle moves as fast as the length bound times the radius. -/
theorem norm_fderiv_circle_le (f : ℂ → ℂ) (z₀ : ℂ) {s : ℝ} (hs : 0 ≤ s) (θ : ℝ) :
    ‖fderiv ℝ f (circleMap z₀ s θ) (circleMap 0 s θ * I)‖ ≤
      (1 + ‖f (circleMap z₀ s θ)‖ ^ 2) * (sphericalDensity f (circleMap z₀ s θ) * s) := by
  refine (norm_fderiv_apply_le f _ _).trans (le_of_eq ?_)
  rw [norm_mul, norm_circleMap_zero, abs_of_nonneg hs, norm_I, sphericalDensity]
  field_simp

/-- Along a curve of spherical length at most `L` either the point stays near `∞` or the curve is
short. -/
theorem near_infty_or_short {γ γ' : ℝ → ℂ} {h : ℝ → ℝ} {a b η : ℝ} (hη : 0 < η)
    (hγ : ∀ t, HasDerivAt γ (γ' t) t) (hγ' : Continuous γ') (hh : Continuous h)
    (hh₀ : ∀ t, 0 ≤ h t) (hbound : ∀ t, ‖γ' t‖ ≤ (1 + ‖γ t‖ ^ 2) * h t) :
    (∀ t ∈ Icc a b, (1 + ‖γ t‖ ^ 2)⁻¹ ≤ η + ∫ u in a..b, h u) ∨
      ∀ t ∈ Icc a b, ‖γ t - γ a‖ ≤ (∫ u in a..b, h u) / η := by
  have hc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt
  have hmono : ∀ {p q}, a ≤ p → p ≤ q → q ≤ b → ∫ u in p..q, h u ≤ ∫ u in a..b, h u :=
    fun hp hpq hq => intervalIntegral.integral_mono_interval hp hpq hq (.of_forall hh₀)
      (hh.intervalIntegrable _ _)
  by_cases hex : ∃ t₁ ∈ Icc a b, (1 + ‖γ t₁‖ ^ 2)⁻¹ ≤ η
  · obtain ⟨t₁, ht₁, hle⟩ := hex
    refine Or.inl fun t ht => ?_
    set u : ℝ → ℝ := fun t => (1 + ‖γ t‖ ^ 2)⁻¹
    set u' : ℝ → ℝ := fun t => -(2 * inner ℝ (γ t) (γ' t)) / (1 + ‖γ t‖ ^ 2) ^ 2
    have hu : ∀ t, HasDerivAt u (u' t) t := fun t => by
      have h1 := ((hγ t).norm_sq.const_add 1)
      exact h1.inv (by positivity)
    have hu'c : Continuous u' := by
      refine Continuous.div ?_ (by fun_prop) fun t => by positivity
      exact (continuous_const.mul (hc.inner hγ')).neg
    have hu'b : ∀ t, |u' t| ≤ h t := fun t => by
      rw [abs_div, abs_neg, abs_mul, abs_two, abs_of_pos (by positivity : (0 : ℝ) < (1 + _) ^ 2),
        div_le_iff₀ (by positivity)]
      have h1 := (abs_real_inner_le_norm (γ t) (γ' t)).trans
        (mul_le_mul_of_nonneg_left (hbound t) (norm_nonneg _))
      have h2 : 2 * ‖γ t‖ ≤ 1 + ‖γ t‖ ^ 2 := by nlinarith [sq_nonneg (‖γ t‖ - 1)]
      have h3 : 0 ≤ (1 + ‖γ t‖ ^ 2) * h t := mul_nonneg (by positivity) (hh₀ t)
      nlinarith [mul_le_mul_of_nonneg_right h2 h3]
    have hdiff : |u t - u t₁| ≤ ∫ v in a..b, h v := by
      rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hu v)
        (hu'c.intervalIntegrable _ _)]
      rcases le_total t₁ t with hle' | hle'
      · exact ((intervalIntegral.abs_integral_le_integral_abs hle').trans
          (intervalIntegral.integral_mono_on hle' (hu'c.abs.intervalIntegrable _ _)
            (hh.intervalIntegrable _ _) fun v _ => hu'b v)).trans (hmono ht₁.1 hle' ht.2)
      · rw [intervalIntegral.integral_symm, abs_neg]
        exact ((intervalIntegral.abs_integral_le_integral_abs hle').trans
          (intervalIntegral.integral_mono_on hle' (hu'c.abs.intervalIntegrable _ _)
            (hh.intervalIntegrable _ _) fun v _ => hu'b v)).trans (hmono ht.1 hle' ht₁.2)
    exact sub_le_iff_le_add.1 ((le_abs_self _).trans hdiff) |>.trans (by linarith)
  · push Not at hex
    refine Or.inr fun t ht => ?_
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hγ v)
      (hγ'.intervalIntegrable _ _)]
    refine ((intervalIntegral.norm_integral_le_integral_norm ht.1).trans
      (intervalIntegral.integral_mono_on ht.1 (hγ'.norm.intervalIntegrable _ _)
        ((hh.div_const η).intervalIntegrable _ _) fun v hv => ?_)).trans ?_
    · have hv' := hex v ⟨hv.1, hv.2.trans ht.2⟩
      rw [lt_inv_comm₀ hη (by positivity)] at hv'
      refine (hbound v).trans ?_
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right hv'.le (hh₀ v)
    · rw [intervalIntegral.integral_div]
      exact div_le_div_of_nonneg_right (hmono le_rfl ht.1 ht.2) hη.le

/-- Every point of a circle is reached with an angle in `[-π, π]`. -/
theorem exists_circleMap_eq {z z₀ : ℂ} {s : ℝ} (hz : z ∈ sphere z₀ s) :
    ∃ θ ∈ Icc (-π) π, circleMap z₀ s θ = z :=
  ⟨arg (z - z₀), ⟨(neg_pi_lt_arg _).le, arg_le_pi _⟩, by
    rw [circleMap, ← mem_sphere.1 hz, dist_eq_norm, norm_mul_exp_arg_mul_I, add_sub_cancel]⟩

/-- The derivative of a normalised map along a circle. -/
theorem IsNormalised.hasDerivAt_circle (h : IsNormalised k e) (z₀ : ℂ) (s θ : ℝ) :
    HasDerivAt (fun t => e (circleMap z₀ s t))
      (fderiv ℝ e (circleMap z₀ s θ) (circleMap 0 s θ * I)) θ :=
  (h.contDiff.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt θ
    (hasDerivAt_circleMap z₀ s θ)

/-- That derivative is continuous in the angle. -/
theorem IsNormalised.continuous_circle_deriv (h : IsNormalised k e) (z₀ : ℂ) (s : ℝ) :
    Continuous fun θ => fderiv ℝ e (circleMap z₀ s θ) (circleMap 0 s θ * I) :=
  ((h.contDiff.continuous_fderiv one_ne_zero).comp (continuous_circleMap z₀ s)).clm_apply
    ((continuous_circleMap 0 s).mul continuous_const)

/-- In a long annulus some circle has short spherical image. -/
theorem exists_circle_short {k : ℝ} (h₀ : 0 ≤ k) (h₁ : k < 1) {L : ℝ} (hL : 0 < L) :
    ∃ Λ : ℝ, 1 < Λ ∧ ∀ e : ℂ ≃ₜ ℂ, IsNormalised k e → ∀ (z₀ : ℂ) (r : ℝ), 0 < r →
      ∃ s ∈ Icc r (Λ * r), ∫ θ in (-π)..π, sphericalDensity e (circleMap z₀ s θ) * s ≤ L := by
  set E := dilatation k * sphereArea
  have hE : 0 ≤ E := mul_nonneg (dilatation_nonneg h₀ h₁) sphereArea_nonneg
  have hΛ : 1 < Real.exp (2 * π * E / L ^ 2 + 1) := Real.one_lt_exp_iff.2 (by positivity)
  refine ⟨Real.exp (2 * π * E / L ^ 2 + 1), hΛ, fun e he z₀ r hr => ?_⟩
  obtain ⟨s, hs, hle⟩ := exists_circle_length_le he.continuous_sphericalDensity z₀ hr
    (lt_mul_left hr hΛ) hE
    (he.lintegral_sphericalDensity_sq_le h₀ h₁)
  refine ⟨s, hs, ?_⟩
  rw [mul_div_cancel_right₀ _ hr.ne', Real.log_exp] at hle
  by_contra! hlt
  have h2 := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hlt hL.le two_ne_zero)
    (by positivity : (0 : ℝ) < 2 * π * E / L ^ 2 + 1)
  rw [mul_add, mul_one, mul_div_cancel₀ _ (by positivity : L ^ 2 ≠ 0)] at h2
  nlinarith [pow_pos hL 2]

/-- **Normalised maps tend to `∞` uniformly.** -/
theorem exists_forall_le_norm {k : ℝ} (h₀ : 0 ≤ k) (h₁ : k < 1) (M : ℝ) :
    ∃ S : ℝ, ∀ e : ℂ ≃ₜ ℂ, IsNormalised k e → ∀ z, S ≤ ‖z‖ → M ≤ ‖e z‖ := by
  set N := max M 1
  have hN : 1 ≤ N := le_max_right _ _
  set η : ℝ := 1 / (3 * (1 + N ^ 2))
  have hη : 0 < η := by positivity
  obtain ⟨Λ, hΛ, hcirc⟩ := exists_circle_short h₀ h₁ (div_pos hη (by norm_num : (0 : ℝ) < 5))
  refine ⟨Λ * 2, fun e he z hz => (le_max_left M 1).trans ?_⟩
  obtain ⟨s, hs, hL⟩ := hcirc e he 0 2 two_pos
  have hs0 : 0 < s := by linarith [hs.1]
  have hh₀ : ∀ θ, 0 ≤ sphericalDensity e (circleMap 0 s θ) * s := fun θ =>
    mul_nonneg (div_nonneg (by positivity) (by positivity)) hs0.le
  have hπ : -π ≤ π := by linarith [Real.pi_pos]
  rcases near_infty_or_short (a := -π) (b := π) hη (he.hasDerivAt_circle 0 s)
      (he.continuous_circle_deriv 0 s)
      ((he.continuous_sphericalDensity.comp (continuous_circleMap 0 s)).mul continuous_const) hh₀
      (norm_fderiv_circle_le e 0 hs0.le) with hfar | hshort
  · refine le_norm_of_forall_sphere e he.map_zero hs0 (by linarith) (fun w hw => ?_)
      (hs.2.trans hz)
    obtain ⟨θ, hθ, rfl⟩ := exists_circleMap_eq hw
    have h2 := (hfar θ hθ).trans (add_le_add le_rfl hL)
    rw [inv_le_iff_one_le_mul₀ (by positivity)] at h2
    by_contra! hlt
    have h3 : (1 + ‖e (circleMap 0 s θ)‖ ^ 2) ≤ 1 + N ^ 2 := by
      nlinarith [norm_nonneg (e (circleMap 0 s θ))]
    have h4 : η * (1 + N ^ 2) = 1 / 3 := by simp only [η]; field_simp
    nlinarith [mul_le_mul_of_nonneg_left h3 hη.le]
  · exfalso
    have hdiam : (∫ u in (-π)..π, sphericalDensity e (circleMap 0 s u) * s) / η ≤ 1 / 5 := by
      rw [div_le_iff₀ hη]
      linarith
    have hsub : e '' sphere 0 s ⊆ closedBall (e (circleMap 0 s (-π))) (1 / 5) := by
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨θ, hθ, rfl⟩ := exists_circleMap_eq hw
      rw [mem_closedBall, dist_eq_norm]
      exact (hshort θ hθ).trans hdiam
    have hb := image_closedBall_subset e (by norm_num) hsub
    have hz0 : (0 : ℂ) ∈ closedBall _ _ := hb ⟨0, mem_closedBall_self hs0.le, he.map_zero⟩
    have hz1 : (1 : ℂ) ∈ closedBall _ _ := hb ⟨1, by simp; linarith [hs.1], he.map_one⟩
    have := dist_triangle_right (1 : ℂ) 0 (e (circleMap 0 s (-π)))
    rw [mem_closedBall] at hz0 hz1
    rw [dist_zero_right, norm_one] at this
    linarith

/-- **Normalised maps are uniformly bounded on discs.** -/
theorem exists_forall_norm_le {k : ℝ} (h₀ : 0 ≤ k) (h₁ : k < 1) (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ e : ℂ ≃ₜ ℂ, IsNormalised k e → ∀ z, ‖z‖ ≤ R → ‖e z‖ ≤ M := by
  obtain ⟨S, hS⟩ := exists_forall_le_norm h₀ h₁ (R + 1)
  refine ⟨max S 0, le_max_right _ _, fun e he z hz => ?_⟩
  by_contra! hlt
  have := hS e.symm (he.symm h₁) (e z) ((le_max_left _ _).trans hlt.le)
  rw [e.symm_apply_apply] at this
  linarith

/-- **Normalised maps are uniformly equicontinuous on discs.** -/
theorem exists_forall_norm_sub_le {k : ℝ} (h₀ : 0 ≤ k) (h₁ : k < 1) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e : ℂ ≃ₜ ℂ, IsNormalised k e → ∀ z w, ‖z‖ ≤ R → ‖z - w‖ ≤ δ →
      ‖e z - e w‖ ≤ ε := by
  obtain ⟨M, hM0, hM⟩ := exists_forall_norm_le h₀ h₁ (R + 1)
  set L := ε / (2 * (1 + M ^ 2))
  obtain ⟨Λ, hΛ, hcirc⟩ := exists_circle_short h₀ h₁ (L := L) (by positivity)
  refine ⟨Λ⁻¹, inv_pos.2 (zero_lt_one.trans hΛ), fun e he z w hz hzw => ?_⟩
  have hΛ0 : 0 < Λ := zero_lt_one.trans hΛ
  obtain ⟨s, hs, hL⟩ := hcirc e he z Λ⁻¹ (inv_pos.2 hΛ0)
  have hs1 : s ≤ 1 := hs.2.trans_eq (mul_inv_cancel₀ hΛ0.ne')
  have hs0 : 0 < s := (inv_pos.2 hΛ0).trans_le hs.1
  have hnorm : ∀ θ, ‖e (circleMap z s θ)‖ ≤ M := fun θ => by
    refine hM e he _ ((norm_le_norm_add_norm_sub' _ z).trans ?_)
    rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos hs0]
    linarith
  have hdc : Continuous fun u => sphericalDensity e (circleMap z s u) * s :=
    (he.continuous_sphericalDensity.comp (continuous_circleMap z s)).mul continuous_const
  have hh₀ : ∀ θ, 0 ≤ sphericalDensity e (circleMap z s θ) * s := fun θ =>
    mul_nonneg (div_nonneg (by positivity) (by positivity)) hs0.le
  have hsub : e '' sphere z s ⊆ closedBall (e (circleMap z s (-π))) (ε / 2) := by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨θ, hθ, rfl⟩ := exists_circleMap_eq hv
    rw [mem_closedBall, dist_eq_norm, ← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => e (circleMap z s t)) (fun u _ => he.hasDerivAt_circle z s u)
      ((he.continuous_circle_deriv z s).intervalIntegrable _ _)]
    refine ((intervalIntegral.norm_integral_le_integral_norm hθ.1).trans
      (intervalIntegral.integral_mono_on hθ.1
        ((he.continuous_circle_deriv z s).norm.intervalIntegrable _ _)
        ((hdc.const_mul (1 + M ^ 2)).intervalIntegrable _ _) fun u _ => ?_)).trans ?_
    · refine (norm_fderiv_circle_le e z hs0.le u).trans (mul_le_mul_of_nonneg_right ?_ (hh₀ u))
      gcongr
      exact hnorm u
    · rw [intervalIntegral.integral_const_mul]
      refine (mul_le_mul_of_nonneg_left ((intervalIntegral.integral_mono_interval le_rfl hθ.1 hθ.2
        (.of_forall hh₀) (hdc.intervalIntegrable _ _)).trans hL) (by positivity)).trans_eq ?_
      simp only [L]
      field_simp
  have hb := image_closedBall_subset e (by positivity) hsub
  have h1 : e z ∈ closedBall _ _ := hb ⟨z, mem_closedBall_self hs0.le, rfl⟩
  have h2 : e w ∈ closedBall _ _ := hb ⟨w, by
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev]; exact hzw.trans hs.1, rfl⟩
  rw [← dist_eq_norm]
  rw [mem_closedBall] at h1 h2
  exact (dist_triangle_right _ _ _).trans (by linarith)

/-- The energy of normalised maps on discs is uniformly bounded. -/
theorem exists_forall_setLIntegral_sq_le {k : ℝ} (h₀ : 0 ≤ k) (h₁ : k < 1) (R : ℝ) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ e : ℂ ≃ₜ ℂ, IsNormalised k e →
      ∫⁻ z in closedBall 0 R, ENNReal.ofReal ((‖wirtinger e z‖ + ‖wirtingerBar e z‖) ^ 2) ≤
        ENNReal.ofReal E := by
  obtain ⟨M, hM0, hM⟩ := exists_forall_norm_le h₀ h₁ R
  refine ⟨dilatation k * (volume (closedBall (0 : ℂ) M)).toReal,
    mul_nonneg (dilatation_nonneg h₀ h₁) ENNReal.toReal_nonneg, fun e he => ?_⟩
  refine (he.setLIntegral_sq_le h₀ h₁ measurableSet_closedBall).trans ?_
  rw [ENNReal.ofReal_mul (dilatation_nonneg h₀ h₁),
    ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]
  refine mul_le_mul' le_rfl (measure_mono ?_)
  rintro _ ⟨z, hz, rfl⟩
  exact mem_closedBall_zero_iff.2 (hM e he z (mem_closedBall_zero_iff.1 hz))

end MeasurableRiemann
