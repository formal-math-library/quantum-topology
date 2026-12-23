import Canon.Other.Proofs.Lemmas.Analysis.ScaledZero
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Topology.Algebra.Order.Field

/-!
# A curve that turns about a point, inverted and scaled down

A curve in the upper half plane from one side of the origin to the other that turns about it
without stopping becomes, inverted and scaled down, a curve that crosses once, and transversally,
any curve through the origin that is transversal to the axis. The latter is given as the zeros of
a function.

## Main results

* `Canon.eventually_existsUnique_zero_inverted`
-/

open Set Filter Topology

namespace Canon

/-- The inverse of a curve that turns about the origin meets a line in the upper half plane in
one direction only. -/
private theorem exists_sign {w w' : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hw : ∀ x ∈ Icc a b, HasDerivAt w (w' x) x) (hw' : ContinuousOn w' (Icc a b))
    (him : ∀ x ∈ Ioo a b, 0 < (w x).im) (ha : (w a).im = 0) (hb : (w b).im = 0)
    (hends : (w a).re * (w b).re < 0) (hturn : ∀ x ∈ Icc a b, (starRingEnd ℂ (w x) * w' x).im ≠ 0)
    (α β : ℝ) (hα : α ≠ 0) :
    ∃ σ : ℝ, σ ≠ 0 ∧ σ * (α * (-(w a)⁻¹).re + β * (-(w a)⁻¹).im) < 0 ∧
      0 < σ * (α * (-(w b)⁻¹).re + β * (-(w b)⁻¹).im) ∧
      ∀ x ∈ Icc a b, α * (-(w x)⁻¹).re + β * (-(w x)⁻¹).im = 0 →
        0 < σ * (α * (w' x / w x ^ 2).re + β * (w' x / w x ^ 2).im) := by
  have hwc : ContinuousOn w (Icc a b) := fun x hx => (hw x hx).continuousAt.continuousWithinAt
  set X := fun x => (starRingEnd ℂ (w x) * w' x).im
  have hXc : ContinuousOn X (Icc a b) :=
    Complex.continuous_im.comp_continuousOn ((Complex.continuous_conj.comp_continuousOn hwc).mul
      hw')
  have hXb : ∀ x ∈ Icc a b, 0 < X b * X x := fun x hx => by
    by_contra! hle
    obtain ⟨y, hy, hy0⟩ := intermediate_value_uIcc (hXc.mono
      (uIcc_subset_Icc hx (right_mem_Icc.2 hab.le)))
      (show (0 : ℝ) ∈ uIcc (X x) (X b) by
        rcases mul_nonpos_iff.1 hle with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact mem_uIcc.2 (.inl ⟨h₂, h₁⟩)
        · exact mem_uIcc.2 (.inr ⟨h₁, h₂⟩))
    exact hturn y (uIcc_subset_Icc hx (right_mem_Icc.2 hab.le) hy) hy0
  -- at the end the curve comes down to the axis
  have hdown : (w' b).im ≤ 0 := by
    refine le_of_tendsto ((hasDerivAt_iff_tendsto_slope_left_right.1
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt b (hw b (right_mem_Icc.2 hab.le)))).1) ?_
    filter_upwards [Ioo_mem_nhdsLT hab] with x hx
    simp only [slope_def_field, Function.comp, Complex.imCLM_apply, hb, sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos (him x hx).le (sub_nonpos.2 hx.2.le)
  have hXbd : X b = (w b).re * (w' b).im := by simp [X, hb]
  have hbne : (w b).re ≠ 0 := fun h => by simp [h] at hends
  have hdown' : (w' b).im < 0 := hdown.lt_of_ne fun h =>
    hturn b (right_mem_Icc.2 hab.le) (hXbd.trans (by rw [h, mul_zero]))
  have hre : ∀ z : ℂ, z.im = 0 → (-z⁻¹).re = -z.re⁻¹ ∧ (-z⁻¹).im = 0 := fun z hz => by
    rw [← Complex.re_add_im z, hz]
    simp
  refine ⟨α * X b, mul_ne_zero hα (hturn b (right_mem_Icc.2 hab.le)), ?_, ?_, fun x hx hx0 => ?_⟩
  · rw [(hre _ ha).1, (hre _ ha).2, hXbd]
    have hane : (w a).re ≠ 0 := fun h => by simp [h] at hends
    have h : (w b).re * (w a).re⁻¹ < 0 := by
      rw [← div_eq_mul_inv, div_neg_iff]
      rcases mul_neg_iff.1 hends with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact .inr ⟨h₂, h₁⟩
      · exact .inl ⟨h₂, h₁⟩
    calc α * ((w b).re * (w' b).im) * (α * -(w a).re⁻¹ + β * 0)
        = -(α ^ 2 * (w' b).im * ((w b).re * (w a).re⁻¹)) := by ring
      _ < 0 := neg_lt_zero.2 (mul_pos_of_neg_of_neg
          (mul_neg_of_pos_of_neg (pow_two_pos_of_ne_zero hα) hdown') h)
  · rw [(hre _ hb).1, (hre _ hb).2, hXbd]
    calc (0 : ℝ) < -(α ^ 2 * (w' b).im) := neg_pos.2
          (mul_neg_of_pos_of_neg (pow_two_pos_of_ne_zero hα) hdown')
      _ = α * ((w b).re * (w' b).im) * (α * -(w b).re⁻¹ + β * 0) := by field_simp; ring
  · have hxin : x ∈ Ioo a b := by
      refine ⟨hx.1.lt_of_ne fun e => ?_, hx.2.lt_of_ne fun e => ?_⟩
      · subst e
        rw [(hre _ ha).1, (hre _ ha).2] at hx0
        simp [hα] at hx0
        simp [hx0] at hends
      · subst e
        rw [(hre _ hb).1, (hre _ hb).2] at hx0
        simp [hα] at hx0
        exact hbne hx0
    have hne : w x ≠ 0 := fun h => (him x hxin).ne' (by simp [h])
    have hz : 0 < (-(w x)⁻¹).im := by
      rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
      exact div_pos (him x hxin) (Complex.normSq_pos.2 hne)
    set ζ := -(w x)⁻¹
    set ζ' := w' x / w x ^ 2
    have hcross : (starRingEnd ℂ ζ * ζ').im = -X x / Complex.normSq (w x) ^ 2 := by
      have h : starRingEnd ℂ ζ * ζ' =
          -(starRingEnd ℂ (w x) * w' x) / ((Complex.normSq (w x) ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_pow, ← Complex.mul_conj, show ζ = -(w x)⁻¹ from rfl,
          show ζ' = w' x / w x ^ 2 from rfl, map_neg, map_inv₀]
        have : starRingEnd ℂ (w x) ≠ 0 := (map_ne_zero _).2 hne
        field_simp
      rw [h, Complex.div_ofReal_im, Complex.neg_im]
    have hid : α * (starRingEnd ℂ ζ * ζ').im = -ζ.im * (α * ζ'.re + β * ζ'.im) := by
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
      linear_combination ζ'.im * hx0
    have hsq : 0 < α ^ 2 * (X b * X x) / Complex.normSq (w x) ^ 2 :=
      div_pos (mul_pos (pow_two_pos_of_ne_zero hα) (hXb x hx))
        (pow_pos (Complex.normSq_pos.2 hne) 2)
    refine pos_of_mul_pos_right (a := ζ.im) ?_ hz.le
    calc 0 < α ^ 2 * (X b * X x) / Complex.normSq (w x) ^ 2 := hsq
      _ = -(α * X b * (α * (starRingEnd ℂ ζ * ζ').im)) := by rw [hcross]; ring
      _ = ζ.im * (α * X b * (α * ζ'.re + β * ζ'.im)) := by rw [hid]; ring

/-- A curve in the upper half plane that turns about the origin, inverted and scaled down, meets
once and transversally the zeros of a function whose differential is not zero along the axis. -/
theorem eventually_existsUnique_zero_inverted {q : ℂ → ℝ} (hq : ContDiffAt ℝ 1 q 0) (hq0 : q 0 = 0)
    (hq1 : fderiv ℝ q 0 1 ≠ 0) {w w' : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hw : ∀ x ∈ Icc a b, HasDerivAt w (w' x) x) (hw' : ContinuousOn w' (Icc a b))
    (him : ∀ x ∈ Ioo a b, 0 < (w x).im) (ha : (w a).im = 0) (hb : (w b).im = 0)
    (hends : (w a).re * (w b).re < 0)
    (hturn : ∀ x ∈ Icc a b, (starRingEnd ℂ (w x) * w' x).im ≠ 0) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0, (∃! x, x ∈ Icc a b ∧ q (μ • -(w x)⁻¹) = 0) ∧
      ∀ x ∈ Icc a b, q (μ • -(w x)⁻¹) = 0 →
        fderiv ℝ q (μ • -(w x)⁻¹) (μ • (w' x / w x ^ 2)) ≠ 0 := by
  set ℓ := fderiv ℝ q 0
  have hℓ : ∀ z : ℂ, ℓ z = ℓ 1 * z.re + ℓ Complex.I * z.im := fun z => by
    conv_lhs => rw [← Complex.re_add_im z, ← mul_one ((z.re : ℂ))]
    simp only [← Complex.real_smul, map_add, map_smul, smul_eq_mul]
    ring
  obtain ⟨σ, hσ, hσa, hσb, hσz⟩ :=
    exists_sign hab hw hw' him ha hb hends hturn (ℓ 1) (ℓ Complex.I) hq1
  simp only [← hℓ] at hσa hσb hσz
  have hne : ∀ x ∈ Icc a b, w x ≠ 0 := fun x hx h => hturn x hx (by simp [h])
  have hwc : ContinuousOn w (Icc a b) := fun x hx => (hw x hx).continuousAt.continuousWithinAt
  set z : ℝ → ℂ × ℂ := fun x => (-(w x)⁻¹, w' x / w x ^ 2)
  have hzc : ContinuousOn z (Icc a b) :=
    ((hwc.inv₀ hne).neg).prodMk (hw'.div (hwc.pow 2) fun x hx => pow_ne_zero 2 (hne x hx))
  set W : Set (ℝ × ℝ) := {p | p.1 ≠ 0} ∪ {p | 0 < σ * p.2}
  have hW : IsOpen W := (isOpen_ne_fun continuous_fst continuous_const).union
    (isOpen_lt continuous_const (continuous_const.mul continuous_snd))
  have h₁ := eventually_scaled_mem hq hq0 (isCompact_Icc.image_of_continuousOn hzc) hW (by
    rintro _ ⟨x, hx, rfl⟩
    exact (em (ℓ (z x).1 = 0)).elim (fun h => .inr (hσz x hx h)) .inl)
  have h₂ : ∀ p : ℂ, ∀ s : ℝ, 0 < s * ℓ p →
      ∀ᶠ r in 𝓝[≠] (0 : ℝ), 0 < s * (r⁻¹ • q (r • p)) := fun p s hs =>
    (eventually_scaled_mem hq hq0 (isCompact_singleton (x := (p, p)))
      (W := {y : ℝ × ℝ | 0 < s * y.1})
      (isOpen_lt continuous_const (continuous_const.mul continuous_fst))
      (by rintro _ rfl; exact hs)).mono fun r hr => hr (p, p) rfl
  have hcd : ∀ᶠ y in 𝓝 (0 : ℂ), DifferentiableAt ℝ q y :=
    (hq.eventually (by simp)).mono fun y hy => hy.differentiableAt (by simp)
  obtain ⟨C, hC⟩ := ((isCompact_Icc.image_of_continuousOn (hwc.inv₀ hne).neg).isBounded
    |>.subset_closedBall 0)
  have h₃ : ∀ᶠ r in 𝓝[≠] (0 : ℝ), ∀ x ∈ Icc a b, DifferentiableAt ℝ q (r • -(w x)⁻¹) := by
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 hcd
    have ht : Tendsto (fun r : ℝ => ‖r‖ * C) (𝓝[≠] 0) (𝓝 0) := by
      simpa using ((continuous_norm.tendsto (0 : ℝ)).mul_const C).mono_left nhdsWithin_le_nhds
    filter_upwards [ht.eventually (eventually_lt_nhds hρ)] with r hr x hx
    refine hball ?_
    rw [dist_zero_right, norm_smul]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 (hC (mem_image_of_mem _ hx)))
      (norm_nonneg r)).trans_lt hr
  filter_upwards [nhdsGT_le_nhdsNE 0 h₁,
    nhdsGT_le_nhdsNE 0 (h₂ _ (-σ) (by rw [neg_mul, neg_pos]; exact hσa)),
      nhdsGT_le_nhdsNE 0 (h₂ _ σ hσb),
    nhdsGT_le_nhdsNE 0 h₃, self_mem_nhdsWithin] with μ hμ hμa hμb hμd (hμ0 : 0 < μ)
  set F := fun x => σ * (μ⁻¹ • q (μ • -(w x)⁻¹))
  set F' := fun x => σ * fderiv ℝ q (μ • -(w x)⁻¹) (w' x / w x ^ 2)
  have hFd : ∀ x ∈ Icc a b, HasDerivAt F (F' x) x := fun x hx => by
    have hi : HasDerivAt (fun y => μ • -(w y)⁻¹) (μ • (w' x / w x ^ 2)) x :=
      ((((hasDerivAt_inv (hne x hx)).comp x (hw x hx)).neg).const_smul μ).congr_deriv (by
        congr 1; field_simp)
    refine ((((hμd x hx).hasFDerivAt.comp_hasDerivAt x hi).const_smul μ⁻¹).const_mul σ).congr_deriv
      ?_
    rw [map_smul, inv_smul_smul₀ hμ0.ne']
  have hF0 : ∀ x, F x = 0 ↔ q (μ • -(w x)⁻¹) = 0 := fun x => by simp [F, hσ, hμ0.ne']
  have hF' : ∀ x ∈ Icc a b, F x = 0 → 0 < F' x := fun x hx h =>
    (hμ (z x) (mem_image_of_mem z hx)).resolve_left fun h' =>
      h' (show μ⁻¹ • q (μ • -(w x)⁻¹) = 0 by rw [(hF0 x).1 h, smul_zero])
  refine ⟨?_, fun x hx h => ?_⟩
  · simpa only [hF0] using existsUnique_zero_of_hasDerivAt_pos (F' := F') hab.le
      (fun x hx => (hFd x hx).continuousAt.continuousWithinAt)
      (fun x hx _ => hFd x (Ioo_subset_Icc_self hx)) (fun x hx => hF' x (Ioo_subset_Icc_self hx))
      (neg_pos.1 (neg_mul σ _ ▸ hμa)) hμb
  · rw [map_smul, smul_ne_zero_iff]
    exact ⟨hμ0.ne', fun h0 => (hF' x hx ((hF0 x).2 h)).ne' (by simp only [F', h0, mul_zero])⟩

end Canon
