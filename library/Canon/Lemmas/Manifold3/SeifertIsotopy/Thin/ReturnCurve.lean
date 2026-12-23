/-
Curves parallel to a returning arc, with one lowest point above its level.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.ArcChart

/-!
# Curves parallel to a returning arc

An arc of a regular level returns to the edge it starts from and cuts a segment off it on which
the height is below the level. A smooth curve follows the edge down to just before the segment,
crosses parallel to the arc just above the level with a single lowest point, and follows the edge
again. The crossing may be made as steep as wished: below the height at which it leaves the edge
it stays as near that edge as wished in the coordinate along the arc.

## Main results

* `Manifold3.SeifertIsotopy.Thin.exists_valley`: the profile of its height.
* `Manifold3.SeifertIsotopy.Thin.exists_steepReturnCurve`: the curve with a steep crossing.
* `Manifold3.SeifertIsotopy.Thin.exists_returnCurve`: the curve.
* `Manifold3.SeifertIsotopy.Thin.IsArcChart.neg`: coordinates for the opposite height.
-/

open Set Function Filter Topology
open scoped ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

/-- The step from `-1` up to `1` over the interval `(u₁, u₂)`. -/
def edgeStep (u₁ u₂ u : ℝ) : ℝ :=
  2 * Real.smoothTransition ((u - u₁) / (u₂ - u₁)) - 1

/-- The derivative of the smooth transition is positive between its flat parts. -/
theorem deriv_smoothTransition_pos {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < deriv Real.smoothTransition x := by
  have he : ∀ r : ℝ, 0 < r →
      HasDerivAt expNegInvGlue (expNegInvGlue r * ((r ^ 2)⁻¹)) r := fun r hr => by
    have h := ((hasDerivAt_inv hr.ne').fun_neg).exp
    rw [neg_neg] at h
    have hval : expNegInvGlue r = Real.exp (-r⁻¹) := by simp [expNegInvGlue, hr.not_ge]
    rw [hval]
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hr] with s hs
    simp [expNegInvGlue, hs.not_ge]
  have h1 := he x hx.1
  have h2 := (he (1 - x) (sub_pos.2 hx.2)).comp x ((hasDerivAt_id x).const_sub 1)
  have hd := h1.div (h1.add h2) (Real.smoothTransition.pos_denom x).ne'
  have hA : 0 < expNegInvGlue x := expNegInvGlue.pos_of_pos hx.1
  have hB : 0 < expNegInvGlue (1 - x) := expNegInvGlue.pos_of_pos (sub_pos.2 hx.2)
  have hx0 := hx.1
  have hx1 : 0 < 1 - x := sub_pos.2 hx.2
  rw [show deriv Real.smoothTransition x = _ from hd.deriv]
  simp only [comp_apply, Pi.add_apply]
  refine div_pos ?_ (by positivity)
  nlinarith [mul_pos (mul_pos hA hB) (add_pos (inv_pos.2 (pow_pos hx0 2))
    (inv_pos.2 (pow_pos hx1 2)))]

/-- The step is smooth. -/
theorem contDiff_edgeStep (u₁ u₂ : ℝ) : ContDiff ℝ ∞ (edgeStep u₁ u₂) :=
  (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _))).sub contDiff_const

/-- The step is `-1` before the interval. -/
theorem edgeStep_of_le {u₁ u₂ u : ℝ} (h : u₁ < u₂) (hu : u ≤ u₁) : edgeStep u₁ u₂ u = -1 := by
  rw [edgeStep, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
  ring

/-- The step is `1` after the interval. -/
theorem edgeStep_of_ge {u₁ u₂ u : ℝ} (h : u₁ < u₂) (hu : u₂ ≤ u) : edgeStep u₁ u₂ u = 1 := by
  rw [edgeStep, Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))]
  ring

/-- The step stays between `-1` and `1`. -/
theorem edgeStep_mem (u₁ u₂ u : ℝ) : edgeStep u₁ u₂ u ∈ Icc (-1 : ℝ) 1 := by
  constructor <;> simp only [edgeStep] <;>
    linarith [Real.smoothTransition.nonneg ((u - u₁) / (u₂ - u₁)),
      Real.smoothTransition.le_one ((u - u₁) / (u₂ - u₁))]

/-- The step rises over the interval. -/
theorem deriv_edgeStep_pos {u₁ u₂ u : ℝ} (hu : u ∈ Ioo u₁ u₂) :
    0 < deriv (edgeStep u₁ u₂) u := by
  have hpos : 0 < u₂ - u₁ := by linarith [hu.1, hu.2]
  have hx : (u - u₁) / (u₂ - u₁) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by linarith [hu.1]) hpos, (div_lt_one hpos).2 (by linarith [hu.2])⟩
  have h := (((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp u
    (((hasDerivAt_id u).sub_const u₁).div_const (u₂ - u₁))).const_mul (2 : ℝ) |>.sub_const 1
  rw [show deriv (edgeStep u₁ u₂) u = _ from h.deriv]
  exact mul_pos two_pos (mul_pos (deriv_smoothTransition_pos hx) (div_pos one_pos hpos))

/-- The step is injective on the interval. -/
theorem strictMonoOn_edgeStep (u₁ u₂ : ℝ) : StrictMonoOn (edgeStep u₁ u₂) (Icc u₁ u₂) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) (contDiff_edgeStep u₁ u₂).continuous.continuousOn
    fun u hu => deriv_edgeStep_pos (by rwa [interior_Icc] at hu)

/-- A power of the step: it rises over the same interval, the more steeply at its end the higher
the power. -/
def steepStep (N : ℕ) (u₁ u₂ u : ℝ) : ℝ :=
  2 * ((edgeStep u₁ u₂ u + 1) / 2) ^ (N + 1) - 1

/-- The steep step is smooth. -/
theorem contDiff_steepStep (N : ℕ) (u₁ u₂ : ℝ) : ContDiff ℝ ∞ (steepStep N u₁ u₂) :=
  (contDiff_const.mul ((((contDiff_edgeStep u₁ u₂).add contDiff_const).div_const _).pow _)).sub
    contDiff_const

/-- The steep step is `-1` before the interval. -/
theorem steepStep_of_le (N : ℕ) {u₁ u₂ u : ℝ} (h : u₁ < u₂) (hu : u ≤ u₁) :
    steepStep N u₁ u₂ u = -1 := by
  simp [steepStep, edgeStep_of_le h hu]

/-- The steep step is `1` after the interval. -/
theorem steepStep_of_ge (N : ℕ) {u₁ u₂ u : ℝ} (h : u₁ < u₂) (hu : u₂ ≤ u) :
    steepStep N u₁ u₂ u = 1 := by
  norm_num [steepStep, edgeStep_of_ge h hu]

/-- The steep step stays between `-1` and `1`. -/
theorem steepStep_mem (N : ℕ) (u₁ u₂ u : ℝ) : steepStep N u₁ u₂ u ∈ Icc (-1 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := edgeStep_mem u₁ u₂ u
  have h3 := pow_nonneg (show 0 ≤ (edgeStep u₁ u₂ u + 1) / 2 by linarith) (N + 1)
  have h4 := pow_le_one₀ (n := N + 1) (show 0 ≤ (edgeStep u₁ u₂ u + 1) / 2 by linarith)
    (by linarith)
  constructor <;> simp only [steepStep] <;> linarith

/-- The steep step rises over the interval. -/
theorem deriv_steepStep_pos (N : ℕ) {u₁ u₂ u : ℝ} (hu : u ∈ Ioo u₁ u₂) :
    0 < deriv (steepStep N u₁ u₂) u := by
  have h12 : u₁ < u₂ := hu.1.trans hu.2
  have hpos : 0 < (edgeStep u₁ u₂ u + 1) / 2 := by
    have := strictMonoOn_edgeStep u₁ u₂ (left_mem_Icc.2 h12.le) (Ioo_subset_Icc_self hu) hu.1
    rw [edgeStep_of_le h12 le_rfl] at this
    linarith
  have h := (((((contDiff_edgeStep u₁ u₂).differentiable (by simp) u).hasDerivAt.add_const
    1).div_const 2).pow (N + 1)).const_mul (2 : ℝ) |>.sub_const 1
  rw [show deriv (steepStep N u₁ u₂) u = _ from h.deriv]
  have := deriv_edgeStep_pos hu
  simp only [Nat.add_sub_cancel]
  positivity

/-- The steep step is injective on the interval. -/
theorem strictMonoOn_steepStep (N : ℕ) (u₁ u₂ : ℝ) :
    StrictMonoOn (steepStep N u₁ u₂) (Icc u₁ u₂) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) (contDiff_steepStep N u₁ u₂).continuous.continuousOn
    fun u hu => deriv_steepStep_pos N (by rwa [interior_Icc] at hu)

/-- A high power keeps the step near `-1` up to a given point before the end. -/
theorem exists_steepStep_le {u₁ u₂ a : ℝ} (ha : a ∈ Ioo u₁ u₂) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ N : ℕ, ∀ u ∈ Icc u₁ a, steepStep N u₁ u₂ u ≤ -1 + ζ := by
  have h12 : u₁ < u₂ := ha.1.trans ha.2
  set b := (edgeStep u₁ u₂ a + 1) / 2
  have hb : b < 1 := by
    have := strictMonoOn_edgeStep u₁ u₂ (Ioo_subset_Icc_self ha) (right_mem_Icc.2 h12.le) ha.2
    rw [edgeStep_of_ge h12 le_rfl] at this
    simp only [b]
    linarith
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hζ) hb
  refine ⟨N, fun u hu => ?_⟩
  have h0 : 0 ≤ b := by simp only [b]; linarith [(edgeStep_mem u₁ u₂ a).1]
  have hle := (strictMonoOn_steepStep N u₁ u₂).monotoneOn
    ⟨hu.1, hu.2.trans ha.2.le⟩ (Ioo_subset_Icc_self ha) hu.2
  have h1 : b ^ (N + 1) ≤ b ^ N := pow_le_pow_of_le_one h0 hb.le N.le_succ
  have h2 : steepStep N u₁ u₂ a = 2 * b ^ (N + 1) - 1 := rfl
  linarith

/-- **A valley between two monotone ends.** -/
theorem exists_valley {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {u₁ p q u₂ : ℝ} (h₁ : u₁ < p) (hpq : p < q)
    (h₂ : q < u₂) (hdown : ∀ u ∈ Icc u₁ p, deriv f u < 0) (hup : ∀ u ∈ Icc q u₂, 0 < deriv f u)
    (hp : 0 < f p) (hq : 0 < f q) :
    ∃ (τ : ℝ → ℝ) (m : ℝ), ContDiff ℝ ∞ τ ∧ m ∈ Ioo u₁ u₂ ∧
      (∀ u, u ≤ u₁ ∨ u₂ ≤ u → τ u = f u) ∧ (∀ u ∈ Ico u₁ m, deriv τ u < 0) ∧
      (∀ u ∈ Ioc m u₂, 0 < deriv τ u) ∧
      ∀ u ∈ Icc u₁ u₂, 0 < τ u ∧ τ u ≤ max (f u₁) (f u₂) := by
  set l := u₂ - u₁
  set κ := min (f p) (f q) / (2 * (1 + l ^ 2))
  have hκ : 0 < κ := div_pos (lt_min hp hq) (by positivity)
  set m := (p + q) / 2
  set P : ℝ → ℝ := fun u => κ * (1 + (u - m) ^ 2)
  have hP : ∀ u ∈ Icc u₁ u₂, P u < f p ∧ P u < f q := by
    intro u hu
    have h1 : (u - m) ^ 2 ≤ l ^ 2 := by
      apply sq_le_sq'
      · simp only [m, l]; linarith [hu.1]
      · simp only [m, l]; linarith [hu.2]
    have h3 : P u ≤ min (f p) (f q) / 2 := by
      calc P u ≤ κ * (1 + l ^ 2) := mul_le_mul_of_nonneg_left (by linarith) hκ.le
        _ = min (f p) (f q) / 2 := by simp only [κ]; field_simp
    have := lt_min hp hq
    exact ⟨by linarith [min_le_left (f p) (f q)], by linarith [min_le_right (f p) (f q)]⟩
  set χ₁ : ℝ → ℝ := fun u => Real.smoothTransition ((p - u) / (p - u₁))
  set χ₂ : ℝ → ℝ := fun u => Real.smoothTransition ((u - q) / (u₂ - q))
  set τ : ℝ → ℝ := fun u => P u + (χ₁ u + χ₂ u) * (f u - P u)
  have hPs : ContDiff ℝ ∞ P :=
    contDiff_const.mul (contDiff_const.add ((contDiff_id.sub contDiff_const).pow 2))
  have hs₁ : ContDiff ℝ ∞ χ₁ := Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub contDiff_id).div_const _)
  have hs₂ : ContDiff ℝ ∞ χ₂ := Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)
  have hτ : ContDiff ℝ ∞ τ := hPs.add ((hs₁.add hs₂).mul (hf.sub hPs))
  have hz₁ : ∀ u, p ≤ u → χ₁ u = 0 := fun u hu => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hz₂ : ∀ u, u ≤ q → χ₂ u = 0 := fun u hu => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have ho₁ : ∀ u, u ≤ u₁ → χ₁ u = 1 := fun u hu => Real.smoothTransition.one_of_one_le
    ((one_le_div (by linarith)).2 (by linarith))
  have ho₂ : ∀ u, u₂ ≤ u → χ₂ u = 1 := fun u hu => Real.smoothTransition.one_of_one_le
    ((one_le_div (by linarith)).2 (by linarith))
  have hout : ∀ u, u ≤ u₁ ∨ u₂ ≤ u → τ u = f u := by
    rintro u (hu | hu)
    · simp [τ, ho₁ u hu, hz₂ u (by linarith)]
    · simp [τ, ho₂ u hu, hz₁ u (by linarith)]
  have hderiv : ∀ u, deriv τ u = (1 - χ₁ u - χ₂ u) * (κ * (2 * (u - m))) +
      (χ₁ u + χ₂ u) * deriv f u + (deriv χ₁ u + deriv χ₂ u) * (f u - P u) := by
    intro u
    have hdP : HasDerivAt P (κ * (2 * (u - m))) u := by
      have h := ((((hasDerivAt_id u).sub_const m).pow 2).const_add 1).const_mul κ
      refine h.congr_deriv ?_
      simp
    have hdf := (hf.differentiable (by simp) u).hasDerivAt
    have hd₁ := (hs₁.differentiable (by simp) u).hasDerivAt
    have hd₂ := (hs₂.differentiable (by simp) u).hasDerivAt
    rw [show deriv τ u = _ from (hdP.add ((hd₁.add hd₂).mul (hdf.sub hdP))).deriv]
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hmono₁ : ∀ u, deriv χ₁ u ≤ 0 := fun u => Antitone.deriv_nonpos (fun x y hxy =>
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by linarith)))
  have hmono₂ : ∀ u, 0 ≤ deriv χ₂ u := fun u => Monotone.deriv_nonneg (fun x y hxy =>
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by linarith)))
  have hd₁0 : ∀ u, p < u → deriv χ₁ u = 0 := fun u hu => by
    rw [Filter.EventuallyEq.deriv_eq (eventually_of_mem (Ioi_mem_nhds hu) fun r hr => hz₁ r hr.le : χ₁ =ᶠ[𝓝 u] fun _ => 0
      ), deriv_const]
  have hd₂0 : ∀ u, u < q → deriv χ₂ u = 0 := fun u hu => by
    rw [Filter.EventuallyEq.deriv_eq (eventually_of_mem (Iio_mem_nhds hu) fun r hr => hz₂ r hr.le : χ₂ =ᶠ[𝓝 u] fun _ => 0
      ), deriv_const]
  have hfp : ∀ u ∈ Icc u₁ p, f p ≤ f u := fun u hu =>
    (strictAntiOn_of_deriv_neg (convex_Icc u₁ p) hf.continuous.continuousOn fun r hr =>
      hdown r (interior_subset hr)).antitoneOn hu (right_mem_Icc.2 h₁.le) hu.2
  have hfq : ∀ u ∈ Icc q u₂, f q ≤ f u := fun u hu =>
    (strictMonoOn_of_deriv_pos (convex_Icc q u₂) hf.continuous.continuousOn fun r hr =>
      hup r (interior_subset hr)).monotoneOn (left_mem_Icc.2 h₂.le) hu hu.1
  have hm : p < m ∧ m < q := ⟨by simp only [m]; linarith, by simp only [m]; linarith⟩
  have hχ : ∀ u, χ₁ u ∈ Icc (0 : ℝ) 1 ∧ χ₂ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
      Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hneg : ∀ u ∈ Ico u₁ m, deriv τ u < 0 := by
    intro u hu
    rw [hderiv, hz₂ u (by linarith [hu.2]), hd₂0 u (by linarith [hu.2]), add_zero, add_zero,
      sub_zero]
    have hP' : κ * (2 * (u - m)) < 0 := mul_neg_of_pos_of_neg hκ (by linarith [hu.2])
    rcases le_or_gt u p with hup' | hup'
    · have h3 : deriv χ₁ u * (f u - P u) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (hmono₁ u)
        (by linarith [hfp u ⟨hu.1, hup'⟩, (hP u ⟨hu.1, by linarith⟩).1])
      have h4 := hdown u ⟨hu.1, hup'⟩
      rcases (hχ u).1.1.eq_or_lt with h0 | h0
      · rw [← h0]; linarith
      · linarith [mul_neg_of_pos_of_neg h0 h4,
          mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hχ u).1.2) hP'.le]
    · rw [hz₁ u hup'.le, hd₁0 u hup']
      simpa using hP'
  have hpos : ∀ u ∈ Ioc m u₂, 0 < deriv τ u := by
    intro u hu
    rw [hderiv, hz₁ u (by linarith [hu.1]), hd₁0 u (by linarith [hu.1]), zero_add, zero_add,
      sub_zero]
    have hP' : 0 < κ * (2 * (u - m)) := mul_pos hκ (by linarith [hu.1])
    rcases le_or_gt q u with hup' | hup'
    · have h3 : 0 ≤ deriv χ₂ u * (f u - P u) := mul_nonneg (hmono₂ u)
        (by linarith [hfq u ⟨hup', hu.2⟩, (hP u ⟨by linarith, hu.2⟩).2])
      have h4 := hup u ⟨hup', hu.2⟩
      rcases (hχ u).2.1.eq_or_lt with h0 | h0
      · rw [← h0]; linarith
      · linarith [mul_pos h0 h4, mul_nonneg (sub_nonneg.2 (hχ u).2.2) hP'.le]
    · rw [hz₂ u hup'.le, hd₂0 u hup']
      simpa using hP'
  have hanti : AntitoneOn τ (Icc u₁ m) :=
    (strictAntiOn_of_deriv_neg (convex_Icc _ _) hτ.continuous.continuousOn fun r hr =>
      hneg r (by rw [interior_Icc] at hr; exact Ioo_subset_Ico_self hr)).antitoneOn
  have hmon : MonotoneOn τ (Icc m u₂) :=
    (strictMonoOn_of_deriv_pos (convex_Icc _ _) hτ.continuous.continuousOn fun r hr =>
      hpos r (by rw [interior_Icc] at hr; exact Ioo_subset_Ioc_self hr)).monotoneOn
  have hτm : τ m = κ := by simp [τ, P, hz₁ m hm.1.le, hz₂ m hm.2.le]
  refine ⟨τ, m, hτ, ⟨by linarith, by linarith⟩, hout, hneg, hpos, fun u hu => ?_⟩
  rcases le_total u m with hum | hum
  · have h1 := hanti ⟨hu.1, hum⟩ (right_mem_Icc.2 (by linarith)) hum
    have h2 := hanti (left_mem_Icc.2 (by linarith)) ⟨hu.1, hum⟩ hu.1
    rw [hout u₁ (Or.inl le_rfl)] at h2
    exact ⟨by linarith, h2.trans (le_max_left _ _)⟩
  · have h1 := hmon (left_mem_Icc.2 (by linarith)) ⟨hum, hu.2⟩ hum
    have h2 := hmon ⟨hum, hu.2⟩ (right_mem_Icc.2 (by linarith)) hu.2
    rw [hout u₂ (Or.inr le_rfl)] at h2
    exact ⟨by linarith, h2.trans (le_max_right _ _)⟩

variable {g : ℝ × ℝ → ℝ} {t δ : ℝ} {C : ℝ × ℝ → ℝ × ℝ}

/-- Coordinates for the opposite height. -/
theorem IsArcChart.neg (h : IsArcChart g t C δ) :
    IsArcChart (fun z => -g z) (-t) (fun q => C (q.1, -q.2)) δ where
  pos := h.pos
  smooth := h.smooth.comp (contDiff_fst.prodMk contDiff_snd.neg)
  height y hy τ hτ := by
    rw [h.height y hy (-τ) (by rwa [abs_neg])]
    ring
  start := by simpa using h.start
  finish := by simpa using h.finish
  fst_end y τ hy := by simpa using h.fst_end y (-τ) hy
  inside y hy τ := h.inside y hy (-τ)
  immersed y hy τ hτ := by
    have hd := (h.smooth.differentiable (by simp) (y, -τ)).hasFDerivAt.comp (y, τ)
      ((hasFDerivAt_fst (𝕜 := ℝ)).prodMk ((hasFDerivAt_snd (𝕜 := ℝ) (p := (y, τ))).neg))
    rw [show fderiv ℝ (fun q : ℝ × ℝ => C (q.1, -q.2)) (y, τ) = _ from hd.fderiv]
    refine (h.immersed y hy (-τ) (by rwa [abs_neg])).comp fun v w hvw => ?_
    simpa [Prod.ext_iff] using hvw
  injOn y hy r hr τ σ hτ hσ k he := by
    obtain ⟨h1, h2, h3⟩ := h.injOn y hy r hr (-τ) (-σ) (by rwa [abs_neg]) (by rwa [abs_neg]) k he
    exact ⟨h1, neg_inj.1 h2, h3⟩

/-- **A steep curve parallel to a returning arc with one lowest point above it.** It leaves the
edge at the start at a height below that at which it comes back, and while it is not above that
height its coordinate along the arc is within `ζ` of that of the start. -/
theorem exists_steepReturnCurve {ζ : ℝ} (hζ : 0 < ζ) (hg : ContDiff ℝ ∞ g) (hC : IsArcChart g t C δ) {e lam μ : ℝ}
    (hlam : lam ≠ 0) {a b ρ : ℝ} (hab : a < b) (hρ : 0 < ρ) (ha : C (-1, 0) = (e, lam * a + μ))
    (hb : C (1, 0) = (e, lam * b + μ))
    (hda : deriv (fun u => g (e, lam * u + μ)) a < 0)
    (hdb : 0 < deriv (fun u => g (e, lam * u + μ)) b) :
    ∃ (c : ℝ → ℝ × ℝ) (u₁ u₂ η m : ℝ), a - ρ < u₁ ∧ u₁ < a ∧ b < u₂ ∧ u₂ < b + ρ ∧ 0 < η ∧
      m ∈ Ioo u₁ u₂ ∧ ContDiff ℝ ∞ c ∧
      (∀ u ∈ Ioo (u₁ - η) (u₂ + η), u ∉ Ioo u₁ u₂ → c u = (e, lam * u + μ)) ∧
      (∀ u ∈ Ioo u₁ u₂, |(c u).1| < 1) ∧ (∀ u ∈ Ioo (u₁ - η) (u₂ + η), deriv c u ≠ 0) ∧
      (∀ u ∈ Ioo u₁ u₂, ∀ r ∈ Ioo u₁ u₂, ∀ k : ℤ, c u = c r + (0, (k : ℝ)) → u = r) ∧
      (∀ u ∈ Icc u₁ u₂, g (c u) ∈ Ioc t (t + ρ)) ∧
      (∀ u ∈ Ico u₁ m, deriv (fun r => g (c r)) u < 0) ∧
      (∀ u ∈ Ioc m u₂, 0 < deriv (fun r => g (c r)) u) ∧
      ∃ (y τ : ℝ → ℝ) (a₁ : ℝ), ContDiff ℝ ∞ y ∧ ContDiff ℝ ∞ τ ∧ a₁ ∈ Ioo m u₂ ∧
        (∀ u, c u = C (y u, τ u)) ∧ StrictMonoOn y (Icc u₁ u₂) ∧ (∀ u ≤ u₁, y u = -1) ∧
        (∀ u, u₂ ≤ u → y u = 1) ∧ (∀ u ∈ Ioo u₁ u₂, 0 < deriv y u) ∧
        (∀ u ∈ Ioo (u₁ - η) (u₂ + η), |τ u| ≤ δ) ∧
        (∀ u ∈ Icc u₁ u₂, 0 < τ u ∧ τ u ≤ δ ∧ g (c u) = t + τ u) ∧ τ a₁ = τ u₁ ∧
        ∀ u ∈ Icc u₁ a₁, y u ≤ -1 + ζ := by
  set L : ℝ → ℝ × ℝ := fun u => (e, lam * u + μ)
  set f : ℝ → ℝ := fun u => g (L u) - t
  have hLs : ContDiff ℝ ∞ L := contDiff_const.prodMk ((contDiff_const.mul contDiff_id).add contDiff_const)
  have hfs : ContDiff ℝ ∞ f := (hg.comp hLs).sub contDiff_const
  have hδ := hC.pos
  have hfd : ∀ u, deriv f u = deriv (fun u => g (e, lam * u + μ)) u := fun u =>
    deriv_sub_const (f := fun u => g (L u)) t
  -- near its ends the edge is a coordinate line
  have hend : ∀ (y x : ℝ), (y = -1 ∨ y = 1) → C (y, 0) = L x → deriv f x ≠ 0 →
      ∀ᶠ u in 𝓝 x, C (y, f u) = L u ∧ |f u| < min δ ρ := by
    intro y x hy hx hdx
    have hy' : y ∈ Icc (-1 : ℝ) 1 := by rcases hy with rfl | rfl <;> simp
    have hfx : f x = 0 := by
      simp only [f, ← hx, hC.height y hy' 0 (by simpa using hδ.le)]
      ring
    obtain ⟨V, hV, hVi⟩ : ∃ V ∈ 𝓝 x, InjOn f V := by
      have hs := (hfs.contDiffAt (x := x)).hasStrictFDerivAt (by simp)
      have hs' : HasStrictFDerivAt f
          ((ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hdx)) : ℝ →L[ℝ] ℝ) x := by
        refine hs.congr_fderiv (ContinuousLinearMap.ext_ring ?_)
        simp
      exact ⟨_, (hs'.toOpenPartialHomeomorph f).open_source.mem_nhds
        hs'.mem_toOpenPartialHomeomorph_source, by
          simpa using (hs'.toOpenPartialHomeomorph f).injOn⟩
    have hpre : Continuous fun u => ((C (y, f u)).2 - μ) / lam :=
      (((hC.smooth.continuous.comp (continuous_const.prodMk hfs.continuous)).snd).sub
        continuous_const).div_const _
    have hpx : ((C (y, f x)).2 - μ) / lam = x := by
      rw [hfx, hx]
      simp only [L]
      field_simp
      ring
    filter_upwards [hfs.continuous.abs.continuousAt.eventually
      (gt_mem_nhds (show |f x| < min δ ρ by simpa [hfx] using lt_min hδ hρ)), hV,
      hpre.continuousAt.preimage_mem_nhds (show V ∈ 𝓝 _ by rwa [hpx])] with u hu huV hpV
    refine ⟨?_, hu⟩
    set r := ((C (y, f u)).2 - μ) / lam
    have hCr : C (y, f u) = L r := by
      refine Prod.ext ?_ ?_
      · rw [hC.fst_end y (f u) hy, hx]
      · simp only [L, r]
        field_simp
        ring
    have hfr : f r = f u := by
      have := hC.height y hy' (f u) (hu.le.trans (min_le_left _ _))
      rw [hCr] at this
      simp only [f] at *
      linarith
    exact hCr.trans (congrArg L (hVi hpV huV hfr))
  have hfc : Continuous (deriv f) := hfs.continuous_deriv (by simp)
  obtain ⟨εa, hεa, hA⟩ := Metric.eventually_nhds_iff.1
    ((hend (-1) a (Or.inl rfl) ha (by rw [hfd]; exact hda.ne)).and
      (hfc.continuousAt.eventually (gt_mem_nhds (show deriv f a < 0 by rw [hfd]; exact hda))))
  obtain ⟨εb, hεb, hB⟩ := Metric.eventually_nhds_iff.1
    ((hend 1 b (Or.inr rfl) hb (by rw [hfd]; exact hdb.ne')).and
      (hfc.continuousAt.eventually (lt_mem_nhds (show 0 < deriv f b by rw [hfd]; exact hdb))))
  set σ := min (min εa εb) ρ / 4
  have hσ : 0 < σ := div_pos (lt_min (lt_min hεa hεb) hρ) (by norm_num)
  have hσa : 4 * σ ≤ εa := by simp only [σ]; linarith [min_le_left (min εa εb) ρ, min_le_left εa εb]
  have hσb : 4 * σ ≤ εb := by simp only [σ]; linarith [min_le_left (min εa εb) ρ, min_le_right εa εb]
  have hσρ : 4 * σ ≤ ρ := by simp only [σ]; linarith [min_le_right (min εa εb) ρ]
  have hA' : ∀ u, |u - a| ≤ 3 * σ → C (-1, f u) = L u ∧ |f u| < min δ ρ ∧ deriv f u < 0 :=
    fun u hu => by
      obtain ⟨⟨h1, h2⟩, h3⟩ := hA (show dist u a < εa by rw [Real.dist_eq]; linarith)
      exact ⟨h1, h2, h3⟩
  have hB' : ∀ u, |u - b| ≤ 3 * σ → C (1, f u) = L u ∧ |f u| < min δ ρ ∧ 0 < deriv f u :=
    fun u hu => by
      obtain ⟨⟨h1, h2⟩, h3⟩ := hB (show dist u b < εb by rw [Real.dist_eq]; linarith)
      exact ⟨h1, h2, h3⟩
  have hfa : f a = 0 := by
    simp only [f, show L a = C (-1, 0) from ha.symm, hC.height (-1) (by simp) 0 (by simpa using hδ.le)]
    ring
  have hfb : f b = 0 := by
    simp only [f, show L b = C (1, 0) from hb.symm, hC.height 1 (by simp) 0 (by simpa using hδ.le)]
    ring
  have hfq : 0 < f (b + σ) := by
    have := (strictMonoOn_of_deriv_pos (convex_Icc b (b + σ)) hfs.continuous.continuousOn
      fun r hr => (hB' r (by
        rw [interior_Icc] at hr; rw [abs_le]; constructor <;> linarith [hr.1, hr.2])).2.2)
      (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith)) (by linarith)
    linarith
  -- the start so near the segment that it is lower than the return
  obtain ⟨ε, hε, hlo⟩ := Metric.eventually_nhds_iff.1
    (hfs.continuous.continuousAt.eventually (gt_mem_nhds (show f a < f (b + σ) by rwa [hfa])))
  set σ' := min σ (ε / 3)
  have hσ' : 0 < σ' := lt_min hσ (by linarith)
  have hσ'σ : σ' ≤ σ := min_le_left _ _
  have hlow : f (a - 2 * σ') < f (b + σ) := hlo (by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [show σ' ≤ ε / 3 from min_le_right _ _])
  have hfp : 0 < f (a - σ') := by
    have := (strictAntiOn_of_deriv_neg (convex_Icc (a - σ') a) hfs.continuous.continuousOn
      fun r hr => (hA' r (by
        rw [interior_Icc] at hr; rw [abs_le]; constructor <;> linarith [hr.1, hr.2])).2.2)
      (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith)) (by linarith)
    linarith
  obtain ⟨τ, m, hτ, hm, hout, hneg, hpos, hrange⟩ := exists_valley hfs (u₁ := a - 2 * σ')
    (p := a - σ') (q := b + σ) (u₂ := b + 2 * σ) (by linarith) (by linarith) (by linarith)
    (fun u hu => (hA' u (by rw [abs_le]; constructor <;> linarith [hu.1, hu.2])).2.2)
    (fun u hu => (hB' u (by rw [abs_le]; constructor <;> linarith [hu.1, hu.2])).2.2) hfp hfq
  set u₁ := a - 2 * σ'
  set u₂ := b + 2 * σ
  have h12 : u₁ < u₂ := by simp only [u₁, u₂]; linarith
  have hτu₁ : τ u₁ = f u₁ := hout u₁ (Or.inl le_rfl)
  have hτu₂ : τ u₂ = f u₂ := hout u₂ (Or.inr le_rfl)
  obtain ⟨a₁, ha₁, hτa₁⟩ : ∃ a₁ ∈ Ioo m u₂, τ a₁ = τ u₁ := by
    refine intermediate_value_Ioo hm.2.le hτ.continuous.continuousOn ⟨?_, ?_⟩
    · exact strictAntiOn_of_deriv_neg (convex_Icc u₁ m) hτ.continuous.continuousOn (fun r hr =>
        hneg r (by rw [interior_Icc] at hr; exact Ioo_subset_Ico_self hr))
        (left_mem_Icc.2 hm.1.le) (right_mem_Icc.2 hm.1.le) hm.1
    · rw [hτu₁, hτu₂]
      refine hlow.trans (strictMonoOn_of_deriv_pos (convex_Icc (b + σ) u₂)
        hfs.continuous.continuousOn (fun r hr => (hB' r (by
          simp only [interior_Icc, u₂] at hr; rw [abs_le]
          constructor <;> linarith [hr.1, hr.2])).2.2)
        (left_mem_Icc.2 (by simp only [u₂]; linarith)) (right_mem_Icc.2 (by simp only [u₂]; linarith))
        (by simp only [u₂]; linarith))
  obtain ⟨N, hN⟩ := exists_steepStep_le (u₁ := u₁) (u₂ := u₂) ⟨hm.1.trans ha₁.1, ha₁.2⟩ hζ
  set y : ℝ → ℝ := steepStep N u₁ u₂
  set c : ℝ → ℝ × ℝ := fun u => C (y u, τ u)
  have hcs : ContDiff ℝ ∞ c := hC.smooth.comp ((contDiff_steepStep N u₁ u₂).prodMk hτ)
  have hτb : ∀ u ∈ Ioo (u₁ - σ) (u₂ + σ), |τ u| < min δ ρ := by
    intro u hu
    rcases le_or_gt u u₁ with h1 | h1
    · rw [hout u (Or.inl h1)]
      exact (hA' u (by simp only [u₁] at *; rw [abs_le]; constructor <;> linarith [hu.1])).2.1
    rcases le_or_gt u₂ u with h2 | h2
    · rw [hout u (Or.inr h2)]
      exact (hB' u (by simp only [u₂] at *; rw [abs_le]; constructor <;> linarith [hu.2])).2.1
    · obtain ⟨hp, hle⟩ := hrange u ⟨h1.le, h2.le⟩
      rw [abs_of_pos hp]
      refine hle.trans_lt (max_lt (lt_of_abs_lt (hA' u₁ ?_).2.1) (lt_of_abs_lt (hB' u₂ ?_).2.1))
      · simp only [u₁]; rw [abs_le]; constructor <;> linarith
      · simp only [u₂]; rw [abs_le]; constructor <;> linarith
  have hτδ : ∀ u ∈ Ioo (u₁ - σ) (u₂ + σ), |τ u| ≤ δ := fun u hu =>
    (hτb u hu).le.trans (min_le_left _ _)
  have hgc : ∀ u ∈ Ioo (u₁ - σ) (u₂ + σ), g (c u) = t + τ u := fun u hu =>
    hC.height _ (steepStep_mem N u₁ u₂ u) _ (hτδ u hu)
  have hgd : ∀ u ∈ Ioo (u₁ - σ) (u₂ + σ), deriv (fun r => g (c r)) u = deriv τ u := by
    intro u hu
    rw [Filter.EventuallyEq.deriv_eq (eventually_of_mem (Ioo_mem_nhds hu.1 hu.2) hgc : (fun r => g (c r)) =ᶠ[𝓝 u] fun r => t + τ r
      ), deriv_const_add]
  have hsub : ∀ u ∈ Icc u₁ u₂, u ∈ Ioo (u₁ - σ) (u₂ + σ) := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  refine ⟨c, u₁, u₂, σ, m, by simp only [u₁]; linarith, by simp only [u₁]; linarith,
    by simp only [u₂]; linarith, by simp only [u₂]; linarith, hσ, hm, hcs, fun u hu hu' => ?_,
    fun u hu => ?_, fun u hu hd => ?_, fun u hu r hr k he => ?_, fun u hu => ?_,
    fun u hu => by rw [hgd u (hsub u ⟨hu.1, hu.2.le.trans hm.2.le⟩)]; exact hneg u hu,
    fun u hu => by rw [hgd u (hsub u ⟨hm.1.le.trans hu.1.le, hu.2⟩)]; exact hpos u hu,
    y, τ, a₁, contDiff_steepStep N u₁ u₂, hτ, ha₁, fun _ => rfl, strictMonoOn_steepStep N u₁ u₂,
    fun _ h => steepStep_of_le N h12 h, fun _ h => steepStep_of_ge N h12 h,
    fun _ hu => deriv_steepStep_pos N hu, hτδ,
    fun u hu => ⟨(hrange u hu).1, (le_abs_self _).trans (hτδ u (hsub u hu)), hgc u (hsub u hu)⟩,
    hτa₁, hN⟩
  · rcases le_or_gt u u₁ with h1 | h1
    · simp only [c, y, steepStep_of_le N h12 h1, hout u (Or.inl h1)]
      exact (hA' u (by simp only [u₁] at *; rw [abs_le]; constructor <;> linarith [hu.1])).1
    · have h2 : u₂ ≤ u := not_lt.1 fun h2 => hu' ⟨h1, h2⟩
      simp only [c, y, steepStep_of_ge N h12 h2, hout u (Or.inr h2)]
      exact (hB' u (by simp only [u₂] at *; rw [abs_le]; constructor <;> linarith [hu.2])).1
  · refine hC.inside _ ⟨?_, ?_⟩ _
    · rw [← steepStep_of_le N h12 le_rfl]
      exact strictMonoOn_steepStep N u₁ u₂ (left_mem_Icc.2 h12.le) (Ioo_subset_Icc_self hu) hu.1
    · rw [← steepStep_of_ge N h12 le_rfl]
      exact strictMonoOn_steepStep N u₁ u₂ (Ioo_subset_Icc_self hu) (right_mem_Icc.2 h12.le) hu.2
  · have hdy := ((contDiff_steepStep N u₁ u₂).differentiable (by simp) u).hasDerivAt
    have hdτ := (hτ.differentiable (by simp) u).hasDerivAt
    have h := (hC.smooth.differentiable (by simp) (y u, τ u)).hasFDerivAt.comp_hasDerivAt u
      (hdy.prodMk hdτ)
    rw [show deriv c u = _ from h.deriv] at hd
    have h0 := hC.immersed _ (steepStep_mem N u₁ u₂ u) _ (hτδ u hu) (hd.trans (map_zero _).symm)
    simp only [Prod.mk_eq_zero] at h0
    by_cases hin : u ∈ Ioo u₁ u₂
    · exact (deriv_steepStep_pos N hin).ne' h0.1
    rcases le_or_gt u u₁ with h1 | h1
    · rcases h1.eq_or_lt with rfl | h1
      · exact (hneg _ ⟨le_rfl, hm.1⟩).ne h0.2
      · rw [Filter.EventuallyEq.deriv_eq (eventually_of_mem (Iio_mem_nhds h1) fun r hr => hout r (Or.inl hr.le) :
          τ =ᶠ[𝓝 u] f)] at h0
        exact (hA' u (by simp only [u₁] at *; rw [abs_le]; constructor <;> linarith [hu.1])).2.2.ne h0.2
    · rcases (not_lt.1 fun h2 => hin ⟨h1, h2⟩ : u₂ ≤ u).eq_or_lt with rfl | h2
      · exact (hpos _ ⟨hm.2, le_rfl⟩).ne' h0.2
      · rw [Filter.EventuallyEq.deriv_eq (eventually_of_mem (Ioi_mem_nhds h2) fun r hr => hout r (Or.inr hr.le) :
          τ =ᶠ[𝓝 u] f)] at h0
        exact (hB' u (by simp only [u₂] at *; rw [abs_le]; constructor <;> linarith [hu.2])).2.2.ne' h0.2
  · exact (strictMonoOn_steepStep N u₁ u₂).injOn (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self hr)
      (hC.injOn _ (steepStep_mem _ _ _ _) _ (steepStep_mem _ _ _ _) _ _
        (hτδ u (hsub u (Ioo_subset_Icc_self hu))) (hτδ r (hsub r (Ioo_subset_Icc_self hr))) k he).1
  · rw [hgc u (hsub u hu)]
    exact ⟨by linarith [(hrange u hu).1],
      by linarith [lt_of_abs_lt (hτb u (hsub u hu)), min_le_right δ ρ]⟩

/-- **A curve parallel to a returning arc with one lowest point above it.** -/
theorem exists_returnCurve (hg : ContDiff ℝ ∞ g) (hC : IsArcChart g t C δ) {e lam μ : ℝ}
    (hlam : lam ≠ 0) {a b ρ : ℝ} (hab : a < b) (hρ : 0 < ρ) (ha : C (-1, 0) = (e, lam * a + μ))
    (hb : C (1, 0) = (e, lam * b + μ))
    (hda : deriv (fun u => g (e, lam * u + μ)) a < 0)
    (hdb : 0 < deriv (fun u => g (e, lam * u + μ)) b) :
    ∃ (c : ℝ → ℝ × ℝ) (u₁ u₂ η m : ℝ), a - ρ < u₁ ∧ u₁ < a ∧ b < u₂ ∧ u₂ < b + ρ ∧ 0 < η ∧
      m ∈ Ioo u₁ u₂ ∧ ContDiff ℝ ∞ c ∧
      (∀ u ∈ Ioo (u₁ - η) (u₂ + η), u ∉ Ioo u₁ u₂ → c u = (e, lam * u + μ)) ∧
      (∀ u ∈ Ioo u₁ u₂, |(c u).1| < 1) ∧ (∀ u ∈ Ioo (u₁ - η) (u₂ + η), deriv c u ≠ 0) ∧
      (∀ u ∈ Ioo u₁ u₂, ∀ r ∈ Ioo u₁ u₂, ∀ k : ℤ, c u = c r + (0, (k : ℝ)) → u = r) ∧
      (∀ u ∈ Icc u₁ u₂, g (c u) ∈ Ioc t (t + ρ)) ∧
      (∀ u ∈ Ico u₁ m, deriv (fun r => g (c r)) u < 0) ∧
      ∀ u ∈ Ioc m u₂, 0 < deriv (fun r => g (c r)) u := by
  obtain ⟨c, u₁, u₂, η, m, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, -⟩ :=
    exists_steepReturnCurve one_pos hg hC hlam hab hρ ha hb hda hdb
  exact ⟨c, u₁, u₂, η, m, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

end Manifold3.SeifertIsotopy.Thin
