import Canon.Other.Proofs.Lemmas.Analysis.IncreasingThrough
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.GapProfile
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Charts of the children of a straight cap

Between consecutive levels of a straight angle, and between the last and the ends, the gauge of the
angle is more than a quarter of the width on an interval. The height of the child has one zero of
its suture function there; in a parameter that puts it at zero the child is given by a handle
profile.

## Main results

* `Canon.Sutured.exists_gapCharts`
-/

noncomputable section

open Set Metric Filter Function Topology Real
open scoped ContDiff

namespace Canon.Sutured

variable {θ τ : ℝ → ℝ} {C : ℝ}

/-- The squared distance from one of the point of the circle at the angle. -/
private def gauge (θ : ℝ → ℝ) (t : ℝ) : ℝ := 2 - 2 * cos (θ t)

/-- The suture function of a child, up to a positive factor. -/
private def childSign (θ : ℝ → ℝ) (C δ t : ℝ) : ℝ := gauge θ t ^ 2 * (C * t) - δ * sin (θ t)

/-- The profile of a child of width `δ` at level `t`. -/
private def childProfile (θ τ : ℝ → ℝ) (δ t : ℝ) : ℝ := gapProfile τ t (1 + δ / gauge θ t)

/-- The angle at which the gauge is `K` widths. -/
private def gaugeAngle (K δ : ℝ) : ℝ := arccos (1 - K * δ / 2)

private theorem normSq_exp_sub_one (a : ℝ) :
    Complex.normSq ((Circle.exp a : ℂ) - 1) = 2 - 2 * cos a := by
  rw [Circle.coe_exp, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  linear_combination sin_sq_add_cos_sq a

/-- A function with positive slope at its zeros in an interval is negative left of each. -/
private theorem neg_of_deriv_pos {f : ℝ → ℝ} {s : Set ℝ} [hs : s.OrdConnected]
    (hf : Differentiable ℝ f) (h : ∀ x ∈ s, f x = 0 → 0 < deriv f x) {c : ℝ} (hc : c ∈ s)
    (hc0 : f c = 0) {t : ℝ} (ht : t ∈ s) (htc : t < c) : f t < 0 := by
  have hslope : ∀ x ∈ s, f x = 0 → ∀ᶠ y in 𝓝[≠] x, 0 < (f y) / (y - x) := fun x hx hx0 => by
    refine ((hf x).hasDerivAt.tendsto_slope.eventually (eventually_gt_nhds (h x hx hx0))).mono
      fun y hy => ?_
    rwa [slope_def_field, hx0, sub_zero] at hy
  obtain ⟨c', hc't, hc'⟩ : ∃ c' ∈ Ioo t c, f c' < 0 := by
    obtain ⟨y, hy, hyI⟩ := (((hslope c hc hc0).filter_mono (nhdsLT_le_nhdsNE c)).and
      (Ioo_mem_nhdsLT htc)).exists
    refine ⟨y, hyI, ?_⟩
    rcases lt_or_ge (f y) 0 with h' | h'
    · exact h'
    · linarith [div_nonpos_of_nonneg_of_nonpos h' (sub_nonpos.2 hyI.2.le)]
  by_contra! hft
  set S := Icc t c' ∩ f ⁻¹' Ici 0
  have hScl : IsCompact S :=
    isCompact_Icc.inter_right (isClosed_Ici.preimage hf.continuous)
  obtain ⟨x, hxS, hmax⟩ := hScl.exists_isGreatest ⟨t, ⟨le_rfl, hc't.1.le⟩, hft⟩
  have hxc : x < c' := hxS.1.2.lt_of_ne fun e => (e ▸ hxS.2 : 0 ≤ f c').not_gt hc'
  have hright : ∀ y ∈ Ioc x c', f y < 0 := fun y hy => not_le.1 fun h' =>
    hy.1.not_ge (hmax ⟨⟨hxS.1.1.trans hy.1.le, hy.2⟩, h'⟩)
  have hx0 : f x = 0 := by
    refine le_antisymm (le_of_tendsto (hf.continuous.continuousWithinAt (s := Ioi x) (x := x)) ?_)
      hxS.2
    filter_upwards [Ioc_mem_nhdsGT hxc] with y hy using (hright y hy).le
  have hxs : x ∈ s := hs.out ht hc ⟨hxS.1.1, (hxc.trans hc't.2).le⟩
  obtain ⟨y, hy, hyI⟩ :=
    (((hslope x hxs hx0).filter_mono (nhdsGT_le_nhdsNE x)).and (Ioc_mem_nhdsGT hxc)).exists
  linarith [div_neg_of_neg_of_pos (hright y hyI) (sub_pos.2 hyI.1)]

namespace IsStraightAngle

variable (hθ : IsStraightAngle θ)
include hθ

/-- A straight angle is monotone. -/
theorem monotone : Monotone θ := by
  have hI : MonotoneOn θ (Icc (-(1 / 2)) (1 / 2)) := monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    hθ.contDiff.continuous.continuousOn (hθ.contDiff.differentiable (by simp)).differentiableOn
    fun x hx => (hθ.deriv_pos x (by rwa [interior_Icc] at hx)).le
  intro a b hab
  have key : ∀ x, θ x = θ (max (-(1 / 2)) (min x (1 / 2))) := fun x => by
    rcases le_total x (-(1 / 2)) with h | h
    · rw [max_eq_left ((min_le_left _ _).trans h), hθ.eq_of_le x h]
    rcases le_total x (1 / 2) with h' | h'
    · rw [min_eq_left h', max_eq_right h]
    · rw [min_eq_right h', max_eq_right (by norm_num), hθ.eq_of_ge x h']
  rw [key a, key b]
  exact hI ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩ (by gcongr)

private theorem strictMonoOn : StrictMonoOn θ (Icc (-(1 / 2)) (1 / 2)) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) hθ.contDiff.continuous.continuousOn
    fun x hx => hθ.deriv_pos x (by rwa [interior_Icc] at hx)

private theorem lt_iff {a b : ℝ} (ha : a ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) : a < b ↔ θ a < θ b := by
  refine ⟨fun h => ?_, fun h => hθ.monotone.reflect_lt h⟩
  exact (hθ.strictMonoOn ⟨ha.1.le, ha.2.le⟩ ⟨(lt_min (ha.1.trans h) (by norm_num)).le,
    min_le_right _ _⟩ (lt_min h ha.2)).trans_le (hθ.monotone (min_le_left _ _))

private theorem exists_eq {y : ℝ} (h0 : θ (-(1 / 2)) < y) (h1 : y < θ (1 / 2)) :
    ∃ t ∈ Ioo (-(1 / 2) : ℝ) (1 / 2), θ t = y :=
  intermediate_value_Ioo (by norm_num) hθ.contDiff.continuous.continuousOn ⟨h0, h1⟩

private theorem mem_range (t : ℝ) : θ t ∈ Icc (θ (-(1 / 2))) (θ (1 / 2)) :=
  ⟨(hθ.monotone (le_max_left _ t)).trans (le_of_eq <| by
      rcases le_total t (-(1 / 2)) with h | h
      · rw [max_eq_left h, hθ.eq_of_le t h]
      · rw [max_eq_right h]),
    (le_of_eq <| by
      rcases le_total t (1 / 2) with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h, hθ.eq_of_ge t h]).trans (hθ.monotone (min_le_right t _))⟩

private theorem comp_neg : IsStraightAngle fun t => -θ (-t) where
  contDiff := (hθ.contDiff.comp contDiff_neg).neg
  deriv_pos t ht := by
    rw [deriv.fun_neg, deriv_comp_neg, neg_neg]
    exact hθ.deriv_pos _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  eq_of_le t ht := by rw [hθ.eq_of_ge _ (by linarith), neg_neg]
  eq_of_ge t ht := by rw [hθ.eq_of_le _ (by linarith)]
  ne_one := by
    obtain ⟨h1, h2, h3⟩ := hθ.ne_one
    simp only [neg_neg, neg_zero, Circle.exp_neg, ne_eq, inv_eq_one]
    exact ⟨h3, h2, h1⟩

private theorem ne_two_pi_mul {t : ℝ} (h : t = -(1 / 2) ∨ t = 0 ∨ t = 1 / 2) (j : ℤ) :
    θ t ≠ 2 * π * j := fun e => by
  obtain ⟨h1, h2, h3⟩ := hθ.ne_one
  have : Circle.exp (θ t) = 1 := Circle.exp_eq_one.2 ⟨j, by rw [e]; ring⟩
  rcases h with rfl | rfl | rfl <;> contradiction

end IsStraightAngle

private theorem IsHandleProfile.comp_neg (hτ : IsHandleProfile τ) :
    IsHandleProfile fun t => τ (-t) where
  contDiffOn := hτ.contDiffOn.comp contDiff_neg.contDiffOn fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  one_lt t ht := hτ.one_lt _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  nonneg t ht := hτ.nonneg _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  deriv_neg t ht h1 hp := by
    have := hτ.deriv_neg (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ (by rwa [abs_neg]) hp
    rw [deriv_comp_neg]
    linarith
  exists_ends := by
    obtain ⟨a, ha, b, hb, h⟩ := hτ.exists_ends
    refine ⟨-b, ⟨by linarith [hb.2], by linarith [hb.1]⟩, -a,
      ⟨by linarith [ha.2], by linarith [ha.1]⟩, fun t ht => ?_⟩
    rw [h (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩]
    constructor <;> rintro (h | h) <;> first | (left; linarith) | (right; linarith)

/-- Reflection turns the suture function over. -/
private theorem childSign_neg (θ : ℝ → ℝ) (C δ t : ℝ) :
    childSign (fun s => -θ (-s)) C δ t = -childSign θ C δ (-t) := by
  simp only [childSign, gauge, cos_neg, sin_neg]
  ring

private theorem childProfile_neg (θ τ : ℝ → ℝ) (δ t : ℝ) :
    childProfile (fun s => -θ (-s)) (fun s => τ (-s)) δ t = childProfile θ τ δ (-t) := by
  simp [childProfile, gauge, gapProfile]

private theorem cos_shift (x : ℝ) (j : ℤ) : cos (x - 2 * π * j) = cos x := by
  rw [show 2 * π * j = (j : ℝ) * (2 * π) by ring, cos_sub_int_mul_two_pi]

private theorem sin_shift (x : ℝ) (j : ℤ) : sin (x - 2 * π * j) = sin x := by
  rw [show 2 * π * j = (j : ℝ) * (2 * π) by ring, sin_sub_int_mul_two_pi]

private theorem gauge_pos {t : ℝ} {j : ℤ} (h : θ t ∈ Ioo (2 * π * (j : ℝ)) (2 * π * (j + 1))) :
    0 < gauge θ t := by
  rw [gauge, ← cos_shift _ j]
  have h1 := cos_le_one (θ t - 2 * π * j)
  rcases h1.eq_or_lt with e | e
  · have := (cos_eq_one_iff_of_lt_of_lt (x := θ t - 2 * π * j)
      (by linarith [h.1, Real.pi_pos]) (by linarith [h.2])).1 e
    linarith [h.1]
  · linarith

/-- At zeros of the suture function off the levels it climbs. -/
private theorem deriv_childSign_pos (hθ : IsStraightAngle θ) (hC : 0 < C) {δ t : ℝ} (hδ : 0 < δ)
    (hg : 0 < gauge θ t) (h0 : childSign θ C δ t = 0) : 0 < deriv (childSign θ C δ) t := by
  have hθ' : HasDerivAt θ (deriv θ t) t := (hθ.contDiff.differentiable (by simp) t).hasDerivAt
  have hp : 0 ≤ deriv θ t := hθ.monotone.deriv_nonneg
  have hd : HasDerivAt (childSign θ C δ)
      (2 * gauge θ t * (2 * (sin (θ t) * deriv θ t)) * (C * t) + gauge θ t ^ 2 * C -
        δ * (cos (θ t) * deriv θ t)) t := by
    have h := ((((hθ'.cos.const_mul 2).const_sub 2).pow 2).mul
      ((hasDerivAt_id t).const_mul C)).sub (hθ'.sin.const_mul δ)
    refine h.congr_deriv ?_
    simp only [gauge, Pi.pow_apply, id_eq]
    push_cast
    ring
  rw [hd.deriv]
  obtain ⟨g, hge⟩ : ∃ g, gauge θ t = g := ⟨_, rfl⟩
  have hcos : cos (θ t) = 1 - g / 2 := by rw [← hge, gauge]; ring
  simp only [childSign, hge] at h0
  rw [hge] at hg ⊢
  rcases eq_or_ne (sin (θ t)) 0 with hs | hs
  · have h := sin_sq_add_cos_sq (θ t)
    rw [hs, hcos] at h
    have hg4 : g = 4 := by nlinarith
    rw [hs, hcos, hg4]
    nlinarith [mul_nonneg hδ.le hp]
  · -- times the sine the derivative is a positive multiple of it
    have hsq := sin_sq_add_cos_sq (θ t)
    rw [hcos] at hsq
    rw [hcos]
    set s := sin (θ t)
    have hts : 0 < t * s := by
      have : g ^ 2 * C * (t * s) = δ * s ^ 2 := by
        linear_combination s * h0
      have hpos : 0 < δ * s ^ 2 := by positivity
      nlinarith [show 0 < g ^ 2 * C by positivity]
    have key : (2 * g * (2 * (s * deriv θ t)) * (C * t) + g ^ 2 * C -
        δ * ((1 - g / 2) * deriv θ t)) * s ^ 2 =
        g ^ 2 * C * s ^ 2 + deriv θ t * (g ^ 2 * C * (t * s)) * (3 - g / 2) := by
      linear_combination (1 - g / 2) * deriv θ t * s * h0 +
        4 * g * C * t * deriv θ t * s * hsq
    refine pos_of_mul_pos_left (key ▸ ?_) (sq_nonneg s)
    have : g ≤ 4 := by rw [← hge, gauge]; linarith [neg_one_le_cos (θ t)]
    have : 0 ≤ 3 - g / 2 := by linarith
    positivity

private theorem gaugeAngle_tendsto (K : ℝ) : Tendsto (gaugeAngle K) (𝓝[>] 0) (𝓝 0) := by
  have : Continuous (gaugeAngle K) :=
    continuous_arccos.comp (continuous_const.sub ((continuous_const.mul continuous_id).div_const _))
  have h := this.tendsto 0
  rw [gaugeAngle, mul_zero, zero_div, sub_zero, arccos_one] at h
  exact h.mono_left nhdsWithin_le_nhds

private theorem eventually_gaugeAngle_lt (K : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), gaugeAngle K δ < c :=
  (gaugeAngle_tendsto K).eventually (eventually_lt_nhds hc)

private theorem cos_gaugeAngle {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 ≤ δ) (h : K * δ ≤ 4) :
    cos (gaugeAngle K δ) = 1 - K * δ / 2 :=
  cos_arccos (by linarith) (by nlinarith [mul_nonneg hK hδ])

/-- On the period `j` the gauge is more than `K` widths off the angle of `K` widths. -/
private theorem lt_gauge_iff {K δ t : ℝ} {j : ℤ} (hK : 0 ≤ K) (hδ : 0 ≤ δ) (h : K * δ ≤ 4)
    (ht : θ t ∈ Icc (2 * π * (j : ℝ)) (2 * π * (j + 1))) :
    K * δ < gauge θ t ↔
      θ t ∈ Ioo (2 * π * j + gaugeAngle K δ) (2 * π * (j + 1) - gaugeAngle K δ) := by
  have hc := cos_gaugeAngle hK hδ h
  have ha : gaugeAngle K δ ∈ Icc 0 π := ⟨arccos_nonneg _, arccos_le_pi _⟩
  obtain ⟨u, hu, hu0, hu1⟩ : ∃ u, θ t - 2 * π * j = u ∧ 0 ≤ u ∧ u ≤ 2 * π :=
    ⟨_, rfl, by linarith [ht.1], by linarith [ht.2]⟩
  rw [gauge, ← cos_shift (θ t) j, hu,
    show K * δ < 2 - 2 * cos u ↔ cos u < cos (gaugeAngle K δ) by
      rw [hc]; constructor <;> intro <;> linarith]
  rcases le_total u π with hπ | hπ
  · rw [strictAntiOn_cos.lt_iff_gt ⟨hu0, hπ⟩ ha]
    refine ⟨fun h' => ⟨by linarith, ?_⟩, fun h' => by linarith [h'.1]⟩
    linarith [ha.2]
  · rw [← cos_two_pi_sub, strictAntiOn_cos.lt_iff_gt ⟨by linarith, by linarith⟩ ha]
    refine ⟨fun h' => ⟨?_, by linarith⟩, fun h' => by linarith [h'.2]⟩
    linarith [ha.2]

private theorem le_gauge {K δ t : ℝ} {j : ℤ} (hK : 0 ≤ K) (hδ : 0 ≤ δ) (h : K * δ ≤ 4)
    (ht : θ t ∈ Icc (2 * π * j + gaugeAngle K δ) (2 * π * (j + 1) - gaugeAngle K δ)) :
    K * δ ≤ gauge θ t := by
  have hc := cos_gaugeAngle hK hδ h
  have ha : gaugeAngle K δ ∈ Icc 0 π := ⟨arccos_nonneg _, arccos_le_pi _⟩
  obtain ⟨u, hu, hu0, hu1⟩ : ∃ u, θ t - 2 * π * j = u ∧ gaugeAngle K δ ≤ u ∧
      u ≤ 2 * π - gaugeAngle K δ := ⟨_, rfl, by linarith [ht.1], by linarith [ht.2]⟩
  rw [gauge, ← cos_shift (θ t) j, hu]
  suffices cos u ≤ cos (gaugeAngle K δ) by linarith
  rcases le_total u π with hπ | hπ
  · exact cos_le_cos_of_nonneg_of_le_pi ha.1 hπ hu0
  · rw [← cos_two_pi_sub u]
    exact cos_le_cos_of_nonneg_of_le_pi ha.1 (by linarith) (by linarith)

/-- The level where the profile of a child is that in the middle. -/
private theorem childProfile_middle {δ t : ℝ} (ht : t ^ 2 < 9 / 25) :
    childProfile θ τ δ =ᶠ[𝓝 t] fun s => gapFactor (1 + δ / gauge θ s) := by
  filter_upwards [(continuous_pow 2).continuousAt.eventually_lt_const ht] with s hs
  exact gapProfile_of_le hs.le _

/-- The left end of a gap: the levels where the gauge is a quarter, a third and ten of the width,
or the ends of the handle. Up to the last the profile climbs from zero. -/
private theorem exists_leftEnd (hθ : IsStraightAngle θ) (hτ : IsHandleProfile τ) (hC : 0 < C)
    (j : ℤ) (h0 : θ (-(1 / 2)) < 2 * π * (j + 1)) (h1 : 2 * π * j < θ (1 / 2)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ L a l : ℝ, -2 ≤ L ∧ L < a ∧ a < l ∧ -1 ≤ l ∧ l < 1 ∧
      (∀ t ∈ Ioo (-2 : ℝ) 2, L < t ↔ 2 * π * j + gaugeAngle (1 / 4) δ < θ t) ∧
      (∀ t ∈ Ioo (-2 : ℝ) 2, l ≤ t → 2 * π * j + gaugeAngle 10 δ ≤ θ t) ∧
      θ l < 2 * π * (j + 1) ∧ childSign θ C δ l < 0 ∧
      ∀ t ∈ Ioc L l, 0 ≤ childProfile θ τ δ t ∧ (childProfile θ τ δ t = 0 ↔ t ≤ a) ∧
        (0 < childProfile θ τ δ t → 0 < deriv (childProfile θ τ δ) t) := by
  have hpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := eventually_mem_nhdsWithin
  rcases lt_or_gt_of_ne (hθ.ne_two_pi_mul (t := -(1 / 2)) (.inl rfl) j) with hin | hout
  · -- a level on the left
    have hπ := Real.pi_pos
    have hev2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < min (1 / 5) (5 / (100 * C) ^ 2) :=
      eventually_nhdsWithin_of_eventually_nhds
        (eventually_lt_nhds (lt_min (by norm_num) (by positivity)))
    filter_upwards [hpos, hev2,
      eventually_gaugeAngle_lt 10 (lt_min (sub_pos.2 h1) (half_pos hπ))] with δ hδ hδC hw
    obtain ⟨hw1, hw2⟩ := lt_min_iff.1 hw
    obtain ⟨hδ5, hδC⟩ := lt_min_iff.1 hδC
    have hwK : ∀ {K K' : ℝ}, 0 ≤ K → K < K' → K' ≤ 10 → gaugeAngle K δ < gaugeAngle K' δ :=
      fun {K K'} hK hKK hK' => strictAntiOn_arccos ⟨by nlinarith, by nlinarith⟩
        ⟨by nlinarith, by nlinarith⟩ (by nlinarith)
    have hw0 : ∀ K, 0 ≤ gaugeAngle K δ := fun K => arccos_nonneg _
    have hpick : ∀ K, gaugeAngle K δ ≤ gaugeAngle 10 δ →
        ∃ t ∈ Ioo (-(1 / 2) : ℝ) (1 / 2), θ t = 2 * π * j + gaugeAngle K δ := fun K hK =>
      hθ.exists_eq (by linarith [hw0 K]) (by linarith)
    have hq : gaugeAngle (1 / 4) δ < gaugeAngle (1 / 3) δ :=
      hwK (by norm_num) (by norm_num) (by norm_num)
    have ht' : gaugeAngle (1 / 3) δ < gaugeAngle 10 δ := hwK (by norm_num) (by norm_num) le_rfl
    obtain ⟨L, hL, hLθ⟩ := hpick (1 / 4) (hq.trans ht').le
    obtain ⟨a, ha, haθ⟩ := hpick (1 / 3) ht'.le
    obtain ⟨l, hl, hlθ⟩ := hpick 10 le_rfl
    have hLa : L < a := (hθ.lt_iff hL).2 (by linarith)
    have hal : a < l := (hθ.lt_iff ha).2 (by linarith)
    refine ⟨L, a, l, by linarith [hL.1], hLa, hal, by linarith [hl.1], by linarith [hl.2],
      fun t _ => by rw [hθ.lt_iff hL, hLθ], fun t _ h => hlθ ▸ hθ.monotone h,
      by linarith, ?_, fun t ht => ?_⟩
    · have hg : gauge θ l = 10 * δ := by
        rw [gauge, hlθ, ← cos_shift _ j, add_sub_cancel_left,
          cos_gaugeAngle (by norm_num) hδ.le (by linarith)]
        ring
      have hs : 0 < sin (θ l) := by
        rw [← sin_shift _ j, hlθ, add_sub_cancel_left]
        refine sin_pos_of_pos_of_lt_pi ?_ (by linarith)
        linarith [hw0 (1 / 4)]
      have hsq : 5 * δ ≤ sin (θ l) ^ 2 := by
        have h := sin_sq_add_cos_sq (θ l)
        rw [show cos (θ l) = 1 - 5 * δ by rw [gauge] at hg; linarith] at h
        nlinarith
      have h100 : 100 * δ * C < sin (θ l) := by
        refine lt_of_pow_lt_pow_left₀ 2 hs.le (lt_of_lt_of_le ?_ hsq)
        rw [lt_div_iff₀ (by positivity)] at hδC
        nlinarith
      rw [childSign, hg]
      nlinarith [mul_pos hδ (sub_pos.2 h100), mul_pos (mul_pos hδ hδ) hC, hl.2]
    · have htI : t ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := ⟨hL.1.trans ht.1, ht.2.trans_lt hl.2⟩
      have hu1 : 2 * π * j + gaugeAngle (1 / 4) δ < θ t := hLθ ▸ (hθ.lt_iff hL).1 ht.1
      have hu2 : θ t ≤ 2 * π * j + gaugeAngle 10 δ := hlθ ▸ hθ.monotone ht.2
      have hmem : θ t ∈ Icc (2 * π * (j : ℝ)) (2 * π * (j + 1)) :=
        ⟨by linarith [hw0 (1 / 4)], by linarith⟩
      have h4 : 1 / 4 * δ < gauge θ t :=
        (lt_gauge_iff (by norm_num) hδ.le (by linarith) hmem).2 ⟨hu1, by linarith⟩
      have hg : 0 < gauge θ t := by linarith
      have h3 : 1 / 3 * δ < gauge θ t ↔ a < t := by
        rw [lt_gauge_iff (by norm_num) hδ.le (by linarith) hmem, hθ.lt_iff ha, haθ]
        exact ⟨fun h => h.1, fun h => ⟨h, by linarith⟩⟩
      have hr0 : 1 < 1 + δ / gauge θ t := by linarith [div_pos hδ hg]
      have hr4 : 4 ≤ 1 + δ / gauge θ t ↔ t ≤ a := by
        rw [← not_lt (a := a), ← h3, not_lt, ← sub_le_iff_le_add', le_div_iff₀ hg]
        constructor <;> intro <;> linarith
      have ht2 : t ^ 2 < 9 / 25 := by nlinarith [htI.1, htI.2]
      have heq := childProfile_middle (θ := θ) (τ := τ) (δ := δ) ht2
      rw [heq.eq_of_nhds, heq.deriv_eq]
      refine ⟨gapFactor_nonneg (by linarith), (gapFactor_eq_zero_iff (by linarith)).trans hr4,
        fun hP => ?_⟩
      have hlt : 1 + δ / gauge θ t < 4 := not_le.1 fun h =>
        hP.ne' ((gapFactor_eq_zero_iff (by linarith)).2 h)
      have hθ' : HasDerivAt θ (deriv θ t) t := (hθ.contDiff.differentiable (by simp) t).hasDerivAt
      have hr : HasDerivAt (fun s => 1 + δ / gauge θ s)
          ((0 * gauge θ t - δ * (2 * (sin (θ t) * deriv θ t))) / gauge θ t ^ 2) t := by
        refine ((((hasDerivAt_const t δ).div ((hθ'.cos.const_mul 2).const_sub 2) hg.ne').const_add
          1)).congr_deriv ?_
        simp only [gauge]
        ring
      have hG : HasDerivAt gapFactor (deriv gapFactor (1 + δ / gauge θ t)) (1 + δ / gauge θ t) :=
        ((contDiffOn_gapFactor.contDiffAt (Ioi_mem_nhds (by linarith))).differentiableAt
          (by simp)).hasDerivAt
      rw [show (fun s => gapFactor (1 + δ / gauge θ s)) =
        gapFactor ∘ fun s => 1 + δ / gauge θ s from rfl, (hG.comp t hr).deriv]
      refine mul_pos_of_neg_of_neg (deriv_gapFactor_neg hr0 hlt)
        (div_neg_of_neg_of_pos ?_ (by positivity))
      have : 0 < sin (θ t) := by
        rw [← sin_shift _ j]
        exact sin_pos_of_pos_of_lt_pi (by linarith [hw0 (1 / 4)]) (by linarith)
      have := mul_pos hδ (mul_pos this (hθ.deriv_pos t htI))
      linarith
  · -- the end of the handle on the left
    obtain ⟨a, ha, b, hb, hab⟩ := hτ.exists_ends
    have hθ1 : θ (-1) = θ (-(1 / 2)) := hθ.eq_of_le _ (by norm_num)
    have hg0 : 0 < gauge θ (-1) := gauge_pos (j := j) ⟨hθ1 ▸ hout, hθ1 ▸ h0⟩
    have hF : ∀ᶠ δ in 𝓝[>] (0 : ℝ), childSign θ C δ (-1) < 0 := by
      refine eventually_nhdsWithin_of_eventually_nhds
        ((Continuous.continuousAt ?_).eventually_lt_const ?_)
      · exact continuous_const.sub (continuous_id.mul continuous_const)
      · simp only [childSign]
        nlinarith [mul_pos (pow_pos hg0 2) hC]
    filter_upwards [hpos, hF, eventually_gaugeAngle_lt (1 / 4) (sub_pos.2 hout),
      eventually_gaugeAngle_lt 10 (sub_pos.2 hout)] with δ hδ hF hw hw'
    refine ⟨-2, a, -1, le_rfl, ha.1, ha.2, le_rfl, by norm_num,
      fun t ht => iff_of_true ht.1 (by linarith [(hθ.mem_range t).1]),
      fun t _ _ => by linarith [(hθ.mem_range t).1], by rw [hθ1]; exact h0, hF, fun t ht => ?_⟩
    have heq : childProfile θ τ δ =ᶠ[𝓝 t] fun s => τ s / (1 + δ / gauge θ (-1)) := by
      filter_upwards [Iio_mem_nhds (show t < -(3 / 4) by linarith [ht.2])]
        with s (hs : s < -(3 / 4))
      rw [childProfile, gapProfile_of_ge (by nlinarith), gauge, gauge, hθ.eq_of_le s (by linarith),
        hθ1]
    have hr : 0 < 1 + δ / gauge θ (-1) := by positivity
    have ht2 : t ∈ Ioo (-2 : ℝ) 2 := ⟨ht.1, by linarith [ht.2]⟩
    rw [heq.eq_of_nhds, heq.deriv_eq]
    refine ⟨div_nonneg (hτ.nonneg t ht2) hr.le, ?_, fun hP => ?_⟩
    · rw [div_eq_zero_iff, or_iff_left hr.ne', hab t ht2]
      exact ⟨fun h => h.elim id fun h => by linarith [hb.1, ht.2], .inl⟩
    · rw [deriv_div_const]
      refine div_pos ?_ hr
      have := hτ.deriv_neg t ht2 (le_abs.2 (.inr (by linarith [ht.2])))
        ((div_pos_iff_of_pos_right hr).1 hP)
      by_contra! hd
      linarith [mul_nonneg_of_nonpos_of_nonpos (show t ≤ 0 by linarith [ht.2]) hd]

/-- Towards zero from the zero of the suture function the child's function of the angle stays
within the width. -/
private theorem exists_toward_zero (hθ : IsStraightAngle θ) (hC : 0 < C) {δ c : ℝ} {j : ℤ}
    (hc0 : 0 < c) (hcj : θ c ∈ Ioo (2 * π * (j : ℝ)) (2 * π * (j + 1)))
    (hneg : ∀ t ∈ Ioo (0 : ℝ) c, θ t ∈ Ioo (2 * π * (j : ℝ)) (2 * π * (j + 1)) →
      childSign θ C δ t < 0) (hδ : 0 < δ) :
    ∃ a, (a = 0 ∨ Circle.exp (θ a) = 1) ∧ 0 ≤ a ∧ a < c ∧
      ∀ t ∈ Ioo a c, 0 < gauge θ t ∧ 0 < gauge θ t ^ 2 * (C * t) / sin (θ t) ∧
        gauge θ t ^ 2 * (C * t) / sin (θ t) ≤ δ := by
  obtain ⟨a, ha, ha0, hac, haj⟩ : ∃ a, (a = 0 ∨ Circle.exp (θ a) = 1) ∧ 0 ≤ a ∧ a < c ∧
      ∀ t, a < t → 2 * π * (j : ℝ) < θ t := by
    rcases lt_or_gt_of_ne (hθ.ne_two_pi_mul (t := 0) (.inr (.inl rfl)) j) with h | h
    · obtain ⟨a, ha, hae⟩ := hθ.exists_eq
        ((hθ.monotone (show -(1 / 2) ≤ (0 : ℝ) by norm_num)).trans_lt h)
        (hcj.1.trans_le (hθ.mem_range c).2)
      exact ⟨a, .inr (Circle.exp_eq_one.2 ⟨j, by rw [hae]; ring⟩),
        (hθ.monotone.reflect_lt (hae ▸ h)).le, hθ.monotone.reflect_lt (hae ▸ hcj.1),
        fun t ht => hae ▸ (hθ.lt_iff ha).1 ht⟩
    · exact ⟨0, .inl rfl, le_rfl, hc0, fun t ht => h.trans_le (hθ.monotone ht.le)⟩
  refine ⟨a, ha, ha0, hac, fun t ht => ?_⟩
  have htj : θ t ∈ Ioo (2 * π * (j : ℝ)) (2 * π * (j + 1)) :=
    ⟨haj t ht.1, (hθ.monotone ht.2.le).trans_lt hcj.2⟩
  have hF := hneg t ⟨ha0.trans_lt ht.1, ht.2⟩ htj
  have hg := gauge_pos htj
  have h0 : 0 < gauge θ t ^ 2 * (C * t) := by have := ha0.trans_lt ht.1; positivity
  rw [childSign] at hF
  have hs : 0 < sin (θ t) := pos_of_mul_pos_right (show 0 < δ * sin (θ t) by linarith) hδ.le
  exact ⟨hg, div_pos h0 hs, by rw [div_le_iff₀ hs]; linarith⟩

/-- Off the middle the gauge is one of two constants, so small widths are small against it and
the handle. -/
private theorem eventually_out (hθ : IsStraightAngle θ) (hτ : IsHandleProfile τ) (j : ℤ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ < 1 / 10 ∧ ∀ t, t ∈ Ioo (-2 : ℝ) 2 →
      θ t ∈ Ioo (2 * π * (j : ℝ)) (2 * π * (j + 1)) → 9 / 25 < t ^ 2 →
      δ / gauge θ t ≤ 1 / 10 ∧ (t ∈ Icc (-1 : ℝ) 1 → 1 + δ / gauge θ t < τ t) := by
  obtain ⟨z, hz, hmin⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_isMinOn
    (nonempty_Icc.2 (by norm_num))
    (hτ.contDiffOn.continuousOn.mono fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hc : ∀ p : ℝ, ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < gauge θ p →
      δ / gauge θ p < min (1 / 10) (τ z - 1) := fun p => by
    rcases le_or_gt (gauge θ p) 0 with h | h
    · exact .of_forall fun _ h' => absurd h h'.not_ge
    · refine (eventually_nhdsWithin_of_eventually_nhds
        ((continuous_id.div_const _).continuousAt.eventually_lt_const ?_)).mono fun _ hd _ => hd
      simpa using sub_pos.2 (hτ.one_lt z hz)
  filter_upwards [eventually_mem_nhdsWithin, hc (-(1 / 2)), hc (1 / 2),
    eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds (show (0 : ℝ) < 1 / 10 by norm_num))]
    with δ hδ hl hr hδ10
  refine ⟨hδ, hδ10, fun t _ htj ht2 => ?_⟩
  obtain ⟨p, hp, hpt⟩ : ∃ p, (p = -(1 / 2) ∨ p = (1 / 2 : ℝ)) ∧ gauge θ t = gauge θ p := by
    rcases le_total t 0 with h | h
    · exact ⟨_, .inl rfl, by rw [gauge, gauge, hθ.eq_of_le t (by nlinarith)]⟩
    · exact ⟨_, .inr rfl, by rw [gauge, gauge, hθ.eq_of_ge t (by nlinarith)]⟩
  have hgp : 0 < gauge θ p := hpt ▸ gauge_pos htj
  have hd := hp.elim (fun e => (e ▸ hl) (e ▸ hgp)) fun e => (e ▸ hr) (e ▸ hgp)
  rw [hpt]
  obtain ⟨hd1, hd2⟩ := lt_min_iff.1 hd
  exact ⟨hd1.le, fun ht => by linarith [show τ z ≤ τ t from hmin ht]⟩

/-- In a chart that carries the middle to where the profile of a child is above one and the ends
to its climbs it is the profile of a handle. -/
private theorem isHandleProfile_comp (hθ : IsStraightAngle θ) (hτ : IsHandleProfile τ) {δ : ℝ}
    {m : ℝ → ℝ} (hm : ContDiff ℝ ∞ m) (hm' : ∀ s, 0 < deriv m s)
    (hmJ : ∀ s ∈ Ioo (-2 : ℝ) 2, m s ∈ Ioo (-2 : ℝ) 2 ∧ 0 < gauge θ (m s)) (hδ : 0 < δ)
    {L aL l L' a' l' : ℝ} (em2 : m (-2) = L) (em1 : m (-1) = l) (ep1 : m 1 = -l')
    (ep2 : m 2 = -L') (hPge : ∀ t ∈ Icc l (-l'), 1 < childProfile θ τ δ t)
    (hLa : L < aL) (hal : aL < l) (hLa' : L' < a') (hal' : a' < l')
    (hlP : ∀ t ∈ Ioc L l, 0 ≤ childProfile θ τ δ t ∧ (childProfile θ τ δ t = 0 ↔ t ≤ aL) ∧
      (0 < childProfile θ τ δ t → 0 < deriv (childProfile θ τ δ) t))
    (hlP' : ∀ t ∈ Ioc L' l', 0 ≤ childProfile θ τ δ (-t) ∧
      (childProfile θ τ δ (-t) = 0 ↔ t ≤ a') ∧
      (0 < childProfile θ τ δ (-t) → 0 < deriv (fun t => childProfile θ τ δ (-t)) t)) :
    IsHandleProfile fun s => childProfile θ τ δ (m s) := by
  have hmono : StrictMono m := strictMono_of_deriv_pos hm'
  have hg : ∀ s ∈ Ioo (-2 : ℝ) 2, 0 < gauge θ (m s) := fun s hs => (hmJ s hs).2
  have hsmooth : ContDiffOn ℝ ∞ (fun s => childProfile θ τ δ (m s)) (Ioo (-2) 2) := by
    have hgd : ContDiffOn ℝ ∞ (fun s => gauge θ (m s)) (Ioo (-2) 2) :=
      (contDiff_const.sub (contDiff_const.mul (contDiff_cos.comp (hθ.contDiff.comp hm)))).contDiffOn
    have hrd : ContDiffOn ℝ ∞ (fun s => 1 + δ / gauge θ (m s)) (Ioo (-2) 2) :=
      contDiffOn_const.add (contDiffOn_const.div hgd fun s hs => (hg s hs).ne')
    have hr0 : ∀ s ∈ Ioo (-2 : ℝ) 2, 0 < 1 + δ / gauge θ (m s) := fun s hs => by
      have := hg s hs; positivity
    have hβ : ContDiffOn ℝ ∞ (fun s => smoothTransition ((m s ^ 2 - 9 / 25) * 8)) (Ioo (-2) 2) :=
      (smoothTransition.contDiff.comp
        (((hm.pow 2).sub contDiff_const).mul contDiff_const)).contDiffOn
    exact ((contDiffOn_const.sub hβ).mul (contDiffOn_gapFactor.comp hrd hr0)).add
      ((hβ.mul (hτ.contDiffOn.comp hm.contDiffOn fun s hs => (hmJ s hs).1)).div hrd
        fun s hs => (hr0 s hs).ne')
  have hPd : ∀ s ∈ Ioo (-2 : ℝ) 2, deriv (fun s => childProfile θ τ δ (m s)) s =
      deriv (childProfile θ τ δ) (m s) * deriv m s := fun s hs => by
    rw [show (fun s => childProfile θ τ δ (m s)) = childProfile θ τ δ ∘ m from rfl]
    refine deriv_comp s ?_ ((hm.differentiable (by simp)) s)
    have hgs := hg s hs
    have hr0 : 0 < 1 + δ / gauge θ (m s) := by positivity
    have hθd := hθ.contDiff.differentiable (by simp)
    have hτd : DifferentiableAt ℝ τ (m s) :=
      (hτ.contDiffOn.contDiffAt (isOpen_Ioo.mem_nhds (hmJ s hs).1)).differentiableAt (by simp)
    have hgd : DifferentiableAt ℝ (gauge θ) (m s) := by unfold gauge; fun_prop
    have hrd : DifferentiableAt ℝ (fun t => 1 + δ / gauge θ t) (m s) :=
      (differentiableAt_const _).add ((differentiableAt_const _).div hgd hgs.ne')
    have hGd : DifferentiableAt ℝ gapFactor (1 + δ / gauge θ (m s)) :=
      (contDiffOn_gapFactor.contDiffAt (Ioi_mem_nhds hr0)).differentiableAt (by simp)
    have hβd : DifferentiableAt ℝ (fun t : ℝ => smoothTransition ((t ^ 2 - 9 / 25) * 8)) (m s) :=
      ((smoothTransition.contDiff (n := 1)).differentiable (by simp)).differentiableAt.comp _
        (((differentiableAt_id.pow 2).sub_const _).mul_const _)
    exact (((differentiableAt_const _).sub hβd).mul (hGd.comp (m s) hrd)).add
      ((hβd.mul hτd).div hrd hr0.ne')
  have hleftP : ∀ s ∈ Ioo (-2 : ℝ) 2, s ≤ -1 → m s ∈ Ioc L l := fun s hs h =>
    ⟨em2 ▸ hmono hs.1, em1 ▸ hmono.monotone h⟩
  have hrightP : ∀ s ∈ Ioo (-2 : ℝ) 2, 1 ≤ s → -m s ∈ Ioc L' l' := fun s hs h =>
    ⟨lt_neg.1 (ep2 ▸ hmono hs.2), neg_le.1 (ep1 ▸ hmono.monotone h)⟩
  obtain ⟨sa, hsa, hsae⟩ := intermediate_value_Ioo (show (-2 : ℝ) ≤ -1 by norm_num)
    hm.continuous.continuousOn (show aL ∈ Ioo (m (-2)) (m (-1)) by rw [em2, em1]; exact ⟨hLa, hal⟩)
  obtain ⟨sb, hsb, hsbe⟩ := intermediate_value_Ioo (show (1 : ℝ) ≤ 2 by norm_num)
    hm.continuous.continuousOn (show -a' ∈ Ioo (m 1) (m 2) by
      rw [ep1, ep2]; exact ⟨neg_lt_neg hal', neg_lt_neg hLa'⟩)
  have hmid : ∀ s, -1 ≤ s → s ≤ 1 → 1 < childProfile θ τ δ (m s) := fun s h h' =>
    hPge _ ⟨em1 ▸ hmono.monotone h, ep1 ▸ hmono.monotone h'⟩
  refine ⟨hsmooth, fun s hs => hmid s hs.1 hs.2, fun s hs => ?_, fun s hs h1s hP => ?_,
    ⟨sa, hsa, sb, hsb, fun s hs => ?_⟩⟩
  · rcases le_or_gt s (-1) with h | h
    · exact (hlP _ (hleftP s hs h)).1
    rcases le_or_gt 1 s with h' | h'
    · simpa using (hlP' _ (hrightP s hs h')).1
    · linarith [hmid s h.le h'.le]
  · rw [hPd s hs]
    rcases le_abs.1 h1s with h | h
    · have hd := (hlP' _ (hrightP s hs h)).2.2 (by simpa using hP)
      rw [deriv_comp_neg, neg_neg, neg_pos] at hd
      exact mul_neg_of_pos_of_neg (by linarith) (mul_neg_of_neg_of_pos hd (hm' s))
    · have hd := (hlP _ (hleftP s hs (by linarith))).2.2 hP
      exact mul_neg_of_neg_of_pos (by linarith) (mul_pos hd (hm' s))
  · rcases le_or_gt s (-1) with h | h
    · rw [(hlP _ (hleftP s hs h)).2.1, ← hsae, hmono.le_iff_le]
      exact ⟨.inl, fun h' => h'.elim id fun h' => by linarith [hsb.1]⟩
    rcases le_or_gt 1 s with h' | h'
    · have hz := (hlP' _ (hrightP s hs h')).2.1
      rw [neg_neg] at hz
      rw [hz, neg_le, ← hsbe, hmono.le_iff_le]
      exact ⟨.inr, fun h'' => h''.elim (fun h'' => by linarith [hsa.2]) id⟩
    · exact iff_of_false (by linarith [hmid s h.le h'.le])
        (by rintro (h'' | h'') <;> linarith [hsa.2, hsb.1])

/-- From a level or zero to the zero of the suture function of a child the function of the angle
stays within the width. -/
private theorem exists_path (hθ : IsStraightAngle θ) (hC : 0 < C) {δ c : ℝ} (hδ : 0 < δ) {j : ℤ}
    (hc1 : -1 < c ∧ c < 1) (hcj : θ c ∈ Ioo (2 * π * (j : ℝ)) (2 * π * (j + 1)))
    (hFneg : ∀ t ∈ Ioo (-2 : ℝ) 2, θ t ∈ Ioo (2 * π * (j : ℝ)) (2 * π * (j + 1)) → t < c →
      childSign θ C δ t < 0)
    (hFpos : ∀ t ∈ Ioo (-2 : ℝ) 2, θ t ∈ Ioo (2 * π * (j : ℝ)) (2 * π * (j + 1)) → c < t →
      0 < childSign θ C δ t) :
    ∃ a, (a = 0 ∨ Circle.exp (θ a) = 1) ∧ |a| < 1 ∧ (a = c → a = 0) ∧
      ∀ t ∈ uIoo a c, 0 < gauge θ t ∧ 0 < gauge θ t ^ 2 * (C * t) / sin (θ t) ∧
        gauge θ t ^ 2 * (C * t) / sin (θ t) ≤ δ := by
  rcases lt_trichotomy c 0 with hneg | hzero | hpos
  · have hneg' : ∀ t ∈ Ioo (0 : ℝ) (-c), -θ (-t) ∈
        Ioo (2 * π * ((-j - 1 : ℤ) : ℝ)) (2 * π * ((-j - 1 : ℤ) + 1)) →
        childSign (fun s => -θ (-s)) C δ t < 0 := fun t ht htj => by
      push_cast at htj
      rw [childSign_neg, neg_lt_zero]
      exact hFpos _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
        ⟨by linarith [htj.2], by linarith [htj.1]⟩ (by linarith [ht.2])
    obtain ⟨a, ha, ha0, hac, hat⟩ := exists_toward_zero hθ.comp_neg hC (j := -j - 1) (c := -c)
      (by linarith)
      (by rw [neg_neg]; push_cast; exact ⟨by linarith [hcj.2], by linarith [hcj.1]⟩) hneg' hδ
    refine ⟨-a, ?_, by rw [abs_neg, abs_of_nonneg ha0]; linarith,
      fun h => by linarith, fun t ht => ?_⟩
    · rcases ha with ha | ha
      · exact .inl (by rw [ha, neg_zero])
      · exact .inr (inv_eq_one.1 (by simpa [Circle.exp_neg] using ha))
    · rw [uIoo_of_gt (by linarith)] at ht
      have := hat (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      simpa [gauge, div_neg, neg_div] using this
  · exact ⟨0, .inl rfl, by norm_num, fun _ => rfl, by simp [hzero]⟩
  · obtain ⟨a, ha, ha0, hac, hat⟩ := exists_toward_zero hθ hC hpos hcj
      (fun t ht htj => hFneg t ⟨by linarith [ht.1], by linarith [ht.2]⟩ htj ht.2) hδ
    exact ⟨a, ha, by rw [abs_of_nonneg ha0]; linarith, fun h => absurd h hac.ne,
      fun t ht => hat t (by rwa [uIoo_of_lt hac] at ht)⟩

/-- The chart and the profile of the child in the gap of the period `j`. -/
private theorem exists_gap (hθ : IsStraightAngle θ) (hτ : IsHandleProfile τ) (hC : 0 < C) (j : ℤ)
    (h0 : θ (-(1 / 2)) < 2 * π * (j + 1)) (h1 : 2 * π * j < θ (1 / 2)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ m T : ℝ → ℝ, ContDiff ℝ ∞ m ∧ (∀ s, 0 < deriv m s) ∧
      IsHandleProfile T ∧
      (∀ s ∈ Ioo (-2 : ℝ) 2, m s ∈ Ioo (-2 : ℝ) 2 ∧ δ < 4 * gauge θ (m s) ∧
        (0 < childSign θ C δ (m s) ↔ 0 < s) ∧ (childSign θ C δ (m s) = 0 ↔ s = 0) ∧
        ∀ z : ℂ, ‖z‖ ≤ 1 → (δ ≤ gauge θ (m s) *
            cappedHeight τ ((√(1 + δ / gauge θ (m s)) : ℂ) * z, m s) ↔
          0 ≤ handleHeight T (z, s))) ∧
      (∀ s ∈ Ioo (-1 : ℝ) 1, m s ∈ Ioo (-1 : ℝ) 1) ∧
      (∃ a, (a = 0 ∨ Circle.exp (θ a) = 1) ∧ |a| < 1 ∧ (a = m 0 → a = 0) ∧
        ∀ t ∈ uIoo a (m 0), 0 < gauge θ t ∧ 0 < gauge θ t ^ 2 * (C * t) / sin (θ t) ∧
          gauge θ t ^ 2 * (C * t) / sin (θ t) ≤ δ) ∧
      m '' Ioo (-2) 2 = {t | t ∈ Ioo (-2 : ℝ) 2 ∧ δ < 4 * gauge θ t ∧
        θ t ∈ Ioo (2 * π * (j : ℝ)) (2 * π * (j + 1))} ∧
      ∀ t ∈ Ioo (-2 : ℝ) 2, θ t ∈ Ioo (2 * π * (j : ℝ)) (2 * π * (j + 1)) →
        childSign θ C δ t = 0 → m 0 = t := by
  have hright := exists_leftEnd hθ.comp_neg hτ.comp_neg hC (-j - 1)
    (by rw [neg_neg]; push_cast; linarith) (by push_cast; linarith)
  filter_upwards [exists_leftEnd hθ hτ hC j h0 h1, hright, eventually_out hθ hτ j] with δ hleft
    ⟨L', a', l', hL', hLa', hal', hl'1, hl'2, hLiff', hlθ', hlj', hlF', hlP'⟩ ⟨hδ, hδ10, hout⟩
  obtain ⟨L, aL, l, hL, hLa, hal, hl1, hl2, hLiff, hlθ, hlj, hlF, hlP⟩ := hleft
  simp only [childSign_neg, neg_lt_zero] at hlF'
  simp only [show childProfile (fun s => -θ (-s)) (fun s => τ (-s)) δ =
    fun t => childProfile θ τ δ (-t) from funext (childProfile_neg θ τ δ)] at hlP'
  set per := Ioo (2 * π * (j : ℝ)) (2 * π * (j + 1))
  have hw0 : 0 ≤ gaugeAngle (1 / 4) δ := arccos_nonneg _
  have hJ : ∀ t, t ∈ Ioo (-2 : ℝ) 2 ∧ δ < 4 * gauge θ t ∧ θ t ∈ per ↔ t ∈ Ioo L (-L') := fun t => by
    refine ⟨fun ⟨ht, hd, htj⟩ => ?_, fun ht => ?_⟩
    · have h := (lt_gauge_iff (K := 1 / 4) (j := j) (by norm_num) hδ.le (by linarith)
        (Ioo_subset_Icc_self htj)).1 (by linarith)
      refine ⟨(hLiff t ht).2 h.1,
        lt_neg.1 ((hLiff' (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).2 ?_)⟩
      rw [neg_neg]; push_cast; linarith [h.2]
    · have ht2 : t ∈ Ioo (-2 : ℝ) 2 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h1 := (hLiff t ht2).1 ht.1
      have h2 := (hLiff' (-t) ⟨by linarith [ht2.2], by linarith [ht2.1]⟩).1 (lt_neg.1 ht.2)
      rw [neg_neg] at h2
      push_cast at h2
      have htj : θ t ∈ per := ⟨by linarith, by linarith⟩
      refine ⟨ht2, ?_, htj⟩
      linarith [(lt_gauge_iff (K := 1 / 4) (j := j) (by norm_num) hδ.le (by linarith)
        (Ioo_subset_Icc_self htj)).2 ⟨h1, by linarith⟩]
  -- the zero
  set J := Ioo (-2 : ℝ) 2 ∩ θ ⁻¹' per
  have : J.OrdConnected := ordConnected_Ioo.inter (ordConnected_Ioo.preimage_mono hθ.monotone)
  have hFd : Differentiable ℝ (childSign θ C δ) := by
    have := hθ.contDiff.differentiable (by simp)
    unfold childSign gauge
    fun_prop
  have hFz : ∀ t ∈ J, childSign θ C δ t = 0 → 0 < deriv (childSign θ C δ) t :=
    fun t ht h => deriv_childSign_pos hθ hC hδ (gauge_pos ht.2) h
  have hlJ : l ∈ J := ⟨⟨by linarith, by linarith⟩,
    by linarith [(hLiff l ⟨by linarith, by linarith⟩).1 (hLa.trans hal)], hlj⟩
  have hrJ : -l' ∈ J := by
    have h := (hLiff' l' ⟨by linarith, by linarith⟩).1 (hLa'.trans hal')
    push_cast at h hlj'
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hlr : l < -l' := by
    by_contra! hle
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hle hFd.continuous.continuousOn
      (show (0 : ℝ) ∈ Icc (childSign θ C δ l) (childSign θ C δ (-l')) from ⟨hlF.le, hlF'.le⟩)
    have hcJ : c ∈ J := ‹J.OrdConnected›.out hrJ hlJ hc
    rcases hc.1.eq_or_lt with e | e
    · rw [← e] at hc0; linarith
    · linarith [neg_of_deriv_pos hFd hFz hcJ hc0 hrJ e]
  obtain ⟨c, hc, hc0⟩ := intermediate_value_Ioo hlr.le hFd.continuous.continuousOn
    (show (0 : ℝ) ∈ Ioo (childSign θ C δ l) (childSign θ C δ (-l')) from ⟨hlF, hlF'⟩)
  have hcJ : c ∈ J := ‹J.OrdConnected›.out hlJ hrJ (Ioo_subset_Icc_self hc)
  have hFneg : ∀ t ∈ J, t < c → childSign θ C δ t < 0 := fun t ht h =>
    neg_of_deriv_pos hFd hFz hcJ hc0 ht h
  have hFpos : ∀ t ∈ J, c < t → 0 < childSign θ C δ t := fun t ht h => by
    have hJ' : (Neg.neg ⁻¹' J).OrdConnected :=
      ‹J.OrdConnected›.preimage_anti fun _ _ h => neg_le_neg h
    have := neg_of_deriv_pos (s := Neg.neg ⁻¹' J) (f := fun x => -childSign θ C δ (-x))
      ((hFd.comp differentiable_neg).neg) (fun x hx h0 => ?_) (c := -c)
      (by simpa using hcJ) (by simp [hc0]) (t := -t) (by simpa using ht) (neg_lt_neg h)
    · simpa using this
    · rw [deriv.fun_neg, deriv_comp_neg, neg_neg]
      exact hFz _ hx (neg_eq_zero.1 h0)
  -- the chart
  obtain ⟨m, hm, hm', hmp⟩ := exists_increasing_through 4 ![-2, -1, 0, 1, 2] ![L, l, c, -l', -L']
    (Fin.strictMono_iff_lt_succ.2 fun
      | 0 => (by norm_num : (-2 : ℝ) < -1)
      | 1 => (by norm_num : (-1 : ℝ) < 0)
      | 2 => (by norm_num : (0 : ℝ) < 1)
      | 3 => (by norm_num : (1 : ℝ) < 2))
    (Fin.strictMono_iff_lt_succ.2 fun
      | 0 => hLa.trans hal
      | 1 => hc.1
      | 2 => hc.2
      | 3 => neg_lt_neg (hLa'.trans hal'))
  have hmono : StrictMono m := strictMono_of_deriv_pos hm'
  obtain ⟨em2, em1, e0, ep1, ep2⟩ : m (-2) = L ∧ m (-1) = l ∧ m 0 = c ∧ m 1 = -l' ∧ m 2 = -L' :=
    ⟨hmp 0, hmp 1, hmp 2, hmp 3, hmp 4⟩
  have him : m '' Ioo (-2) 2 = Ioo L (-L') := by
    rw [← em2, ← ep2]
    exact Subset.antisymm (image_subset_iff.2 fun s hs => ⟨hmono hs.1, hmono hs.2⟩)
      (intermediate_value_Ioo (by norm_num) hm.continuous.continuousOn)
  have hmJ : ∀ s ∈ Ioo (-2 : ℝ) 2,
      m s ∈ Ioo (-2 : ℝ) 2 ∧ δ < 4 * gauge θ (m s) ∧ θ (m s) ∈ per := fun s hs =>
    (hJ _).2 (him.subset (mem_image_of_mem m hs))
  have hg : ∀ s ∈ Ioo (-2 : ℝ) 2, 0 < gauge θ (m s) := fun s hs => gauge_pos (hmJ s hs).2.2
  have hPge : ∀ t ∈ Icc l (-l'), 1 < childProfile θ τ δ t := fun t ht => by
    have ht2 : t ∈ Ioo (-2 : ℝ) 2 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have htj : θ t ∈ per := (‹J.OrdConnected›.out hlJ hrJ ht).2
    have h1 := hlθ t ht2 ht.1
    have h2 := hlθ' (-t) ⟨by linarith [ht2.2], by linarith [ht2.1]⟩ (le_neg.1 ht.2)
    rw [neg_neg] at h2
    push_cast at h2
    have hg10 : 10 * δ ≤ gauge θ t :=
      le_gauge (j := j) (by norm_num) hδ.le (by linarith) ⟨h1, by linarith⟩
    have hr : 1 + δ / gauge θ t ≤ 11 / 10 := by
      have : δ / gauge θ t ≤ 1 / 10 := by rw [div_le_iff₀ (gauge_pos htj)]; linarith
      linarith
    have hr0 : 0 < 1 + δ / gauge θ t := by have := gauge_pos htj; positivity
    have hG := one_lt_gapFactor hr0 hr
    rw [childProfile, gapProfile]
    obtain ⟨β, hβ, hβ0, hβ1⟩ : ∃ β, smoothTransition ((t ^ 2 - 9 / 25) * 8) = β ∧ 0 ≤ β ∧ β ≤ 1 :=
      ⟨_, rfl, smoothTransition.nonneg _, smoothTransition.le_one _⟩
    rw [hβ]
    rcases hβ0.eq_or_lt with e | e
    · rw [← e]; simpa using hG
    have ht9 : 9 / 25 < t ^ 2 := not_le.1 fun h => by
      rw [smoothTransition.zero_of_nonpos (by linarith)] at hβ; linarith
    have hτt := (hout t ht2 htj ht9).2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h3 : β < β * τ t / (1 + δ / gauge θ t) := by rw [lt_div_iff₀ hr0]; gcongr
    nlinarith [mul_nonneg (sub_nonneg.2 hβ1) (sub_nonneg.2 hG.le)]
  have hT : IsHandleProfile fun s => childProfile θ τ δ (m s) :=
    isHandleProfile_comp hθ hτ hm hm' (fun s hs => ⟨(hmJ s hs).1, hg s hs⟩) hδ em2 em1 ep1 ep2 hPge
      hLa hal hLa' hal' hlP hlP'
  refine ⟨m, _, hm, hm', hT, fun s hs => ?_, fun s hs => ?_, ?_, ?_, fun t ht htj htz => ?_⟩
  · obtain ⟨hms, hmd, hmp'⟩ := hmJ s hs
    refine ⟨hms, hmd, ?_, ?_, fun z hz => ?_⟩
    · rcases lt_trichotomy s 0 with h | rfl | h
      · exact iff_of_false (hFneg _ ⟨hms, hmp'⟩ (e0 ▸ hmono h)).not_gt h.not_gt
      · simp [e0, hc0]
      · exact iff_of_true (hFpos _ ⟨hms, hmp'⟩ (e0 ▸ hmono h)) h
    · rcases lt_trichotomy s 0 with h | rfl | h
      · exact iff_of_false (hFneg _ ⟨hms, hmp'⟩ (e0 ▸ hmono h)).ne h.ne
      · simp [e0, hc0]
      · exact iff_of_false (hFpos _ ⟨hms, hmp'⟩ (e0 ▸ hmono h)).ne' h.ne'
    · have hgs := hg s hs
      show δ ≤ gauge θ (m s) * _ ↔ 0 ≤ ‖z‖ ^ 2 - 1 + _
      rw [← div_le_iff₀' hgs]
      have := le_cappedHeight_iff (τ := τ) (t := m s) (z := z)
        (show 1 < 1 + δ / gauge θ (m s) by linarith [div_pos hδ hgs])
        (fun h9 => ⟨by linarith [(hout _ hms hmp' h9).1], fun h97 =>
          (hout _ hms hmp' h9).2 ⟨by nlinarith, by nlinarith⟩⟩) hz
      simpa [childProfile] using this
  · exact ⟨(em1 ▸ hl1).trans_lt (hmono hs.1), (hmono hs.2).trans_le (by rw [ep1]; linarith)⟩
  · rw [e0]
    exact exists_path hθ hC hδ ⟨hl1.trans_lt hc.1, by linarith [hc.2]⟩ hcJ.2
      (fun t ht htj => hFneg t ⟨ht, htj⟩) fun t ht htj => hFpos t ⟨ht, htj⟩
  · rw [him]
    exact Set.ext fun t => (hJ t).symm
  · rw [e0]
    rcases lt_trichotomy t c with h | h | h
    · exact absurd htz (hFneg t ⟨ht, htj⟩ h).ne
    · exact h.symm
    · exact absurd htz (hFpos t ⟨ht, htj⟩ h).ne'

/-- The charts and profiles of the children of a straight cap of small width on a handle: one for
each gap of the levels. -/
theorem exists_gapCharts {θ τ : ℝ → ℝ} (hθ : IsStraightAngle θ) (hτ : IsHandleProfile τ) {C : ℝ}
    (hC : 0 < C) :
    let g : ℝ → ℝ := fun t => Complex.normSq ((Circle.exp (θ t) : ℂ) - 1)
    let F : ℝ → ℝ → ℝ := fun δ t => g t ^ 2 * (C * t) - δ * Real.sin (θ t)
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ (n : ℕ) (m T : Fin n → ℝ → ℝ),
      (∀ i, ContDiff ℝ ∞ (m i) ∧ (∀ s, 0 < deriv (m i) s) ∧ IsHandleProfile (T i) ∧
        (∀ s ∈ Ioo (-2 : ℝ) 2, m i s ∈ Ioo (-2 : ℝ) 2 ∧ δ < 4 * g (m i s) ∧
          (0 < F δ (m i s) ↔ 0 < s) ∧ (F δ (m i s) = 0 ↔ s = 0) ∧
          ∀ z : ℂ, ‖z‖ ≤ 1 → (δ ≤ g (m i s) *
              cappedHeight τ ((Real.sqrt (1 + δ / g (m i s)) : ℂ) * z, m i s) ↔
            0 ≤ handleHeight (T i) (z, s))) ∧
        (∀ s ∈ Ioo (-1 : ℝ) 1, m i s ∈ Ioo (-1 : ℝ) 1) ∧
        ∃ a, (a = 0 ∨ Circle.exp (θ a) = 1) ∧ |a| < 1 ∧ (a = m i 0 → a = 0) ∧
          ∀ t ∈ uIoo a (m i 0), 0 < g t ∧ 0 < g t ^ 2 * (C * t) / Real.sin (θ t) ∧
            g t ^ 2 * (C * t) / Real.sin (θ t) ≤ δ) ∧
      Pairwise (Disjoint on fun i => m i '' Ioo (-2) 2) ∧
      (∀ t ∈ Ioo (-2 : ℝ) 2, 0 < g t → F δ t = 0 → ∃ i, m i 0 = t) ∧
      ∀ p ∈ wideBox, δ ≤ g p.2 * cappedHeight τ p → g p.2 * (‖p.1‖ ^ 2 - 1) < δ →
        p.2 ∈ ⋃ i, m i '' Ioo (-2) 2 := by
  intro g F
  have hπ := Real.two_pi_pos
  set j₀ := ⌊θ (-(1 / 2)) / (2 * π)⌋
  set j₁ := ⌊θ (1 / 2) / (2 * π)⌋
  have hgap : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j ∈ Icc j₀ j₁, _ :=
    ((finite_Icc j₀ j₁).eventually_all).2 fun j hj => exists_gap hθ hτ hC j
      (by
        have := (Int.lt_floor_add_one (θ (-(1 / 2)) / (2 * π)))
        rw [div_lt_iff₀ hπ] at this
        have : (j₀ : ℝ) ≤ j := Int.cast_le.2 hj.1
        nlinarith)
      (by
        have h := Int.floor_le (θ (1 / 2) / (2 * π))
        rw [le_div_iff₀ hπ] at h
        have : (j : ℝ) ≤ j₁ := Int.cast_le.2 hj.2
        refine lt_of_le_of_ne (by nlinarith) (hθ.ne_two_pi_mul (.inr (.inr rfl)) j).symm)
  have hside : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < gauge θ (-(1 / 2)) ∧ δ < gauge θ (1 / 2) := by
    have key : ∀ p, (p = -(1 / 2) ∨ p = 0 ∨ p = 1 / 2) → 0 < gauge θ p := fun p hp => by
      refine gauge_pos (j := ⌊θ p / (2 * π)⌋) ⟨lt_of_le_of_ne ?_ (hθ.ne_two_pi_mul hp _).symm, ?_⟩
      · have h := Int.floor_le (θ p / (2 * π)); rw [le_div_iff₀ hπ] at h; linarith
      · have h := Int.lt_floor_add_one (θ p / (2 * π)); rw [div_lt_iff₀ hπ] at h; linarith
    exact eventually_nhdsWithin_of_eventually_nhds
      ((eventually_lt_nhds (key _ (.inl rfl))).and (eventually_lt_nhds (key _ (.inr (.inr rfl)))))
  have hgg : g = gauge θ := funext fun t => normSq_exp_sub_one (θ t)
  have hF : ∀ δ t, F δ t = childSign θ C δ t := fun δ t => by simp only [F, hgg]; rfl
  filter_upwards [hgap, hside, eventually_mem_nhdsWithin] with δ hδgap ⟨hs0, hs1⟩ (hδ : 0 < δ)
  choose! m T hm hm' hT hs h1 ha him hzero using hδgap
  have hperiod : ∀ t, 0 < gauge θ t →
      ∃ j ∈ Icc j₀ j₁, θ t ∈ Ioo (2 * π * (j : ℝ)) (2 * π * (j + 1)) := fun t ht => by
    have hI := hθ.mem_range t
    refine ⟨⌊θ t / (2 * π)⌋, ⟨Int.floor_mono (by gcongr; exact hI.1),
      Int.floor_mono (by gcongr; exact hI.2)⟩, lt_of_le_of_ne ?_ fun e => ?_, ?_⟩
    · have h := Int.floor_le (θ t / (2 * π)); rw [le_div_iff₀ hπ] at h; linarith
    · rw [gauge, ← e, show 2 * π * ((⌊θ t / (2 * π)⌋ : ℤ) : ℝ) =
        ((⌊θ t / (2 * π)⌋ : ℤ) : ℝ) * (2 * π) by ring, cos_int_mul_two_pi] at ht
      linarith
    · have h := Int.lt_floor_add_one (θ t / (2 * π)); rw [div_lt_iff₀ hπ] at h; linarith
  set n := (j₁ - j₀ + 1).toNat
  have hmem : ∀ i : Fin n, j₀ + (i : ℤ) ∈ Icc j₀ j₁ := fun i => by
    have := i.isLt
    exact ⟨by omega, by omega⟩
  have hidx : ∀ j ∈ Icc j₀ j₁, ∃ i : Fin n, j₀ + (i : ℤ) = j := fun j hj =>
    ⟨⟨(j - j₀).toNat, by have := hj.1; have := hj.2; omega⟩, by have := hj.1; simp; omega⟩
  refine ⟨n, fun i => m (j₀ + (i : ℤ)), fun i => T (j₀ + (i : ℤ)), fun i => ?_,
    fun i i' hii => ?_, fun t ht ht0 hFt => ?_, fun p hp hle hlt => ?_⟩
  · simp only [hF, hgg]
    exact ⟨hm _ (hmem i), hm' _ (hmem i), hT _ (hmem i), hs _ (hmem i), h1 _ (hmem i),
      ha _ (hmem i)⟩
  · rw [onFun, him _ (hmem i), him _ (hmem i'), Set.disjoint_left]
    rintro t ⟨-, -, ha1, hb1⟩ ⟨-, -, ha2, hb2⟩
    refine hii (Fin.ext ?_)
    have h1' : ((j₀ + (i : ℤ) : ℤ) : ℝ) < ((j₀ + (i' : ℤ) : ℤ) : ℝ) + 1 :=
      lt_of_mul_lt_mul_left (ha1.trans hb2) hπ.le
    have h2' : ((j₀ + (i' : ℤ) : ℤ) : ℝ) < ((j₀ + (i : ℤ) : ℤ) : ℝ) + 1 :=
      lt_of_mul_lt_mul_left (ha2.trans hb1) hπ.le
    norm_cast at h1' h2'
    omega
  · rw [hgg] at ht0
    obtain ⟨j, hj, hjt⟩ := hperiod t ht0
    obtain ⟨i, rfl⟩ := hidx j hj
    exact ⟨i, hzero _ hj t ht hjt ((hF δ t).symm.trans hFt)⟩
  · rw [hgg] at hle hlt
    obtain ⟨hp1, hp2⟩ := hp
    set w := ‖p.1‖ ^ 2
    have hgp : 0 < gauge θ p.2 := by
      refine lt_of_le_of_ne (by rw [gauge]; linarith [cos_le_one (θ p.2)]) fun e => ?_
      rw [← e, zero_mul] at hle
      linarith
    obtain ⟨j, hj, hjt⟩ := hperiod p.2 hgp
    obtain ⟨i, rfl⟩ := hidx j hj
    refine mem_iUnion.2 ⟨i, (him _ hj).ge ⟨hp2, ?_, hjt⟩⟩
    by_contra! hd
    have hmid : p.2 ^ 2 < 1 / 4 := not_le.1 fun h => by
      rcases le_total p.2 0 with h0 | h0
      · rw [gauge, hθ.eq_of_le _ (by nlinarith)] at hd
        rw [gauge] at hs0
        linarith
      · rw [gauge, hθ.eq_of_ge _ (by nlinarith)] at hd
        rw [gauge] at hs1
        linarith
    rw [cappedHeight, smoothTransition.zero_of_nonpos (show (p.2 ^ 2 - 9 / 25) * 8 ≤ 0 by linarith),
      sub_zero, one_mul, zero_mul, zero_mul, add_zero] at hle
    rcases le_or_gt 4 w with h4 | h4
    · rw [capGain_eq_zero_iff.2 h4, add_zero] at hle
      linarith
    · have h3 : capLevel w < capLevel 4 := strictMono_capLevel h4
      rw [capLevel_apply, capLevel_apply, capGain_eq_zero_iff.2 le_rfl] at h3
      have := mul_lt_mul_of_pos_left (show w - 1 + capGain w < 3 by linarith) hgp
      linarith

end Canon.Sutured

end
