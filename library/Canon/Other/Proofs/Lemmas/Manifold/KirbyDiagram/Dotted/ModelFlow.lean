import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Dotted.ModelField

/-!
# The orbits of the model

In the open ball of radius `3` every orbit comes from the centre or from one of the zeros of a
pair; those from the zero of index two fill that pair's bowl, continued radially. Forwards every
orbit but the centre crosses the unit sphere once, or stays in the axis of a pair and tends to one
of its zeros.

## Main definitions

* `Canon.DottedModel.pairBowl j`: the bowl of a pair in `ℝ⁴`;
* `Canon.DottedModel.lowPair j`, `Canon.DottedModel.highPair j`: the zeros of index one and two.

## Main results

* `Canon.DottedModel.tendsto_atBot_trichotomy`: where orbits come from;
* `Canon.DottedModel.tendsto_atBot_highPair_iff`: those from the zero of index two;
* `Canon.DottedModel.exists_norm_eq_one_or`: where orbits go;
* `Canon.DottedModel.eq_of_norm_eq_one`: the sphere is crossed once.
-/

noncomputable section

open Set Filter Real Metric
open scoped ContDiff Topology

namespace Canon.DottedModel

open DottedBirth (Space shiftWidth)

variable {k : ℕ}

/-- The radius outside which the pairs change nothing. -/
def radialRadius : ℝ := exp (-(3 / 4))

theorem radialRadius_pos : 0 < radialRadius := exp_pos _

theorem radialRadius_lt_one : radialRadius < 1 := exp_lt_one_iff.2 (by norm_num)

/-- The zero of index one of a pair. -/
def lowPair (j : ℕ) : EuclideanSpace ℝ (Fin 4) := place j (1, 0, 0)

/-- The zero of index two of a pair. -/
def highPair (j : ℕ) : EuclideanSpace ℝ (Fin 4) := place j (-1, 0, 0)

/-- The bowl of a pair. -/
def pairBowl (j : ℕ) : Set (EuclideanSpace ℝ (Fin 4)) := place j '' DottedBirth.bowl pairRadius

/-- The coordinates `(z, v)` of the cylinder over the box. -/
def cylinder : Set Space := {p | p.2.1 ^ 2 ≤ 5 ∧ ‖p.2.2‖ ^ 2 ≤ pairRadius ^ 2 + 1}

theorem smul_place (j : ℕ) (p : Space) {c : ℝ} (hc : 0 < c) :
    c • place j p = place j (p.1 + log c, p.2.1, p.2.2) := by
  rw [place, place, smul_smul]
  congr 1
  rw [show p.1 + log c - 3 = log c + (p.1 - 3) by ring, exp_add, exp_log hc]

theorem field_zero : field k 0 = 0 := by
  rw [field_eq_radial fun j hj => ?_, smul_zero]
  obtain ⟨p, -, h⟩ := hj
  exact place_ne_zero _ p h

/-- A point where the field vanishes does not move. -/
theorem flow_eq_self {x : EuclideanSpace ℝ (Fin 4)} (hx : field k x = 0) (t : ℝ) :
    flow k t x = x :=
  eqOn_flow (γ := fun _ => x) (a := min t 0) (b := max t 0) (min_le_right _ _) (le_max_right _ _)
    (fun u _ => by rw [hx]; exact hasDerivAt_const u x) ⟨min_le_left _ _, le_max_left _ _⟩

theorem flow_ne_zero {x : EuclideanSpace ℝ (Fin 4)} (hx : x ≠ 0) (t : ℝ) : flow k t x ≠ 0 :=
  fun h => hx <| by
    rw [← flow_zero k x, ← neg_add_cancel t, flow_add, h, flow_eq_self field_zero]

theorem norm_flow_lt_three {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ < 3) (t : ℝ) :
    ‖flow k t x‖ < 3 := by
  by_contra! h
  have h0 : field k (flow k t x) = 0 := by
    rw [field_eq_radial_of_norm, fadeOut_eq_zero h, zero_smul]
    exact radialRadius_lt_one.trans (by linarith)
  have : x = flow k t x := by
    conv_lhs => rw [← flow_zero k x, ← neg_add_cancel t, flow_add, flow_eq_self h0]
  rw [← this] at h
  linarith

/-- Where the field is radial the squared length grows at the rate `2 · fadeOut`. -/
theorem hasDerivAt_normSq_flow {x : EuclideanSpace ℝ (Fin 4)} {t : ℝ}
    (h : field k (flow k t x) = fadeOut (flow k t x) • flow k t x) :
    HasDerivAt (fun u => ‖flow k u x‖ ^ 2) (2 * fadeOut (flow k t x) * ‖flow k t x‖ ^ 2) t := by
  refine (hasDerivAt_flow k x t).norm_sq.congr_deriv ?_
  rw [h, inner_smul_right, real_inner_self_eq_norm_sq]
  ring

theorem continuous_flow (x : EuclideanSpace ℝ (Fin 4)) : Continuous fun t => flow k t x :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_flow k x t).continuousAt

/-- Outside the radial radius the length does not decrease. -/
theorem le_norm_flow {x : EuclideanSpace ℝ (Fin 4)} (hx : radialRadius < ‖x‖) {t : ℝ}
    (ht : 0 ≤ t) : ‖x‖ ≤ ‖flow k t x‖ := by
  have key : Icc 0 t ⊆ {u | ‖x‖ ≤ ‖flow k u x‖} := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin
      ((isClosed_le continuous_const (continuous_flow x).norm).inter isClosed_Icc)
      (by simp [flow_zero]) fun u hu => ?_
    obtain ⟨hu1 : ‖x‖ ≤ ‖flow k u x‖, hu2⟩ := hu
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
      ((continuous_flow x (k := k)).norm.continuousAt.eventually
          (eventually_gt_nhds (hx.trans_le hu1)))
    filter_upwards [Ioo_mem_nhdsGT (show u < u + ε by linarith)] with w hw
    refine hu1.trans ?_
    have hm : MonotoneOn (fun s => ‖flow k s x‖ ^ 2) (Icc u w) := by
      have hd : ∀ s ∈ Icc u w, HasDerivAt (fun s => ‖flow k s x‖ ^ 2)
          (2 * fadeOut (flow k s x) * ‖flow k s x‖ ^ 2) s := fun s hs =>
        hasDerivAt_normSq_flow (field_eq_radial_of_norm (hball (by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2, hw.2])))
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc u w)
        (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hd s (interior_subset hs)).hasDerivWithinAt) fun s _ => ?_
      exact mul_nonneg (mul_nonneg zero_le_two (smoothTransition.nonneg _)) (sq_nonneg _)
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
      (hm (left_mem_Icc.2 hw.1.le) (right_mem_Icc.2 hw.1.le) hw.1.le)
  exact key (right_mem_Icc.2 ht)

/-- Where the field is radial along an orbit the direction is kept. -/
theorem direction_eq {x : EuclideanSpace ℝ (Fin 4)} (hx : x ≠ 0) {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, field k (flow k t x) = fadeOut (flow k t x) • flow k t x) :
    ‖flow k b x‖⁻¹ • flow k b x = ‖flow k a x‖⁻¹ • flow k a x := by
  have hd : ∀ t ∈ Icc a b, HasDerivAt (fun u => ‖flow k u x‖⁻¹ • flow k u x) 0 t := fun t ht => by
    have hn : (0 : ℝ) < ‖flow k t x‖ := norm_pos_iff.2 (flow_ne_zero hx t)
    have h1 : HasDerivAt (fun u => ‖flow k u x‖) (fadeOut (flow k t x) * ‖flow k t x‖) t := by
      refine HasDerivAt.congr_of_eventuallyEq
        (((hasDerivAt_normSq_flow (h t ht)).sqrt (pow_ne_zero 2 hn.ne')).congr_deriv ?_)
        (Eventually.of_forall fun u => (sqrt_sq (norm_nonneg _)).symm)
      rw [sqrt_sq hn.le]
      field_simp
    refine ((h1.fun_inv hn.ne').smul (hasDerivAt_flow k x t)).congr_deriv ?_
    rw [h t ht, smul_smul, ← add_smul]
    convert zero_smul ℝ _
    field_simp
    ring
  exact constant_of_has_deriv_right_zero (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt) b (right_mem_Icc.2 hab)

/-- Over no pair the flow is radial. -/
theorem flow_eq_smul {x : EuclideanSpace ℝ (Fin 4)} (hx : x ≠ 0)
    (h : ∀ j : Fin k, x ∉ place j '' cylinder) (t : ℝ) : ∃ c : ℝ, 0 < c ∧ flow k t x = c • x := by
  set T := {t : ℝ | ‖flow k t x‖⁻¹ • flow k t x = ‖x‖⁻¹ • x}
  have hclosed : IsClosed T := isClosed_eq
    (((continuous_flow x).norm.inv₀ fun t => norm_ne_zero_iff.2 (flow_ne_zero hx t)).smul
      (continuous_flow x)) continuous_const
  have hopen : IsOpen T := by
    refine isOpen_iff_mem_nhds.2 fun t (ht : _ = _) => ?_
    have hoff : ∀ j : Fin k, flow k t x ∉ place j '' box := fun j ⟨p, hp, he⟩ => h j <| by
      have hn := norm_pos_iff.2 hx
      have hm := norm_pos_iff.2 (flow_ne_zero (k := k) hx t)
      have e : (‖x‖ / ‖flow k t x‖) • place j p = x := by
        rw [he, div_eq_mul_inv, ← smul_smul, ht, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
      rw [smul_place j p (div_pos hn hm)] at e
      exact ⟨(p.1 + log (‖x‖ / ‖flow k t x‖), p.2.1, p.2.2), ⟨hp.2.1, hp.2.2⟩, e⟩
    have hev : ∀ᶠ u in 𝓝 t, ∀ j : Fin k, flow k u x ∉ place j '' box :=
      eventually_all.2 fun j => (continuous_flow x).continuousAt.eventually
        ((isClosed_image_box j).isOpen_compl.eventually_mem (hoff j))
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    filter_upwards [Metric.ball_mem_nhds t hε] with u hu
    have hseg : ∀ s ∈ Icc (min t u) (max t u),
        field k (flow k s x) = fadeOut (flow k s x) • flow k s x := fun s hs =>
      field_eq_radial (hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hu
        rw [Real.dist_eq, abs_lt]
        rcases le_total t u with h | h
        · rw [min_eq_left h, max_eq_right h] at hs; constructor <;> linarith [hs.1, hs.2]
        · rw [min_eq_right h, max_eq_left h] at hs; constructor <;> linarith [hs.1, hs.2]))
    have := direction_eq hx (min_le_max) hseg
    rcases le_total t u with h | h
    · rw [min_eq_left h, max_eq_right h] at this
      exact this.trans ht
    · rw [min_eq_right h, max_eq_left h] at this
      exact this.symm.trans ht
  have hT : T = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, by simp [T, flow_zero]⟩
  have ht : ‖flow k t x‖⁻¹ • flow k t x = ‖x‖⁻¹ • x := (hT ▸ mem_univ t : t ∈ T)
  refine ⟨‖flow k t x‖ * ‖x‖⁻¹, mul_pos (norm_pos_iff.2 (flow_ne_zero hx t))
    (inv_pos.2 (norm_pos_iff.2 hx)), ?_⟩
  rw [← smul_smul, ← ht, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (flow_ne_zero hx t)),
    one_smul]

/-- Backwards every orbit in the ball gets into the unit ball. -/
theorem exists_norm_le_one {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ < 3) :
    ∃ T ≤ 0, ‖flow k T x‖ ≤ 1 := by
  by_contra! h
  set T : ℝ := -(‖x‖ ^ 2 / (2 * fadeOut x)) with hT
  have hT0 : T ≤ 0 := neg_nonpos.2 (div_nonneg (sq_nonneg _) (mul_nonneg zero_le_two
    (fadeOut_pos hx).le))
  have hd : ∀ t ≤ 0, HasDerivAt (fun u => ‖flow k u x‖ ^ 2)
      (2 * fadeOut (flow k t x) * ‖flow k t x‖ ^ 2) t := fun t ht =>
    hasDerivAt_normSq_flow (field_eq_radial_of_norm (radialRadius_lt_one.trans (h t ht)))
  have hm : MonotoneOn (fun u => ‖flow k u x‖ ^ 2 - 2 * fadeOut x * u) (Icc T 0) := by
    have hd' : ∀ u ∈ Icc T 0, HasDerivAt (fun u => ‖flow k u x‖ ^ 2 - 2 * fadeOut x * u)
        (2 * fadeOut (flow k u x) * ‖flow k u x‖ ^ 2 - 2 * fadeOut x) u := fun u hu =>
      ((hd u hu.2).sub ((hasDerivAt_id u).const_mul (2 * fadeOut x))).congr_deriv (by simp)
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc T 0)
      (fun u hu => (hd' u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hd' u (interior_subset hu)).hasDerivWithinAt) fun u hu => ?_
    have hu := interior_subset hu
    have hle : ‖flow k u x‖ ≤ ‖x‖ := by
      simpa [← flow_add, flow_zero] using le_norm_flow (k := k)
        (radialRadius_lt_one.trans (h u hu.2)) (neg_nonneg.2 hu.2)
    have hf : fadeOut x ≤ fadeOut (flow k u x) := smoothTransition.monotone
      (by linarith [pow_le_pow_left₀ (norm_nonneg _) hle 2])
    have h1 : 1 ≤ ‖flow k u x‖ ^ 2 := one_le_pow₀ (h u hu.2).le
    nlinarith [fadeOut_pos hx]
  have := hm (left_mem_Icc.2 hT0) (right_mem_Icc.2 hT0) hT0
  simp only [flow_zero, mul_zero, sub_zero] at this
  have h1 : 1 < ‖flow k T x‖ ^ 2 := one_lt_pow₀ (h T hT0) two_ne_zero
  have h2 : 2 * fadeOut x * T = -‖x‖ ^ 2 := by
    rw [hT, mul_neg, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero (fadeOut_pos hx).ne')]
  linarith

/-- Backwards from the unit ball the flow is a pair's, or radial. -/
theorem flow_place_nonpos (j : Fin k) {p : Space} (hp : p ∈ cylinder) (hy : p.1 ≤ 18 / 5) {t : ℝ}
    (ht : t ≤ 0) : flow k t (place j p) = place j (DottedBirth.flow pairRadius t p) :=
  flow_place j ht le_rfl hp.1 hp.2 (fun _ hu =>
    (DottedBirth.height_le_max pairRadius p hu.2).trans (max_le hy (by norm_num))) ⟨le_rfl, ht⟩

/-- In the unit ball the backward limit is the centre or a zero of a pair. -/
theorem tendsto_atBot_of_norm_le_one {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ ≤ 1) :
    Tendsto (fun t => flow k t x) atBot (𝓝 0) ∨
      (∃ j : Fin k, Tendsto (fun t => flow k t x) atBot (𝓝 (lowPair j))) ∨
      ∃ j : Fin k, Tendsto (fun t => flow k t x) atBot (𝓝 (highPair j)) ∧ x ∈ pairBowl j := by
  rcases eq_or_ne x 0 with rfl | hx0
  · exact .inl (by simp [flow_eq_self field_zero])
  by_cases hcyl : ∃ j : Fin k, x ∈ place j '' cylinder
  · obtain ⟨j, p, hp, rfl⟩ := hcyl
    have hy : p.1 ≤ 18 / 5 := by
      rw [norm_place, exp_le_one_iff] at hx
      linarith
    have he : (fun t => place j (DottedBirth.flow pairRadius t p)) =ᶠ[atBot]
        fun t => flow k t (place j p) :=
      (eventually_le_atBot 0).mono fun t ht => (flow_place_nonpos j hp hy ht).symm
    have hc : Continuous (place (j : ℕ)) := (contDiff_place j).continuous
    rcases DottedBirth.tendsto_atBot_trichotomy pairRadius pairRadius_pos p with h | h | ⟨h, -, -⟩
    · refine .inl (Tendsto.congr' he (tendsto_zero_iff_norm_tendsto_zero.2 ?_))
      simp only [norm_place]
      exact tendsto_exp_atBot.comp (tendsto_atBot_add_const_right _ (-3) h)
    · exact .inr (.inl ⟨j, ((hc.tendsto _).comp h).congr' he⟩)
    · exact .inr (.inr ⟨j, ((hc.tendsto _).comp h).congr' he, p, h, rfl⟩)
  · refine .inl (tendsto_zero_iff_norm_tendsto_zero.2 ?_)
    push Not at hcyl
    have hd : ∀ t ≤ 0, ‖flow k t x‖ ≤ exp t := by
      intro t ht
      have hrad : ∀ s, field k (flow k s x) = fadeOut (flow k s x) • flow k s x := fun s => by
        obtain ⟨c, hc, e⟩ := flow_eq_smul (k := k) hx0 hcyl s
        refine field_eq_radial fun j ⟨q, hq, hq'⟩ => hcyl j ?_
        have e' : c⁻¹ • place j q = x := by rw [hq', e, inv_smul_smul₀ hc.ne']
        rw [smul_place j q (inv_pos.2 hc)] at e'
        exact ⟨(q.1 + log c⁻¹, q.2.1, q.2.2), ⟨hq.2.1, hq.2.2⟩, e'⟩
      have hle : ∀ s ≤ 0, ‖flow k s x‖ ≤ 1 := fun s hs => by
        by_contra! h
        have := le_norm_flow (k := k) (radialRadius_lt_one.trans h) (neg_nonneg.2 hs)
        rw [← flow_add, neg_add_cancel, flow_zero] at this
        linarith
      have hd' : ∀ u ∈ Icc t 0,
          HasDerivAt (fun u => ‖flow k u x‖ ^ 2 * exp (-(2 * u))) 0 u := fun u hu => by
        refine ((hasDerivAt_normSq_flow (hrad u)).mul
          (((hasDerivAt_id u).const_mul 2).fun_neg.exp)).congr_deriv ?_
        rw [fadeOut_eq_one ((hle u hu.2).trans (by norm_num))]
        simp
        ring
      have h := constant_of_has_deriv_right_zero
        (fun u hu => (hd' u hu).continuousAt.continuousWithinAt)
        (fun u hu => (hd' u (Ico_subset_Icc_self hu)).hasDerivWithinAt) 0 (right_mem_Icc.2 ht)
      simp [flow_zero] at h
      have h1 : ‖flow k t x‖ ^ 2 = ‖x‖ ^ 2 * exp t ^ 2 := by
        rw [h, mul_assoc, pow_two (exp t), ← exp_add, ← exp_add,
          show -(2 * t) + (t + t) = 0 by ring, exp_zero, mul_one]
      refine (sq_le_sq₀ (norm_nonneg _) (exp_pos _).le).1 ?_
      rw [h1]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)
    exact squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _)
      ((eventually_le_atBot 0).mono hd) tendsto_exp_atBot

/-- A bowl is vertical above the middle heights. -/
theorem mem_bowl_of_high {R : ℝ} (hR : 0 < R) {p : Space} (h : p ∈ DottedBirth.bowl R)
    (hp : 3 ≤ p.1) {y : ℝ} (hy : 3 ≤ y) : ((y, p.2.1, p.2.2) : Space) ∈ DottedBirth.bowl R := by
  rw [DottedBirth.mem_bowl_iff_profile R hR] at h ⊢
  rcases h with rfl | ⟨hz, t, ht, hv⟩
  · norm_num at hp
  have h0 : DottedBirth.profileHeight R 0 = -1 := (DottedBirth.profile_of_nonpos R hR.le le_rfl).1
  obtain ⟨T, hT, hT'⟩ := Filter.eventually_atTop.1
    ((DottedBirth.tendsto_profileHeight R hR).eventually_ge_atTop y) |>.imp
      fun T h => (⟨h (max T 0) (le_max_left _ _), le_max_right T 0⟩ :
        y ≤ DottedBirth.profileHeight R (max T 0) ∧ 0 ≤ max T 0)
  obtain ⟨u, -, hu⟩ := intermediate_value_Icc hT'
    (DottedBirth.contDiff_profileHeight R).continuous.continuousOn
    (show y ∈ Icc (DottedBirth.profileHeight R 0) _ from ⟨by linarith, hT⟩)
  refine .inr ⟨hz, u, hu.symm, ?_⟩
  rw [hv, DottedBirth.profileRadius_eq_rimRadius R hR (by linarith) (by nlinarith),
    DottedBirth.profileRadius_eq_rimRadius R hR (by linarith) (by nlinarith)]

theorem exists_flow_place_eq (j : ℕ) {p : Space} (hp : 3 ≤ p.1) {t : ℝ}
    (ht : 0 ≤ t) : ∃ y, p.1 ≤ y ∧ flow k t (place j p) = place j (y, p.2.1, p.2.2) := by
  have h0 : radialRadius < ‖place j p‖ := radialRadius_lt_one.trans_le
    ((norm_place j p).symm ▸ one_le_exp (by linarith))
  have hd := direction_eq (k := k) (place_ne_zero j p) ht fun u hu =>
    field_eq_radial_of_norm (h0.trans_le (le_norm_flow h0 hu.1))
  rw [flow_zero] at hd
  have hn : (0 : ℝ) < ‖flow k t (place j p)‖ := norm_pos_iff.2 (flow_ne_zero (place_ne_zero j p) t)
  have hn0 : 0 < ‖place j p‖ := h0.trans' radialRadius_pos
  refine ⟨p.1 + log (‖flow k t (place j p)‖ / ‖place j p‖), le_add_of_nonneg_right
    (log_nonneg ((one_le_div hn0).2 (le_norm_flow h0 ht))), ?_⟩
  rw [← smul_place j p (div_pos hn hn0), div_eq_mul_inv, ← smul_smul, ← hd, smul_smul,
    mul_inv_cancel₀ hn.ne', one_smul]

/-- A point of a pair above the middle heights comes down the same column. -/
theorem exists_flow_place_down (j : ℕ) {p : Space} (hp : 7 / 2 ≤ p.1) (hx : ‖place j p‖ < 3) :
    ∃ T ≤ 0, flow k T (place j p) = place j (7 / 2, p.2.1, p.2.2) := by
  obtain ⟨T₁, hT₁, h₁⟩ := exists_norm_le_one (k := k) hx
  have hc : exp (1 / 2) ∈ Icc ‖flow k T₁ (place j p)‖ ‖flow k 0 (place j p)‖ := by
    rw [flow_zero, norm_place]
    exact ⟨h₁.trans (one_le_exp (by norm_num)), exp_le_exp.2 (by linarith)⟩
  obtain ⟨T, hT, he : ‖flow k T (place j p)‖ = _⟩ :=
    intermediate_value_Icc hT₁ (continuous_flow _).norm.continuousOn hc
  have h0 : radialRadius < ‖flow k T (place j p)‖ :=
    he.symm ▸ radialRadius_lt_one.trans_le (one_le_exp (by norm_num))
  have hd := direction_eq (k := k) (place_ne_zero j p) hT.2 fun u hu => by
    refine field_eq_radial_of_norm (h0.trans_le ?_)
    have := le_norm_flow (k := k) h0 (sub_nonneg.2 hu.1)
    rwa [← flow_add, sub_add_cancel] at this
  rw [flow_zero, he] at hd
  refine ⟨T, hT.2, ?_⟩
  rw [← inv_smul_smul₀ (exp_pos (1 / 2)).ne' (flow k T (place j p)), smul_comm, ← hd,
    ← smul_assoc, smul_eq_mul, norm_place, ← exp_neg, ← exp_add,
    smul_place j p (exp_pos _), log_exp]
  norm_num
  ring_nf

theorem tendsto_flow_atBot_shift {x L : EuclideanSpace ℝ (Fin 4)} (T : ℝ) :
    Tendsto (fun t => flow k t (flow k T x)) atBot (𝓝 L) ↔
      Tendsto (fun t => flow k t x) atBot (𝓝 L) := by
  simp only [← flow_add]
  constructor
  · intro h
    simpa [Function.comp_def] using h.comp (tendsto_atBot_add_const_right atBot (-T) tendsto_id)
  · intro h
    exact h.comp (tendsto_atBot_add_const_right atBot T tendsto_id)

theorem highPair_injective : Function.Injective highPair := fun i j h =>
  eq_of_place_mem_column (mem_column_of_cylinder (p := (-1, 0, 0)) (by norm_num)
    (by simpa using (by positivity : (0 : ℝ) ≤ pairRadius ^ 2 + 1)))
    (mem_column_of_cylinder (by norm_num)
      (by simpa using (by positivity : (0 : ℝ) ≤ pairRadius ^ 2 + 1))) h

theorem lowPair_injective : Function.Injective lowPair := fun i j h =>
  eq_of_place_mem_column (mem_column_of_cylinder (p := (1, 0, 0)) (by norm_num)
    (by simpa using (by positivity : (0 : ℝ) ≤ pairRadius ^ 2 + 1)))
    (mem_column_of_cylinder (by norm_num)
      (by simpa using (by positivity : (0 : ℝ) ≤ pairRadius ^ 2 + 1))) h

theorem lowPair_ne_highPair (i j : ℕ) : lowPair i ≠ highPair j := fun h => by
  have := congrArg (fun x => log ‖x‖) h
  simp [lowPair, highPair, norm_place] at this
  norm_num at this

theorem pairBowl_subset_cylinder {R : ℝ} (hR : 0 < R) {p : Space} (h : p ∈ DottedBirth.bowl R) :
    p.2.1 ^ 2 ≤ 5 ∧ ‖p.2.2‖ ^ 2 ≤ R ^ 2 + 1 := by
  rcases (DottedBirth.mem_bowl_iff_profile R hR p).1 h with rfl | ⟨hz, t, -, hv⟩
  · simp; positivity
  · exact ⟨by simp [hz], hv ▸ DottedBirth.profileRadius_sq_le R hR t⟩

/-- In the ball every orbit comes from the centre or a zero of a pair. -/
theorem tendsto_atBot_trichotomy {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ < 3) :
    Tendsto (fun t => flow k t x) atBot (𝓝 0) ∨
      (∃ j : Fin k, Tendsto (fun t => flow k t x) atBot (𝓝 (lowPair j))) ∨
      ∃ j : Fin k, Tendsto (fun t => flow k t x) atBot (𝓝 (highPair j)) := by
  obtain ⟨T, -, hT⟩ := exists_norm_le_one (k := k) hx
  rcases tendsto_atBot_of_norm_le_one (k := k) hT with h | ⟨j, h⟩ | ⟨j, h, -⟩
  · exact .inl ((tendsto_flow_atBot_shift T).1 h)
  · exact .inr (.inl ⟨j, (tendsto_flow_atBot_shift T).1 h⟩)
  · exact .inr (.inr ⟨j, (tendsto_flow_atBot_shift T).1 h⟩)

/-- The orbits from the zero of index two fill the bowl. -/
theorem tendsto_atBot_highPair_iff {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ < 3) (j : Fin k) :
    Tendsto (fun t => flow k t x) atBot (𝓝 (highPair j)) ↔ x ∈ pairBowl j := by
  have hR := pairRadius_pos
  constructor
  · intro h
    obtain ⟨T, hT0, hT⟩ := exists_norm_le_one (k := k) hx
    have hh := (tendsto_flow_atBot_shift T).2 h
    rcases tendsto_atBot_of_norm_le_one (k := k) hT with h' | ⟨i, h'⟩ | ⟨i, h', p, hp, hpx⟩
    · exact absurd (tendsto_nhds_unique h' hh).symm (place_ne_zero _ _)
    · exact absurd (tendsto_nhds_unique h' hh) (lowPair_ne_highPair _ _)
    obtain rfl : i = j := Fin.ext (highPair_injective (tendsto_nhds_unique h' hh))
    have hx' : x = flow k (-T) (place i p) := by rw [hpx, ← flow_add, neg_add_cancel, flow_zero]
    have hcyl := pairBowl_subset_cylinder hR hp
    have hbowl : ∀ u, DottedBirth.flow pairRadius u p ∈ DottedBirth.bowl pairRadius := fun u =>
      (DottedBirth.flow_mem_bowl_iff pairRadius p u).2 hp
    have hy : p.1 ≤ 18 / 5 := by
      rw [← hpx, norm_place, exp_le_one_iff] at hT
      linarith
    by_cases hall : ∀ u ∈ Icc 0 (-T), (DottedBirth.flow pairRadius u p).1 ≤ 18 / 5
    · rw [hx', flow_place i le_rfl (neg_nonneg.2 hT0) hcyl.1 hcyl.2 hall
        (right_mem_Icc.2 (neg_nonneg.2 hT0))]
      exact ⟨_, hbowl _, rfl⟩
    push Not at hall
    obtain ⟨u, hu, hu'⟩ := hall
    have hy' : p.1 ≤ 7 / 2 := by
      rw [← hpx, norm_place, exp_le_one_iff] at hT
      linarith
    obtain ⟨u₀, hu₀, he : (DottedBirth.flow pairRadius u₀ p).1 = 7 / 2⟩ :=
      intermediate_value_Icc hu.1 (fun w _ =>
        (DottedBirth.hasDerivAt_height pairRadius p w).continuousAt.continuousWithinAt)
        (show (7 / 2 : ℝ) ∈ Icc _ _ from
          ⟨by simpa [DottedBirth.flow_zero] using hy', by linarith⟩)
    have hbelow : ∀ w ∈ Icc 0 u₀, (DottedBirth.flow pairRadius w p).1 ≤ 18 / 5 := fun w hw => by
      by_contra! h
      have := DottedBirth.height_add_le pairRadius p hw.2 (by nlinarith) (by linarith)
      linarith [hw.2]
    have e := flow_place i le_rfl hu₀.1 hcyl.1 hcyl.2 hbelow (right_mem_Icc.2 hu₀.1)
    obtain ⟨y, hy, e'⟩ := exists_flow_place_eq (k := k) i (t := -T - u₀) (by rw [he]; norm_num)
      (by linarith [hu₀.2, hu.2])
    rw [hx', show -T = -T - u₀ + u₀ by ring, flow_add, e, e']
    rw [he] at hy
    exact ⟨_, mem_bowl_of_high hR (hbowl u₀) (by rw [he]; norm_num) (by linarith), rfl⟩
  · rintro ⟨p, hp, rfl⟩
    have key : ∀ q ∈ DottedBirth.bowl pairRadius, q.1 ≤ 18 / 5 →
        Tendsto (fun t => flow k t (place j q)) atBot (𝓝 (highPair j)) := fun q hq hy =>
      (((contDiff_place j).continuous.tendsto _).comp hq).congr'
        ((eventually_le_atBot 0).mono fun t ht =>
          (flow_place_nonpos j (pairBowl_subset_cylinder hR hq) hy ht).symm)
    rcases le_or_gt p.1 (18 / 5) with hy | hy
    · exact key p hp hy
    obtain ⟨T, -, e⟩ := exists_flow_place_down (k := k) j (by linarith) hx
    refine (tendsto_flow_atBot_shift T).1 ?_
    rw [e]
    exact key _ (mem_bowl_of_high hR hp (by linarith) (by norm_num)) (by norm_num)

/-- Forwards an orbit reaches the unit sphere, or runs along the axis of a pair to one of its
zeros. -/
theorem exists_norm_eq_one_or {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ < 3) (hx0 : x ≠ 0) :
    (∃ t, ‖flow k t x‖ = 1) ∨ ∃ j : Fin k, ∃ p ∈ cylinder, x = place j p ∧ p.1 < 3 ∧ p.2.2 = 0 ∧
      (Tendsto (fun t => flow k t x) atTop (𝓝 (lowPair j)) ∨
        Tendsto (fun t => flow k t x) atTop (𝓝 (highPair j))) := by
  by_cases hbig : ∃ t, 1 ≤ ‖flow k t x‖
  · obtain ⟨t, ht⟩ := hbig
    obtain ⟨T, -, hT⟩ := exists_norm_le_one (k := k) (norm_flow_lt_three (k := k) hx t)
    rw [← flow_add] at hT
    obtain ⟨u, -, hu⟩ := intermediate_value_uIcc (a := T + t) (b := t)
      (continuous_flow x (k := k)).norm.continuousOn (Icc_subset_uIcc ⟨hT, ht⟩)
    exact .inl ⟨u, hu⟩
  push Not at hbig
  have hx1 : ‖x‖ < 1 := by simpa [flow_zero] using hbig 0
  by_cases hcyl : ∃ j : Fin k, x ∈ place j '' cylinder
  · obtain ⟨j, p, hp, rfl⟩ := hcyl
    have hy : p.1 < 3 := by rw [norm_place, exp_lt_one_iff] at hx1; linarith
    refine .inr ⟨j, p, hp, rfl, hy, ?_⟩
    have hall : ∀ t, 0 ≤ t → (DottedBirth.flow pairRadius t p).1 ≤ 18 / 5 := by
      by_contra! h
      obtain ⟨t, ht, h⟩ := h
      obtain ⟨u, hu, he : (DottedBirth.flow pairRadius u p).1 = 7 / 2⟩ :=
        intermediate_value_Icc ht (fun w _ =>
          (DottedBirth.hasDerivAt_height pairRadius p w).continuousAt.continuousWithinAt)
          (show (7 / 2 : ℝ) ∈ Icc _ _ from
            ⟨by simp [DottedBirth.flow_zero]; linarith, by linarith⟩)
      have hbelow : ∀ w ∈ Icc 0 u, (DottedBirth.flow pairRadius w p).1 ≤ 18 / 5 := fun w hw => by
        by_contra! h
        have := DottedBirth.height_add_le pairRadius p hw.2 (by nlinarith) (by linarith)
        linarith [hw.2]
      have := hbig u
      rw [flow_place j le_rfl hu.1 hp.1 hp.2 hbelow (right_mem_Icc.2 hu.1), norm_place, he,
        exp_lt_one_iff] at this
      norm_num at this
    have he : (fun t => place j (DottedBirth.flow pairRadius t p)) =ᶠ[atTop]
        fun t => flow k t (place j p) := (eventually_ge_atTop 0).mono fun t ht =>
      (flow_place j le_rfl ht hp.1 hp.2 (fun u hu => hall u hu.1) (right_mem_Icc.2 ht)).symm
    have hc : Continuous (place (j : ℕ)) := (contDiff_place j).continuous
    rcases DottedBirth.tendsto_atTop_trichotomy pairRadius pairRadius_pos p with h | ⟨hv, h⟩
    · obtain ⟨t, ht, ht'⟩ := ((h.eventually_gt_atTop (18 / 5)).and (eventually_ge_atTop 0)).exists
      exact absurd (hall t ht') (not_le.2 ht)
    · exact ⟨hv, h.imp (fun h => ((hc.tendsto _).comp h.2).congr' he)
        fun h => ((hc.tendsto _).comp h).congr' he⟩
  · push Not at hcyl
    exfalso
    have hd : ∀ t, HasDerivAt (fun u => ‖flow k u x‖ ^ 2) (2 * ‖flow k t x‖ ^ 2) t := fun t => by
      obtain ⟨c, hc, e⟩ := flow_eq_smul (k := k) hx0 hcyl t
      refine (hasDerivAt_normSq_flow (field_eq_radial fun j ⟨q, hq, hq'⟩ => hcyl j ?_)).congr_deriv
        (by rw [fadeOut_eq_one ((hbig t).le.trans one_le_two), mul_one])
      have e' : c⁻¹ • place j q = x := by rw [hq', e, inv_smul_smul₀ hc.ne']
      rw [smul_place j q (inv_pos.2 hc)] at e'
      exact ⟨(q.1 + log c⁻¹, q.2.1, q.2.2), ⟨hq.2.1, hq.2.2⟩, e'⟩
    set S := 1 / (2 * ‖x‖ ^ 2) with hS
    have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have hm : MonotoneOn (fun u => ‖flow k u x‖ ^ 2 - 2 * ‖x‖ ^ 2 * u) (Icc 0 S) := by
      have hd' : ∀ u, HasDerivAt (fun u => ‖flow k u x‖ ^ 2 - 2 * ‖x‖ ^ 2 * u)
          (2 * ‖flow k u x‖ ^ 2 - 2 * ‖x‖ ^ 2) u := fun u =>
        ((hd u).sub ((hasDerivAt_id u).const_mul (2 * ‖x‖ ^ 2))).congr_deriv (by simp)
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 S)
        (fun u _ => (hd' u).continuousAt.continuousWithinAt)
        (fun u _ => (hd' u).hasDerivWithinAt) fun u hu => ?_
      have hmono : Monotone fun u => ‖flow k u x‖ ^ 2 := monotone_of_deriv_nonneg
        (fun u => (hd u).differentiableAt) fun u => by rw [(hd u).deriv]; positivity
      have := hmono (interior_subset hu).1
      simp only [flow_zero] at this
      linarith
    have hS0 : 0 ≤ S := by positivity
    have := hm (left_mem_Icc.2 hS0) (right_mem_Icc.2 hS0) hS0
    simp only [flow_zero, mul_zero, sub_zero] at this
    have h1 : ‖flow k S x‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) (hbig S) two_ne_zero
    rw [hS, mul_one_div_cancel (by positivity)] at this
    linarith [pow_pos hn 2]

/-- The unit sphere is crossed at most once. -/
theorem eq_of_norm_eq_one {x : EuclideanSpace ℝ (Fin 4)} {s t : ℝ}
    (hs : ‖flow k s x‖ = 1) (ht : ‖flow k t x‖ = 1) : s = t := by
  wlog hst : s ≤ t generalizing s t
  · exact (this ht hs (le_of_not_ge hst)).symm
  by_contra hne
  have h0 : radialRadius < ‖flow k s x‖ := hs ▸ radialRadius_lt_one
  have hge : ∀ u ∈ Icc s t, 1 ≤ ‖flow k u x‖ := fun u hu => by
    have := le_norm_flow (k := k) h0 (sub_nonneg.2 hu.1)
    rwa [← flow_add, sub_add_cancel, hs] at this
  have hd : ∀ u ∈ Icc s t, HasDerivAt (fun u => ‖flow k u x‖ ^ 2)
      (2 * fadeOut (flow k u x) * ‖flow k u x‖ ^ 2) u := fun u hu =>
    hasDerivAt_normSq_flow (field_eq_radial_of_norm (radialRadius_lt_one.trans_le (hge u hu)))
  have hmono : MonotoneOn (fun u => ‖flow k u x‖ ^ 2) (Icc s t) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s t)
      (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hd u (interior_subset hu)).hasDerivWithinAt)
      fun u _ => mul_nonneg (mul_nonneg zero_le_two (smoothTransition.nonneg _)) (sq_nonneg _)
  have hle : ∀ u ∈ Icc s t, ‖flow k u x‖ ≤ 2 := fun u hu => by
    have := hmono hu (right_mem_Icc.2 hst) hu.2
    simp only [ht, one_pow] at this
    nlinarith [norm_nonneg (flow k u x)]
  have := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc s t)
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hd u (interior_subset hu)).hasDerivWithinAt)
    (fun u hu => by
      rw [fadeOut_eq_one (hle u (interior_subset hu))]
      nlinarith [hge u (interior_subset hu)])
    (left_mem_Icc.2 hst) (right_mem_Icc.2 hst) (lt_of_le_of_ne hst hne)
  simp only [hs, ht] at this
  exact lt_irrefl _ this

end Canon.DottedModel

end
