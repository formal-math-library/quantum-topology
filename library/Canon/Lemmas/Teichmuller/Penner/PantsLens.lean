/-
Lifts of a pants system with the same two ends.
-/
import Canon.Lemmas.Teichmuller.Penner.PantsLifts
import Canon.Lemmas.Teichmuller.Penner.PantsModel
import Canon.Lemmas.Teichmuller.Penner.PantsPlaneLine

/-!
# Lifts in one cone

In a coordinate of the half-plane in which every deck element with an orbit in a cone about the
imaginary axis is a dilation, two lifts in cones are one: an innermost lens between two of them
would be a disc over a piece with commuting deck elements. For the same reason one side of a lift
in a cone cannot consist of orbits of dilations only.

* `Teichmuller.exists_isArc_of_cone`: a lift in a cone is a crosscut from `-1` to `1`.
* `Teichmuller.range_eq_of_cone`: **two lifts in cones are one**.
* `Teichmuller.false_of_cone_side`: no such side.
-/

open UpperHalfPlane Topology Filter Set Metric
open scoped MatrixGroups

noncomputable section

namespace Teichmuller

/-- The closed disc of the crosscuts. -/
theorem horoCayley_image_subset_closedBall (A : Set ℍ) :
    horoCayley '' A ⊆ closedBall 0 1 := by
  rintro _ ⟨z, -, rfl⟩
  exact mem_closedBall_zero_iff.2 (norm_horoCayley_lt_one z).le

/-- The two ends lie in the closed disc. -/
theorem pair_subset_closedBall : ({-1, 1} : Set ℂ) ⊆ closedBall 0 1 := by
  rintro _ (rfl | rfl) <;> simp

/-- A point of the unit circle off a curve of the closed disc is outside the curve. -/
theorem mem_outside_of_norm_one {J : Set ℂ} (hJ : J ⊆ closedBall 0 1) {u : ℂ} (hu : ‖u‖ = 1)
    (huJ : u ∉ J) : u ∈ Jordan.outside J := by
  have hray : IsPreconnected ((fun r : ℝ => (r : ℂ) * u) '' Ici 1) :=
    isPreconnected_Ici.image _ (by fun_prop)
  refine Jordan.subset_outside_of_isPreconnected hray ?_ (a := (2 : ℝ) * u)
    ⟨2, show (1 : ℝ) ≤ 2 by norm_num, rfl⟩ (Jordan.compl_closedBall_subset_outside hJ ?_)
    ⟨1, show (1 : ℝ) ≤ 1 from le_rfl, by simp⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨r, hr, rfl⟩ hrJ
    rcases eq_or_lt_of_le (show (1 : ℝ) ≤ r from hr) with rfl | h
    · simp only [Complex.ofReal_one, one_mul] at hrJ
      exact huJ hrJ
    · have := mem_closedBall_zero_iff.1 (hJ hrJ)
      rw [norm_mul, Complex.norm_real, hu, mul_one, Real.norm_of_nonneg (by linarith)] at this
      linarith
  · simp [hu]

/-- The inside of a curve of the closed disc is in the open disc. -/
theorem inside_subset_range_horoCayley {J : Set ℂ} (hJ : J ⊆ closedBall 0 1) :
    Jordan.inside J ⊆ range horoCayley := by
  intro w hw
  have hlt : ‖w‖ < 1 := by
    by_contra h
    rcases eq_or_lt_of_le (not_lt.1 h) with h | h
    · exact disjoint_left.1 (Jordan.disjoint_inside_outside J) hw
        (mem_outside_of_norm_one hJ h.symm fun hwJ => disjoint_left.1 (Jordan.disjoint_inside J)
          hw hwJ)
    · exact disjoint_left.1 (Jordan.disjoint_inside_outside J) hw
        (Jordan.compl_closedBall_subset_outside hJ fun hmem =>
          (mem_closedBall_zero_iff.1 hmem).not_gt h)
  exact ⟨cayleyHomeomorph.symm ⟨w, mem_ball_zero_iff.2 hlt⟩,
    congrArg Subtype.val (cayleyHomeomorph.apply_symm_apply ⟨w, mem_ball_zero_iff.2 hlt⟩)⟩

/-- A real point goes to the unit circle. -/
theorem norm_div_ofReal_I (x : ℝ) :
    ‖((x : ℂ) - Complex.I) / ((x : ℂ) + Complex.I)‖ = 1 := by
  have e : (x : ℂ) - Complex.I = (starRingEnd ℂ) ((x : ℂ) + Complex.I) := by
    simp [sub_eq_add_neg]
  rw [norm_div, e, RCLike.norm_conj, div_self]
  exact norm_ne_zero_iff.2 fun h => by simpa using congrArg Complex.im h

/-- A point over which the vertical segment down to a free boundary point is free is outside. -/
theorem mem_outside_of_segment {J : Set ℂ} (hJ : J ⊆ closedBall 0 1) (z : ℍ)
    (hfree : ∀ u : ℍ, u.re = z.re → u.im ≤ z.im → horoCayley u ∉ J)
    (hend : ((z.re : ℂ) - Complex.I) / ((z.re : ℂ) + Complex.I) ∉ J) :
    horoCayley z ∈ Jordan.outside J := by
  set f : ℝ → ℂ := fun y => ((⟨z.re, y⟩ : ℂ) - Complex.I) / ((⟨z.re, y⟩ : ℂ) + Complex.I)
  have hne : ∀ y : ℝ, 0 ≤ y → (⟨z.re, y⟩ : ℂ) + Complex.I ≠ 0 := fun y hy h => by
    have := congrArg Complex.im h
    simp at this
    linarith
  have hf : ContinuousOn f (Icc 0 z.im) := by
    have hc : Continuous fun y : ℝ => (⟨z.re, y⟩ : ℂ) := by
      have e : (fun y : ℝ => (⟨z.re, y⟩ : ℂ)) = fun y : ℝ => (z.re : ℂ) + (y : ℂ) * Complex.I :=
        funext fun y => Complex.ext (by simp) (by simp)
      rw [e]
      fun_prop
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy => hne y hy.1
  have h0 : f 0 = ((z.re : ℂ) - Complex.I) / ((z.re : ℂ) + Complex.I) := by
    have e : (⟨z.re, 0⟩ : ℂ) = (z.re : ℂ) := Complex.ext (by simp) (by simp)
    simp only [f, e]
  have h1 : f z.im = horoCayley z := rfl
  rw [← h1]
  refine Jordan.subset_outside_of_isPreconnected (isPreconnected_Icc.image f hf) ?_
    (mem_image_of_mem f (left_mem_Icc.2 z.im_pos.le)) ?_
    (mem_image_of_mem f (right_mem_Icc.2 z.im_pos.le))
  · refine disjoint_left.2 ?_
    rintro _ ⟨y, hy, rfl⟩
    rcases eq_or_lt_of_le hy.1 with rfl | hy0
    · rw [h0]
      exact hend
    · exact hfree ⟨⟨z.re, y⟩, hy0⟩ rfl hy.2
  · rw [h0]
    exact mem_outside_of_norm_one hJ (norm_div_ofReal_I _) hend

/-- The point at infinity of a real number: it is an end only at the origin. -/
theorem horoCayley_real_notMem_pair {x : ℝ} (hx : x ≠ 0) :
    ((x : ℂ) - Complex.I) / ((x : ℂ) + Complex.I) ∉ ({-1, 1} : Set ℂ) := by
  have hne : (x : ℂ) + Complex.I ≠ 0 := fun h => by simpa using congrArg Complex.im h
  rintro (h | h)
  · rw [div_eq_iff hne] at h
    have := congrArg Complex.re h
    simp at this
    exact hx (by linarith)
  · rw [mem_singleton_iff, div_eq_iff hne] at h
    have := congrArg Complex.im h
    simp at this
    linarith

/-- The lower half of the unit circle. -/
def lowerSemicircle : Set ℂ :=
  (fun t : ℝ => (Circle.exp (Real.pi * (1 + t)) : ℂ)) '' Icc 0 1

/-- The lower half of the circle is an arc from `-1` to `1`. -/
theorem isArc_lowerSemicircle : Jordan.IsArc lowerSemicircle (-1) 1 := by
  refine ⟨_, by fun_prop, fun a ha b hb e => ?_, rfl, by simp, ?_⟩
  · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Subtype.ext e)
    have h1 : a = b + 2 * m := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
    have hm1 : (-1 : ℝ) < m := by linarith [ha.1, hb.2]
    have hm2 : (m : ℝ) < 1 := by linarith [ha.2, hb.1]
    have hm0 : m = 0 := by
      have h3 : (-1 : ℤ) < m := by exact_mod_cast hm1
      have h4 : m < 1 := by exact_mod_cast hm2
      omega
    rw [h1, hm0]
    simp
  · rw [show Real.pi * (1 + 1) = 2 * Real.pi by ring, Circle.exp_two_pi]
    rfl

/-- The lower half of the circle is in the closed lower half-plane, on the circle. -/
theorem norm_and_im_of_mem_lowerSemicircle {u : ℂ} (hu : u ∈ lowerSemicircle) :
    ‖u‖ = 1 ∧ u.im ≤ 0 := by
  obtain ⟨t, ht, rfl⟩ := hu
  refine ⟨Circle.norm_coe _, ?_⟩
  show (Circle.exp (Real.pi * (1 + t)) : ℂ).im ≤ 0
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, show Real.pi * (1 + t) = Real.pi * t + Real.pi
    by ring, Real.sin_add_pi, neg_nonpos]
  exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le ht.1)
    (mul_le_of_le_one_right Real.pi_pos.le ht.2)

variable {S : Type*} [TopologicalSpace S] [T2Space S] {Δ : Subgroup SL(2, ℝ)} {p : ℍ → S}
  {κ : Type*} [Finite κ] {c : κ → C(Circle, S)}

/-- A lift is injective. -/
theorem injective_lift (hp : IsUniformization Δ p) (hc : IsPantsSystem c) {i : κ} {l : C(ℝ, ℍ)}
    (hl : ∀ s, p (l s) = turns (c i) s) : Function.Injective l := by
  intro a b hab
  obtain ⟨N, hN, hNl⟩ := exists_deck_lift hp hl
  obtain ⟨k, rfl⟩ := exists_int_of_turns_eq (hc.1 i).injective a b (by rw [← hl, ← hl, hab])
  by_cases hk : k = 0
  · simp [hk]
  · exact absurd (hp.smul_eq_of_zpow hN hk (z := l a) (by rw [← hNl, ← hab]) (l a))
      (deck_smul_ne hp hc hl hN hNl (l a))

/-- The coordinate `Φ` is adapted: a deck element without fixed points with an orbit in a cone
about the imaginary axis is a dilation there. -/
def IsConeCoordinate (Δ : Subgroup SL(2, ℝ)) (Φ : ℍ ≃ₜ ℍ) : Prop :=
  ∀ γ ∈ Δ, (∀ z : ℍ, γ • z ≠ z) → ∀ (z : ℍ) (k : ℝ),
    (∀ n : ℤ, |(Φ (γ ^ n • z)).re| ≤ k * (Φ (γ ^ n • z)).im) →
      ∃ t : ℝ, t ≠ 0 ∧ ∀ w : ℍ, Φ (γ • w) = dil t • Φ w

/-- An element that is a dilation in a coordinate has its powers there. -/
theorem zpow_smul_coordinate {Φ : ℍ ≃ₜ ℍ} {N : SL(2, ℝ)} {t : ℝ}
    (h : ∀ w : ℍ, Φ (N • w) = dil t • Φ w) (n : ℤ) :
    ∀ w : ℍ, Φ (N ^ n • w) = dil (n * t) • Φ w := by
  induction n using Int.induction_on with
  | zero => intro w; simp [dil_zero]
  | succ k ih =>
    intro w
    rw [zpow_add_one, mul_smul, ih, h, ← mul_smul, ← dil_add]
    push_cast
    ring_nf
  | pred k ih =>
    intro w
    have e : Φ (N⁻¹ • w) = dil (-t) • Φ w := by
      have := h (N⁻¹ • w)
      rw [smul_inv_smul] at this
      rw [this, ← mul_smul, ← dil_add, neg_add_cancel, dil_zero, one_smul]
    rw [zpow_sub_one, mul_smul, ih, e, ← mul_smul, ← dil_add]
    push_cast
    ring_nf

omit [Finite κ] [T2Space S] in
/-- A lift whose deck element is a dilation in a coordinate lies in a cone there. -/
theorem exists_cone_of_dil {Φ : ℍ ≃ₜ ℍ} {l : C(ℝ, ℍ)} {N : SL(2, ℝ)}
    (hNl : ∀ (n : ℤ) (s : ℝ), l (s + n) = N ^ n • l s) {t : ℝ}
    (hN : ∀ w : ℍ, Φ (N • w) = dil t • Φ w) :
    ∃ k : ℝ, ∀ z ∈ range l, |(Φ z).re| ≤ k * (Φ z).im := by
  obtain ⟨k, hk⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (f := fun s => (Φ (l s)).re / (Φ (l s)).im) ((UpperHalfPlane.continuous_re.comp
      (Φ.continuous.comp l.continuous)).div (UpperHalfPlane.continuous_im.comp
        (Φ.continuous.comp l.continuous)) fun s => (Φ (l s)).im_ne_zero).continuousOn
  refine ⟨k, ?_⟩
  rintro _ ⟨s, rfl⟩
  have h := hk (Int.fract s) ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (Φ _).im_pos, div_le_iff₀ (Φ _).im_pos] at h
  rw [← Int.fract_add_floor s, hNl, zpow_smul_coordinate hN, dil_smul_re, dil_smul_im, abs_mul,
    Real.abs_exp]
  exact (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans_eq (by ring)

omit [Finite κ] [T2Space S] in
/-- The height of a line moved along itself by a dilation grows exponentially. -/
theorem exists_im_bounds_of_periodic {m : ℝ → ℍ} (hm : Continuous m) {t : ℝ}
    (hper : ∀ (n : ℤ) (s : ℝ), m (s + n) = dil (n * t) • m s) : ∃ B : ℝ, ∀ s,
      Real.exp (2 * t * s - B) ≤ (m s).im ∧ (m s).im ≤ Real.exp (2 * t * s + B) := by
  set f : ℝ → ℝ := fun s => Real.log (m s).im - 2 * t * s
  have hf : Continuous f :=
    ((UpperHalfPlane.continuous_im.comp hm).log fun s => (m s).im_ne_zero).sub (by fun_prop)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  have hfB : ∀ s, |f s| ≤ B := fun s => by
    have e : f s = f (Int.fract s) := by
      conv_lhs => rw [← Int.fract_add_floor s]
      simp only [f]
      rw [hper, dil_smul_im, Real.log_mul (Real.exp_pos _).ne' (m _).im_ne_zero, Real.log_exp]
      ring
    rw [e]
    exact hB _ ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
  refine ⟨B, fun s => ?_⟩
  have := abs_le.1 (hfB s)
  rw [← Real.le_log_iff_exp_le (m s).im_pos, ← Real.log_le_iff_le_exp (m s).im_pos]
  simp only [f] at this
  constructor <;> linarith

omit [Finite κ] [T2Space S] in
/-- A line moved along itself by a dilation inside a cone runs from `0` to infinity. -/
theorem tendsto_horoCayley_of_periodic {m : ℝ → ℍ} (hm : Continuous m) {t : ℝ} (ht : 0 < t)
    (hper : ∀ (n : ℤ) (s : ℝ), m (s + n) = dil (n * t) • m s) {k : ℝ}
    (hk : ∀ s, |(m s).re| ≤ k * (m s).im) :
    Tendsto (fun s => horoCayley (m s)) atBot (𝓝 (-1)) ∧
      Tendsto (fun s => horoCayley (m s)) atTop (𝓝 1) := by
  obtain ⟨B, him⟩ := exists_im_bounds_of_periodic hm hper
  constructor
  · refine tendsto_horoCayley_neg_one (squeeze_zero_norm (a := fun s =>
      (|k| + 1) * Real.exp (2 * t * s + B)) (fun s => ?_) ?_)
    · refine (Complex.norm_le_abs_re_add_abs_im _).trans (le_trans ?_
        (mul_le_mul_of_nonneg_left (him s).2 (by positivity : (0 : ℝ) ≤ |k| + 1)))
      rw [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, abs_of_pos (m s).im_pos, add_mul, one_mul]
      exact add_le_add_left ((hk s).trans
        (mul_le_mul_of_nonneg_right (le_abs_self k) (m s).im_pos.le)) _
    · simpa using ((Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_right _ B
        (tendsto_id.const_mul_atBot (show 0 < 2 * t by positivity)))).const_mul (|k| + 1))
  · refine tendsto_horoCayley_one (tendsto_atTop_mono (fun s => ?_)
      (Real.tendsto_exp_atTop.comp (tendsto_atTop_add_const_right _ (-B)
        (tendsto_id.const_mul_atTop (show 0 < 2 * t by positivity)))))
    refine le_trans ((him s).1.trans' ?_) ((le_abs_self _).trans (Complex.abs_im_le_norm _))
    simp [sub_eq_add_neg]

omit [Finite κ] [T2Space S] in
/-- With its ends such a line is a crosscut of the disc, and it meets the height `1`. -/
theorem isArc_of_periodic {m : ℝ → ℍ} (hm : Continuous m) (hinj : Function.Injective m) {t : ℝ}
    (ht : 0 < t) (hper : ∀ (n : ℤ) (s : ℝ), m (s + n) = dil (n * t) • m s) {k : ℝ}
    (hk : ∀ s, |(m s).re| ≤ k * (m s).im) :
    Jordan.IsArc (horoCayley '' range m ∪ {-1, 1}) (-1) 1 ∧ ∃ s, (m s).im = 1 := by
  obtain ⟨hbot, htop⟩ := tendsto_horoCayley_of_periodic hm ht hper hk
  obtain ⟨B, him⟩ := exists_im_bounds_of_periodic hm hper
  refine ⟨isArc_horoCayley_line hm hinj hbot htop, ?_⟩
  obtain ⟨a, ha⟩ : ∃ a, (m a).im < 1 := ⟨(-B - 1) / (2 * t), (him _).2.trans_lt (by
    rw [Real.exp_lt_one_iff, mul_div_cancel₀ _ (by positivity)]
    linarith)⟩
  obtain ⟨b, hb⟩ : ∃ b, 1 < (m b).im := ⟨(B + 1) / (2 * t), lt_of_lt_of_le (by
    rw [Real.one_lt_exp_iff, mul_div_cancel₀ _ (by positivity)]
    linarith) (him _).1⟩
  exact mem_range_of_exists_le_of_exists_ge (UpperHalfPlane.continuous_im.comp hm) ⟨a, ha.le⟩
    ⟨b, hb.le⟩

/-- **A lift in a cone is a crosscut.** With the two ends it is an arc from `-1` to `1`, and it
meets the height `1`. -/
theorem exists_isArc_of_cone (hp : IsUniformization Δ p) (hc : IsPantsSystem c) {Φ : ℍ ≃ₜ ℍ}
    (hΦ : IsConeCoordinate Δ Φ) {i : κ} {l : C(ℝ, ℍ)} (hl : ∀ s, p (l s) = turns (c i) s)
    {k : ℝ} (hk : ∀ z ∈ range l, |(Φ z).re| ≤ k * (Φ z).im) :
    Jordan.IsArc (horoCayley '' (Φ '' range l) ∪ {-1, 1}) (-1) 1 ∧
      ∃ z ∈ range l, (Φ z).im = 1 := by
  obtain ⟨N, hN, hNl⟩ := exists_deck_lift hp hl
  obtain ⟨t, ht, hNt⟩ := hΦ N hN (deck_smul_ne hp hc hl hN hNl) (l 0) k fun n =>
    hk _ ⟨0 + n, hNl n 0⟩
  rw [← range_comp]
  rcases lt_or_gt_of_ne ht with ht | ht
  · obtain ⟨harc, s, hs⟩ := isArc_of_periodic (m := fun s => Φ (l (-s))) (t := -t) (k := k)
      (Φ.continuous.comp (l.continuous.comp continuous_neg))
      (Φ.injective.comp ((injective_lift hp hc hl).comp neg_injective)) (neg_pos.2 ht)
      (fun n s => by
        rw [show -(s + n) = -s + ((-n : ℤ) : ℝ) by push_cast; ring, hNl,
          zpow_smul_coordinate hNt]
        push_cast
        ring_nf)
      fun s => hk _ (mem_range_self _)
    refine ⟨?_, _, mem_range_self (-s), hs⟩
    rwa [show range (fun s => Φ (l (-s))) = range (Φ ∘ l) from
      neg_surjective.range_comp (Φ ∘ l)] at harc
  · obtain ⟨harc, s, hs⟩ := isArc_of_periodic (m := fun s => Φ (l s)) (t := t) (k := k)
      (Φ.continuous.comp l.continuous) (Φ.injective.comp (injective_lift hp hc hl)) ht
      (fun n s => by rw [hNl, zpow_smul_coordinate hNt]) fun s => hk _ (mem_range_self _)
    exact ⟨harc, _, mem_range_self s, hs⟩

omit [Finite κ] [T2Space S] in
/-- The part of the half-plane inside a curve of the disc that meets the open disc only over the
curves of the system is a disc bounded over the curves. -/
theorem exists_region {Φ : ℍ ≃ₜ ℍ} {J : Set ℂ} (hJ : Jordan.IsJordanCurve J)
    (hJd : J ⊆ closedBall 0 1)
    (hU : ∀ z : ℍ, horoCayley (Φ z) ∈ J → p z ∈ ⋃ i, range (c i)) :
    ∃ R : Set ℍ, (∀ z, z ∈ R ↔ horoCayley (Φ z) ∈ Jordan.inside J) ∧ IsOpen R ∧
      IsSimplyConnected R ∧ ∀ z ∈ frontier R, p z ∈ ⋃ i, range (c i) := by
  set h : ℍ → ℂ := fun z => horoCayley (Φ z)
  have hemb : IsEmbedding h :=
    (IsEmbedding.subtypeVal.comp cayleyHomeomorph.isEmbedding).comp Φ.isEmbedding
  refine ⟨h ⁻¹' Jordan.inside J, fun z => Iff.rfl, hJ.isOpen_inside.preimage hemb.continuous, ?_,
    fun z hz => hU z ?_⟩
  · rw [← hemb.isSimplyConnected_image, image_preimage_eq_inter_range, inter_eq_left.2]
    · exact isSimplyConnected_inside hJ
    · intro w hw
      obtain ⟨u, rfl⟩ := inside_subset_range_horoCayley hJd hw
      exact ⟨Φ.symm u, by simp [h]⟩
  · have := hemb.continuous.frontier_preimage_subset _ hz
    rwa [mem_preimage, hJ.frontier_inside] at this

omit [Finite κ] [T2Space S] in
/-- A point of the open disc is neither end. -/
theorem horoCayley_notMem_pair (z : ℍ) : horoCayley z ∉ ({-1, 1} : Set ℂ) := by
  rintro (h | h) <;>
  · have := norm_horoCayley_lt_one z
    rw [h] at this
    simp at this

/-- **Two lifts in cones are one.** -/
theorem range_eq_of_cone (hp : IsUniformization Δ p) (hc : IsPantsSystem c) {Φ : ℍ ≃ₜ ℍ}
    (hΦ : IsConeCoordinate Δ Φ) {i j : κ} {l m : C(ℝ, ℍ)} (hl : ∀ s, p (l s) = turns (c i) s)
    (hm : ∀ s, p (m s) = turns (c j) s) {k k' : ℝ}
    (hk : ∀ z ∈ range l, |(Φ z).re| ≤ k * (Φ z).im)
    (hk' : ∀ z ∈ range m, |(Φ z).re| ≤ k' * (Φ z).im) : range l = range m := by
  by_contra hne
  set K := max k k'
  have hcone : ∀ {k₀ : ℝ}, k₀ ≤ K → ∀ {z : ℍ}, |(Φ z).re| ≤ k₀ * (Φ z).im →
      |(Φ z).re| ≤ K * (Φ z).im := fun hle z h =>
    h.trans (mul_le_mul_of_nonneg_right hle (Φ z).im_pos.le)
  set A : Set ℍ → Set ℂ := fun L => horoCayley '' (Φ '' L) ∪ {-1, 1}
  -- the other lifts of the wider cone
  set F := {L : Set ℍ | L ≠ range l ∧ ∃ (a : κ) (q : C(ℝ, ℍ)), (∀ s, p (q s) = turns (c a) s) ∧
    range q = L ∧ ∀ z ∈ L, |(Φ z).re| ≤ K * (Φ z).im}
  have hF : F.Finite := by
    have hseg : IsCompact {w : ℍ | |w.re| ≤ K ∧ 1 ≤ w.im ∧ w.im ≤ 1} := isCompact_box K one_pos 1
    refine (finite_lifts_meeting hp hc (hseg.image Φ.symm.continuous)).subset ?_
    rintro _ ⟨-, a, q, hq, rfl, hqK⟩
    obtain ⟨z, hz, hz1⟩ := (exists_isArc_of_cone hp hc hΦ hq hqK).2
    refine ⟨a, q, hq, rfl, z, hz, Φ z, ⟨?_, hz1.ge, hz1.le⟩, Φ.symm_apply_apply z⟩
    simpa [hz1] using hqK z hz
  obtain ⟨L, ⟨hLne, a, q, hq, rfl, hqK⟩, hmin⟩ := hF.exists_minimalFor
    (fun L => Jordan.inside (A (range l) ∪ A L)) _
    ⟨range m, Ne.symm hne, j, m, hm, rfl, fun z hz => hcone (le_max_right _ _) (hk' z hz)⟩
  have hlK : ∀ z ∈ range l, |(Φ z).re| ≤ K * (Φ z).im := fun z hz =>
    hcone (le_max_left _ _) (hk z hz)
  have hAl := (exists_isArc_of_cone hp hc hΦ hl hk).1
  have hAq := (exists_isArc_of_cone hp hc hΦ hq hqK).1
  have hdisj : ∀ {b b' : κ} {u v : C(ℝ, ℍ)}, (∀ s, p (u s) = turns (c b) s) →
      (∀ s, p (v s) = turns (c b') s) → range u ≠ range v → Disjoint (range u) (range v) := by
    intro b b' u v hu hv huv
    refine disjoint_left.2 ?_
    rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
    exact huv (range_eq_of_lift_eq hp hc hu hv ht.symm)
  have hAint : A (range l) ∩ A (range q) = {-1, 1} := by
    refine Subset.antisymm ?_ (subset_inter subset_union_right subset_union_right)
    rintro w ⟨⟨_, ⟨u, hu, rfl⟩, rfl⟩ | hw, hw'⟩
    · rcases hw' with ⟨_, ⟨v, hv, rfl⟩, e⟩ | hw'
      · rw [Φ.injective (injective_horoCayley e)] at hv
        exact absurd hv (disjoint_left.1 (hdisj hl hq (Ne.symm hLne)) hu)
      · exact hw'
    · exact hw
  set J := A (range l) ∪ A (range q)
  have hJ : Jordan.IsJordanCurve J := hAl.isJordanCurve_union hAq.symm hAint
  have hJd : J ⊆ closedBall 0 1 := union_subset
    (union_subset (horoCayley_image_subset_closedBall _) pair_subset_closedBall)
    (union_subset (horoCayley_image_subset_closedBall _) pair_subset_closedBall)
  have hJmem : ∀ {z : ℍ}, horoCayley (Φ z) ∈ J → z ∈ range l ∨ z ∈ range q := by
    rintro z ((⟨_, ⟨u, hu, rfl⟩, e⟩ | h) | (⟨_, ⟨u, hu, rfl⟩, e⟩ | h))
    · exact Or.inl (Φ.injective (injective_horoCayley e) ▸ hu)
    · exact absurd h (horoCayley_notMem_pair _)
    · exact Or.inr (Φ.injective (injective_horoCayley e) ▸ hu)
    · exact absurd h (horoCayley_notMem_pair _)
  have hJcone : ∀ z : ℍ, horoCayley (Φ z) ∈ J → |(Φ z).re| ≤ K * (Φ z).im := fun z hz =>
    (hJmem hz).elim (hlK z) (hqK z)
  -- the lens is in the cone
  have hin : ∀ z : ℍ, horoCayley (Φ z) ∈ Jordan.inside J → |(Φ z).re| ≤ K * (Φ z).im := by
    intro z hz
    by_contra hzK
    rw [not_le] at hzK
    have hK0 : 0 ≤ K := by
      have := (abs_nonneg _).trans (hlK _ (mem_range_self 0))
      exact nonneg_of_mul_nonneg_left this (Φ _).im_pos
    refine disjoint_left.1 (Jordan.disjoint_inside_outside J) hz
      (mem_outside_of_segment hJd (Φ z) (fun u hure huim huJ => ?_) ?_)
    · have := hJcone (Φ.symm u) (by rwa [Φ.apply_symm_apply])
      rw [Φ.apply_symm_apply, hure] at this
      nlinarith
    · have hx : (Φ z).re ≠ 0 := fun e => by
        rw [e, abs_zero] at hzK
        nlinarith [(Φ z).im_pos]
      rintro ((⟨v, -, e⟩ | h) | (⟨v, -, e⟩ | h))
      · exact (norm_horoCayley_lt_one v).ne (by rw [e]; exact norm_div_ofReal_I _)
      · exact horoCayley_real_notMem_pair hx h
      · exact (norm_horoCayley_lt_one v).ne (by rw [e]; exact norm_div_ofReal_I _)
      · exact horoCayley_real_notMem_pair hx h
  obtain ⟨R, hR, hRo, hRsc, hRfr⟩ := exists_region (p := p) (c := c) hJ hJd fun z hz => by
    rcases hJmem hz with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · exact mem_iUnion.2 ⟨i, _, (hl s).symm⟩
    · exact mem_iUnion.2 ⟨a, _, (hq s).symm⟩
  have hfree : ∀ z ∈ R, p z ∉ ⋃ i, range (c i) := by
    intro z hz hpz
    obtain ⟨b, r, hr, hzr⟩ := exists_lift_of_mem hp hpz
    have hzJ : horoCayley (Φ z) ∉ J := fun h =>
      disjoint_left.1 (Jordan.disjoint_inside J) ((hR z).1 hz) h
    have hne₁ : range r ≠ range l := fun e =>
      hzJ (Or.inl (Or.inl (mem_image_of_mem _ (mem_image_of_mem _ (e ▸ hzr)))))
    have hne₂ : range r ≠ range q := fun e =>
      hzJ (Or.inr (Or.inl (mem_image_of_mem _ (mem_image_of_mem _ (e ▸ hzr)))))
    have hsub : horoCayley '' (Φ '' range r) ⊆ Jordan.inside J := by
      refine Jordan.subset_inside_of_isPreconnected (((isPreconnected_range r.continuous).image _
        Φ.continuous.continuousOn).image _ continuous_horoCayley.continuousOn) ?_
        (mem_image_of_mem _ (mem_image_of_mem _ hzr)) ((hR z).1 hz)
      refine disjoint_left.2 ?_
      rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩ huJ
      rcases hJmem huJ with h | h
      · exact disjoint_left.1 (hdisj hr hl hne₁) hu h
      · exact disjoint_left.1 (hdisj hr hq hne₂) hu h
    have hrK : ∀ u ∈ range r, |(Φ u).re| ≤ K * (Φ u).im := fun u hu =>
      hin u (hsub (mem_image_of_mem _ (mem_image_of_mem _ hu)))
    have hAr := (exists_isArc_of_cone hp hc hΦ hr hrK).1
    obtain ⟨-, -, -, heq⟩ := Jordan.inside_eq_union_of_crosscut hJ hAl hAq rfl hAint hAr
      (union_subset_union hsub Subset.rfl)
    have hsub' : Jordan.inside (A (range l) ∪ A (range r)) ⊆ Jordan.inside J := by
      rw [heq]
      exact subset_union_left.trans subset_union_left
    have hzin := hmin ⟨hne₁, b, r, hr, rfl, hrK⟩ hsub' ((hR z).1 hz)
    exact disjoint_left.1 (Jordan.disjoint_inside _) hzin
      (Or.inr (Or.inl (mem_image_of_mem _ (mem_image_of_mem _ hzr))))
  refine false_of_commutative_disc hp hc hRo hRsc hfree hRfr fun γ hγ δ hδ hγR hδR w => ?_
  have hdil : ∀ g ∈ Δ, (∃ z ∈ R, g • z ∈ R) → ∃ t : ℝ, ∀ u : ℍ, Φ (g • u) = dil t • Φ u := by
    rintro g hg ⟨z, hz, hgz⟩
    by_cases hfix : ∃ u : ℍ, g • u = u
    · obtain ⟨u, hu⟩ := hfix
      exact ⟨0, fun v => by rw [hp.smul_eq_of_fix hg hu, dil_zero, one_smul]⟩
    · obtain ⟨t, -, ht⟩ := hΦ g hg (not_exists.1 hfix) z K fun n => hin _ ((hR _).1
        (smul_mem_of_mem hp hRo hRsc.isPathConnected.isConnected.isPreconnected hfree hRfr hg hz
          hgz n))
      exact ⟨t, ht⟩
  obtain ⟨s, hs⟩ := hdil γ hγ hγR
  obtain ⟨t, ht⟩ := hdil δ hδ hδR
  refine Φ.injective ?_
  rw [hs, ht, ht, hs, ← mul_smul, ← mul_smul, ← dil_add, ← dil_add, add_comm]

/-- **No side of a lift carries dilations only.** A lift in a cone has no side all of whose orbits
belong to dilations. -/
theorem false_of_cone_side (hp : IsUniformization Δ p) (hc : IsPantsSystem c) {Φ : ℍ ≃ₜ ℍ}
    (hΦ : IsConeCoordinate Δ Φ)
    (hside : ∀ γ ∈ Δ, (∀ z : ℍ, γ • z ≠ z) → ∀ (z : ℍ) (k : ℝ),
      (∀ n : ℤ, -(k * (Φ (γ ^ n • z)).im) ≤ (Φ (γ ^ n • z)).re) →
        ∃ t : ℝ, t ≠ 0 ∧ ∀ w : ℍ, Φ (γ • w) = dil t • Φ w)
    {i : κ} {l : C(ℝ, ℍ)} (hl : ∀ s, p (l s) = turns (c i) s) {k : ℝ}
    (hk : ∀ z ∈ range l, |(Φ z).re| ≤ k * (Φ z).im) : False := by
  set A := horoCayley '' (Φ '' range l) ∪ {-1, 1}
  set J := A ∪ lowerSemicircle
  have hA : Jordan.IsArc A (-1) 1 := (exists_isArc_of_cone hp hc hΦ hl hk).1
  have hint : A ∩ lowerSemicircle = {-1, 1} := by
    refine Subset.antisymm ?_ (subset_inter subset_union_right ?_)
    · rintro w ⟨⟨u, -, rfl⟩ | hw, hw'⟩
      · exact absurd (norm_and_im_of_mem_lowerSemicircle hw').1 (norm_horoCayley_lt_one u).ne
      · exact hw
    · rintro w (rfl | rfl)
      · exact isArc_lowerSemicircle.left_mem
      · exact isArc_lowerSemicircle.right_mem
  have hJ : Jordan.IsJordanCurve J := hA.isJordanCurve_union isArc_lowerSemicircle.symm hint
  have hJd : J ⊆ closedBall 0 1 := union_subset
    (union_subset (horoCayley_image_subset_closedBall _) pair_subset_closedBall)
    fun w hw => mem_closedBall_zero_iff.2 (norm_and_im_of_mem_lowerSemicircle hw).1.le
  have hJmem : ∀ {z : ℍ}, horoCayley (Φ z) ∈ J → z ∈ range l := by
    rintro z ((⟨_, ⟨u, hu, rfl⟩, e⟩ | h) | h)
    · exact Φ.injective (injective_horoCayley e) ▸ hu
    · exact absurd h (horoCayley_notMem_pair _)
    · exact absurd (norm_and_im_of_mem_lowerSemicircle h).1 (norm_horoCayley_lt_one _).ne
  have hk0 : 0 ≤ k :=
    nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hk _ (mem_range_self 0))) (Φ _).im_pos
  have hin : ∀ z : ℍ, horoCayley (Φ z) ∈ Jordan.inside J → -(k * (Φ z).im) ≤ (Φ z).re := by
    intro z hz
    by_contra hzk
    rw [not_le] at hzk
    have hx : (Φ z).re < 0 := hzk.trans_le (neg_nonpos.2 (mul_nonneg hk0 (Φ z).im_pos.le))
    refine disjoint_left.1 (Jordan.disjoint_inside_outside J) hz
      (mem_outside_of_segment hJd (Φ z) (fun u hure huim huJ => ?_) ?_)
    · have := hk _ (hJmem (z := Φ.symm u) (by rwa [Φ.apply_symm_apply]))
      rw [Φ.apply_symm_apply, hure, abs_of_neg hx] at this
      nlinarith
    · rintro ((⟨v, -, e⟩ | h) | h)
      · exact (norm_horoCayley_lt_one v).ne (by rw [e]; exact norm_div_ofReal_I _)
      · exact horoCayley_real_notMem_pair hx.ne h
      · have h' := (norm_and_im_of_mem_lowerSemicircle h).2
        rw [Complex.div_im, ← sub_div] at h'
        refine h'.not_gt (div_pos ?_ (Complex.normSq_pos.2 fun e => ?_))
        · simp
          linarith
        · simpa using congrArg Complex.im e
  obtain ⟨R, hR, hRo, hRsc, hRfr⟩ := exists_region (p := p) (c := c) hJ hJd fun z hz => by
    obtain ⟨s, rfl⟩ := hJmem hz
    exact mem_iUnion.2 ⟨i, _, (hl s).symm⟩
  have hfree : ∀ z ∈ R, p z ∉ ⋃ i, range (c i) := by
    intro z hz hpz
    obtain ⟨b, r, hr, hzr⟩ := exists_lift_of_mem hp hpz
    have hzl : z ∉ range l := fun h => disjoint_left.1 (Jordan.disjoint_inside J) ((hR z).1 hz)
      (Or.inl (Or.inl (mem_image_of_mem _ (mem_image_of_mem _ h))))
    have hne : range r ≠ range l := fun e => hzl (e ▸ hzr)
    have hsub : horoCayley '' (Φ '' range r) ⊆ Jordan.inside J := by
      refine Jordan.subset_inside_of_isPreconnected (((isPreconnected_range r.continuous).image _
        Φ.continuous.continuousOn).image _ continuous_horoCayley.continuousOn) ?_
        (mem_image_of_mem _ (mem_image_of_mem _ hzr)) ((hR z).1 hz)
      refine disjoint_left.2 ?_
      rintro _ ⟨_, ⟨u, ⟨s, rfl⟩, rfl⟩, rfl⟩ huJ
      obtain ⟨s', hs'⟩ := hJmem huJ
      exact hne (range_eq_of_lift_eq hp hc hr hl hs'.symm)
    obtain ⟨N, hN, hNr⟩ := exists_deck_lift hp hr
    obtain ⟨t, -, ht⟩ := hside N hN (deck_smul_ne hp hc hr hN hNr) (r 0) k fun n =>
      hin _ (hsub (mem_image_of_mem _ (mem_image_of_mem _ ⟨0 + n, hNr n 0⟩)))
    obtain ⟨k', hk'⟩ := exists_cone_of_dil hNr ht
    exact hne (range_eq_of_cone hp hc hΦ hr hl hk' hk)
  refine false_of_commutative_disc hp hc hRo hRsc hfree hRfr fun γ hγ δ hδ hγR hδR w => ?_
  have hdil : ∀ g ∈ Δ, (∃ z ∈ R, g • z ∈ R) → ∃ t : ℝ, ∀ u : ℍ, Φ (g • u) = dil t • Φ u := by
    rintro g hg ⟨z, hz, hgz⟩
    by_cases hfix : ∃ u : ℍ, g • u = u
    · obtain ⟨u, hu⟩ := hfix
      exact ⟨0, fun v => by rw [hp.smul_eq_of_fix hg hu, dil_zero, one_smul]⟩
    · obtain ⟨t, -, ht⟩ := hside g hg (not_exists.1 hfix) z k fun n => hin _ ((hR _).1
        (smul_mem_of_mem hp hRo hRsc.isPathConnected.isConnected.isPreconnected hfree hRfr hg hz
          hgz n))
      exact ⟨t, ht⟩
  obtain ⟨s, hs⟩ := hdil γ hγ hγR
  obtain ⟨t, ht⟩ := hdil δ hδ hδR
  refine Φ.injective ?_
  rw [hs, ht, ht, hs, ← mul_smul, ← mul_smul, ← dil_add, ← dil_add, add_comm]

end Teichmuller
