import Canon.Other.Proofs.Lemmas.Analysis.WindowCutoff
import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.FreeSegment
import Canon.Other.Proofs.Lemmas.Knot.Framing
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.WindowFamily

/-!
# Straightening a component at a point

A component of a framed link is isotopic to one that near a given parameter is its tangent line,
run at constant speed, with any given constant framing that is not tangent. Away from the tangent
point the changed part stays off the normal plane there.

## Main results

* `Canon.SpatialFramedLink.exists_isIsotopicVia_straight`
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff RealInnerProductSpace

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

lemma windowProfile_eq_one {a : ℝ} (h : |a| ≤ 1 / 2) : windowProfile a = 1 :=
  windowProfile.one_of_mem_closedBall (by simpa [windowProfile] using h)

lemma windowProfile_zero_of_one_le {a : ℝ} (h : 1 ≤ |a|) : windowProfile a = 0 :=
  windowProfile.zero_of_le_dist (by simpa [windowProfile] using h)

/-- A field supported in a window about `s`, continued periodically. -/
def windowField (s w : ℝ) (d : ℝ → E3) : ℝ → E3 := fun t =>
  periodize (fun a => windowProfile (a / w) • d a) (t - s)

variable {s w : ℝ} {d : ℝ → E3}

lemma windowProfile_smul_eq_zero (hw : 0 < w) {a : ℝ} (h : w ≤ |a|) :
    windowProfile (a / w) • d a = 0 := by
  rw [windowProfile_zero_of_one_le (by rwa [abs_div, abs_of_pos hw, one_le_div hw]), zero_smul]

lemma contDiff_windowField (hw : 0 < w) (hw' : w < 1 / 2) (hd : ContDiff ℝ ∞ d) :
    ContDiff ℝ ∞ (windowField s w d) :=
  (periodize.contDiff hw' ((windowProfile.contDiff.comp (contDiff_id.div_const w)).smul hd)
    fun _ => windowProfile_smul_eq_zero hw).comp (contDiff_id.sub contDiff_const)

lemma periodic_windowField : Periodic (windowField s w d) 1 := fun t => by
  simp only [windowField, add_sub_right_comm]
  exact periodize.periodic _

lemma windowField_eq (hw : 0 < w) (hw' : w < 1 / 2) {t : ℝ} {n : ℤ} (h : |t - s - n| ≤ 1 / 2) :
    windowField s w d t = windowProfile ((t - s - n) / w) • d (t - s - n) :=
  periodize.eq_sub hw' (fun _ => windowProfile_smul_eq_zero hw) h

/-- Off the window the field vanishes. -/
lemma windowField_eq_zero (hw : 0 < w) (hw' : w < 1 / 2) {t : ℝ}
    (h : ∀ n : ℤ, w ≤ |t - s - n|) : windowField s w d t = 0 := by
  rw [windowField_eq hw hw' (n := round (t - s)) (abs_sub_round _),
    windowProfile_smul_eq_zero hw (h _)]

/-- The difference of the tangent line at `s` and the curve. -/
def tangentDefect (γ : ℝ → E3) (s a : ℝ) : E3 := γ s + a • deriv γ s - γ (s + a)

/-- The family that moves a window of a curve onto its tangent line. -/
def lineFamily (γ : ℝ → E3) (s w u t : ℝ) : E3 :=
  γ t + Real.smoothTransition u • windowField s w (tangentDefect γ s) t

variable {γ : ℝ → E3} {w₀ δ : ℝ}

lemma contDiff_tangentDefect (hγ : ContDiff ℝ ∞ γ) : ContDiff ℝ ∞ (tangentDefect γ s) :=
  (contDiff_const.add (contDiff_id.smul contDiff_const)).sub
    (hγ.comp (contDiff_const.add contDiff_id))

lemma hasDerivAt_tangentDefect (hγ : ContDiff ℝ ∞ γ) (a : ℝ) :
    HasDerivAt (tangentDefect γ s) (deriv γ s - deriv γ (s + a)) a := by
  have h1 : HasDerivAt (fun a : ℝ => γ s + a • deriv γ s) (deriv γ s) a := by
    simpa using ((hasDerivAt_id a).smul_const (deriv γ s)).const_add (γ s)
  exact h1.sub ((hγ.differentiable (by simp) (s + a)).hasDerivAt.comp_const_add s a)

lemma norm_tangentDefect_le (hγ : ContDiff ℝ ∞ γ) (hw₀ : 0 ≤ w₀)
    (h : ∀ a, |a| ≤ w₀ → ‖deriv γ (s + a) - deriv γ s‖ ≤ δ) {a : ℝ} (ha : |a| ≤ w₀) :
    ‖tangentDefect γ s a‖ ≤ δ * |a| := by
  simpa [tangentDefect] using (convex_Icc (-w₀) w₀).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := tangentDefect γ s) (fun b _ => (hasDerivAt_tangentDefect hγ b).hasDerivWithinAt)
    (fun b hb => by rw [norm_sub_rev]; exact h b (abs_le.2 hb))
    (x := 0) (by simp [hw₀]) (y := a) (abs_le.1 ha)

lemma abs_bump_mul_le (u a : ℝ) : |Real.smoothTransition u * windowProfile a| ≤ 1 := by
  rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg u), abs_of_nonneg windowProfile.nonneg]
  exact mul_le_one₀ (Real.smoothTransition.le_one u) windowProfile.nonneg windowProfile.le_one

lemma lineFamily_eq (hw : 0 < w) (hw' : w < 1 / 2) (hper : Periodic γ 1) (u : ℝ) {t : ℝ} {n : ℤ}
    (h : |t - s - n| ≤ 1 / 2) :
    lineFamily γ s w u t = γ (s + (t - s - n)) +
      (Real.smoothTransition u * windowProfile ((t - s - n) / w)) •
        tangentDefect γ s (t - s - n) := by
  simp only [lineFamily, windowField_eq hw hw' h, smul_smul]
  rw [show s + (t - s - n) = t - n by ring]
  congr 1
  simpa using (hper.sub_int_mul_eq n (x := t)).symm

lemma lineFamily_add (hw : 0 < w) (hw' : w < 1 / 2) (hper : Periodic γ 1) (u : ℝ) {a : ℝ}
    (h : |a| ≤ 1 / 2) : lineFamily γ s w u (s + a) = γ (s + a) +
      (Real.smoothTransition u * windowProfile (a / w)) • tangentDefect γ s a := by
  simpa using lineFamily_eq hw hw' hper u (t := s + a) (s := s) (n := 0)
    (show |s + a - s - ((0 : ℤ) : ℝ)| ≤ 1 / 2 by simpa using h)

lemma lineFamily_of_notMem (hw : 0 < w) (hw' : w < 1 / 2) (u : ℝ) {t : ℝ}
    (h : ∀ n : ℤ, w ≤ |t - s - n|) : lineFamily γ s w u t = γ t := by
  simp [lineFamily, windowField_eq_zero hw hw' h]

lemma norm_windowField_tangentDefect_le (hw : 0 < w) (hw' : w < 1 / 2) (hδ : 0 ≤ δ) (hww : w ≤ w₀)
    (hsmall : ∀ a, |a| ≤ w₀ → ‖tangentDefect γ s a‖ ≤ δ * |a|) (u t : ℝ) :
    ‖Real.smoothTransition u • windowField s w (tangentDefect γ s) t‖ ≤ δ * w := by
  simp only [windowField_eq hw hw' (abs_sub_round (t - s)), smul_smul]
  rcases le_total w |t - s - round (t - s)| with h | h
  · rw [windowProfile_zero_of_one_le (by rwa [abs_div, abs_of_pos hw, one_le_div hw]), mul_zero, zero_smul,
      norm_zero]
    positivity
  · rw [norm_smul, Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (norm_nonneg _) (abs_bump_mul_le u _)).trans ?_
    exact (hsmall _ (h.trans hww)).trans (mul_le_mul_of_nonneg_left h hδ)

/-- Near the parameter the velocity of every stage is close to that of the tangent line. -/
lemma norm_deriv_lineFamily_le (hγ : ContDiff ℝ ∞ γ) (hper : Periodic γ 1) (hw : 0 < w)
    (hw' : w < 1 / 2) (hw₀ : w₀ < 1 / 2) {K : ℝ} (hK : ∀ a, ‖deriv windowProfile a‖ ≤ K)
    (hδ : 0 ≤ δ) (hnear : ∀ a, |a| ≤ w₀ → ‖deriv γ (s + a) - deriv γ s‖ ≤ δ)
    (hsmall : ∀ a, |a| ≤ w₀ → ‖tangentDefect γ s a‖ ≤ δ * |a|) (u : ℝ) {a : ℝ} (ha : |a| ≤ w₀) :
    ‖deriv (lineFamily γ s w u) (s + a) - deriv γ s‖ ≤ (2 + K) * δ := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  set c := Real.smoothTransition u
  have he : lineFamily γ s w u =ᶠ[𝓝 (s + a)]
      fun t => γ t + (c * windowProfile ((t - s) / w)) • tangentDefect γ s (t - s) := by
    have : ∀ᶠ t in 𝓝 (s + a), |t - s| < 1 / 2 :=
      ((continuous_id.sub continuous_const).abs.continuousAt).eventually_lt_const
        (show |s + a - s| < 1 / 2 by rw [add_sub_cancel_left]; linarith)
    filter_upwards [this] with t ht
    simpa using lineFamily_eq hw hw' hper u (t := t) (n := 0) (by simpa using ht.le)
  have hb : HasDerivAt (fun t => c * windowProfile ((t - s) / w))
      (c * (deriv windowProfile (a / w) * (1 / w))) (s + a) := by
    have h1 : HasDerivAt (fun t => (t - s) / w) (1 / w) (s + a) :=
      ((hasDerivAt_id _).sub_const s).div_const w
    have h2 : HasDerivAt windowProfile (deriv windowProfile (a / w)) ((s + a - s) / w) := by
      rw [add_sub_cancel_left]
      exact ((windowProfile.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
    exact (h2.comp (s + a) h1).const_mul c
  have hr : HasDerivAt (fun t => tangentDefect γ s (t - s))
      (deriv γ s - deriv γ (s + a)) (s + a) := by
    have h3 : HasDerivAt (tangentDefect γ s) (deriv γ s - deriv γ (s + a)) (s + a - s) := by
      rw [add_sub_cancel_left]
      exact hasDerivAt_tangentDefect hγ a
    exact h3.comp_sub_const (s + a) s
  rw [he.deriv_eq,
    ((hγ.differentiable (by simp) (s + a)).hasDerivAt.fun_add (hb.fun_smul hr)).deriv]
  simp only [add_sub_cancel_left]
  have e1 : ‖(c * windowProfile (a / w)) • (deriv γ s - deriv γ (s + a))‖ ≤ δ := by
    rw [norm_smul, Real.norm_eq_abs, norm_sub_rev]
    exact (mul_le_of_le_one_left (norm_nonneg _) (abs_bump_mul_le u _)).trans (hnear a ha)
  have e2 : ‖(c * (deriv windowProfile (a / w) * (1 / w))) • tangentDefect γ s a‖ ≤ K * δ := by
    rcases le_or_gt |a| w with h | h
    · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (Real.smoothTransition.nonneg u), abs_of_pos (one_div_pos.2 hw)]
      calc c * (|deriv windowProfile (a / w)| * (1 / w)) * ‖tangentDefect γ s a‖
          ≤ 1 * (K * (1 / w)) * (δ * w) := by
            refine mul_le_mul (mul_le_mul (Real.smoothTransition.le_one u) ?_ (by positivity)
              zero_le_one) ((hsmall a ha).trans (mul_le_mul_of_nonneg_left h hδ)) (norm_nonneg _)
              (by positivity)
            exact mul_le_mul_of_nonneg_right (hK _) (by positivity)
        _ = K * δ := by field_simp
    · have h0 : deriv windowProfile (a / w) = 0 := by
        have he : windowProfile =ᶠ[𝓝 (a / w)] fun _ => 0 := by
          have : 1 < |a / w| := by rwa [abs_div, abs_of_pos hw, one_lt_div hw]
          filter_upwards [continuous_abs.continuousAt.eventually_const_lt this] with b hb
          exact windowProfile_zero_of_one_le hb.le
        rw [he.deriv_eq, deriv_const]
      rw [h0]
      simpa using mul_nonneg hK0 hδ
  calc _ = ‖(deriv γ (s + a) - deriv γ s) +
        ((c * windowProfile (a / w)) • (deriv γ s - deriv γ (s + a)) +
          (c * (deriv windowProfile (a / w) * (1 / w))) • tangentDefect γ s a)‖ := by congr 1; abel
    _ ≤ δ + (δ + K * δ) := (norm_add_le _ _).trans
        (add_le_add (hnear a ha) ((norm_add_le _ _).trans (add_le_add e1 e2)))
    _ = (2 + K) * δ := by ring

/-- A parameter is near the window or every stage agrees with the curve nearby. -/
lemma exists_near_or_eventuallyEq (hw : 0 < w) (hw' : w < 1 / 2) (hww : w ≤ w₀) (t : ℝ) :
    (∃ (n : ℤ) (a : ℝ), |a| ≤ w₀ ∧ t = s + a + n) ∨ ∀ u, lineFamily γ s w u =ᶠ[𝓝 t] γ := by
  by_cases h : ∃ n : ℤ, |t - s - n| ≤ w₀
  · obtain ⟨n, hn⟩ := h
    exact .inl ⟨n, t - s - n, hn, by ring⟩
  · push Not at h
    refine .inr fun u => ?_
    have hn : Continuous fun b : ℝ => ‖((b - s : ℝ) : UnitAddCircle)‖ :=
      continuous_norm.comp ((AddCircle.continuous_mk' _).comp
        (continuous_id.sub continuous_const))
    have : ∀ᶠ b in 𝓝 t, w < ‖((b - s : ℝ) : UnitAddCircle)‖ :=
      hn.continuousAt.eventually_const_lt (by
        show w < ‖((t - s : ℝ) : UnitAddCircle)‖
        rw [UnitAddCircle.norm_eq]
        linarith [h (round (t - s))])
    filter_upwards [this] with b hb
    refine lineFamily_of_notMem hw hw' u fun n => ?_
    rw [UnitAddCircle.norm_eq] at hb
    exact hb.le.trans (round_le (b - s) n)

/-- Vectors near two independent ones are independent, with the first near its direction. -/
lemma exists_radius_transverse {x₀ y₀ : E3} (hx₀ : x₀ ≠ 0)
    (h : LinearIndependent ℝ ![x₀, y₀]) :
    ∃ ρ > 0, ∀ x y : E3, ‖x - x₀‖ < ρ → ‖y - y₀‖ < ρ →
      LinearIndependent ℝ ![x, y] ∧ 0 < ⟪x, x₀⟫ := by
  have hc : Continuous fun z : E3 × E3 => ![z.1, z.2] := continuous_pi fun k => by
    fin_cases k <;> simp <;> fun_prop
  have h1 : ∀ᶠ z : E3 × E3 in 𝓝 (x₀, y₀), LinearIndependent ℝ ![z.1, z.2] := by
    refine hc.continuousAt.eventually (isOpen_setOfPred_linearIndependent.mem_nhds ?_)
    simpa using h
  have h2 : ∀ᶠ z : E3 × E3 in 𝓝 (x₀, y₀), 0 < ⟪z.1, x₀⟫ :=
    (continuous_fst.inner continuous_const).continuousAt.eventually_const_lt
      (real_inner_self_pos.2 hx₀)
  obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
  exact ⟨ρ, hρ, fun x y hx hy => hb (y := (x, y)) (by
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]; exact max_lt hx hy)⟩

namespace SpatialFramedLink

variable (F : SpatialFramedLink)

/-- Bounds under which the stages of the straightening are embedded. -/
structure IsLineWindow (i : Fin F.numComponents) (s w w₀ : ℝ) : Prop where
  pos : 0 < w
  le_half : w ≤ w₀ / 2
  lt_quarter : w₀ < 1 / 4
  transverse : ∀ u a, |a| ≤ w₀ → 0 < ⟪deriv (lineFamily (F.curve i) s w u) (s + a),
      deriv (F.curve i) s⟫ ∧
    LinearIndependent ℝ ![deriv (lineFamily (F.curve i) s w u) (s + a), F.framing i (s + a)]
  apart : ∀ u t x y, |x| ≤ w → w₀ ≤ |y| → |y| ≤ 1 / 2 →
    ‖Real.smoothTransition u • windowField s w (tangentDefect (F.curve i) s) t‖ <
      ‖F.curve i (s + x) - F.curve i (s + y)‖
  disjoint : ∀ u t k, k ≠ i → ∀ b, lineFamily (F.curve i) s w u t ≠ F.curve k b

variable {F}

/-- Within the bounds the stages fit in the place of the component. -/
lemma IsLineWindow.fitsAt {i : Fin F.numComponents} {s w w₀ : ℝ}
    (h : F.IsLineWindow i s w w₀) (u : ℝ) :
    FitsAt F i (lineFamily (F.curve i) s w u) (F.framing i) := by
  have hw := h.pos
  have hw' : w < 1 / 2 := by linarith [h.le_half, h.lt_quarter]
  have hcd : ContDiff ℝ ∞ (lineFamily (F.curve i) s w u) := (F.smooth i).add
    ((contDiff_windowField hw hw' (contDiff_tangentDefect (F.smooth i))).const_smul _)
  have hper : Periodic (lineFamily (F.curve i) s w u) 1 := fun t => by
    simp [lineFamily, F.periodic i t, periodic_windowField t]
  have hdper : Periodic (deriv (lineFamily (F.curve i) s w u)) 1 := fun t => by
    rw [← deriv_comp_add_const]
    exact congrArg (fun f => deriv f t) (funext hper)
  have hd : ∀ t, deriv (lineFamily (F.curve i) s w u) t ≠ 0 ∧
      ∀ c : ℝ, F.framing i t ≠ c • deriv (lineFamily (F.curve i) s w u) t := by
    intro t
    rcases exists_near_or_eventuallyEq (γ := F.curve i) (s := s) hw hw'
      (h.le_half.trans (by linarith [h.le_half] : w₀ / 2 ≤ w₀)) t with ⟨n, a, ha, rfl⟩ | he
    · have h1 := hdper.int_mul n (s + a)
      have h2 := (F.isFraming i).periodic.int_mul n (s + a)
      rw [mul_one] at h1 h2
      rw [h1, h2]
      obtain ⟨hpos, hli⟩ := h.transverse u a ha
      have hne : deriv (lineFamily (F.curve i) s w u) (s + a) ≠ 0 := fun h0 => by
        simp [h0] at hpos
      exact ⟨hne, fun c e => (LinearIndependent.pair_iff' hne).1 hli c e.symm⟩
    · rw [(he u).deriv_eq]
      exact ⟨F.deriv_ne_zero i t, (F.isFraming i).ne_smul_deriv t⟩
  refine ⟨hcd, hper, fun t => (hd t).1, fun x y hxy => ?_, fun k hk x y => h.disjoint u x k hk y,
    ⟨(F.isFraming i).smooth, (F.isFraming i).periodic, fun t => (hd t).2⟩⟩
  by_contra hne
  push Not at hne
  set α := x - s - round (x - s)
  set β := y - s - round (y - s)
  have hα : |α| ≤ 1 / 2 := abs_sub_round (x - s)
  have hβ : |β| ≤ 1 / 2 := abs_sub_round (y - s)
  have hno : ∀ n : ℤ, β ≠ α + n := fun n e => hne (n + round (y - s) - round (x - s)) (by
    push_cast; simp only [α, β] at e; linarith)
  have e : lineFamily (F.curve i) s w u (s + α) = lineFamily (F.curve i) s w u (s + β) := by
    rw [lineFamily_eq hw hw' (F.periodic i) u (abs_sub_round (x - s)),
      lineFamily_eq hw hw' (F.periodic i) u (abs_sub_round (y - s))] at hxy
    rwa [lineFamily_add hw hw' (F.periodic i) u hα, lineFamily_add hw hw' (F.periodic i) u hβ]
  have hout : ∀ a, w ≤ |a| → |a| ≤ 1 / 2 →
      lineFamily (F.curve i) s w u (s + a) = F.curve i (s + a) := fun a ha ha' => by
    rw [lineFamily_add hw hw' (F.periodic i) u ha',
      windowProfile_zero_of_one_le (by rwa [abs_div, abs_of_pos hw, one_le_div hw]), mul_zero, zero_smul,
      add_zero]
  have hsep : ∀ a b, |a| ≤ w → w₀ ≤ |b| → |b| ≤ 1 / 2 →
      lineFamily (F.curve i) s w u (s + a) ≠ lineFamily (F.curve i) s w u (s + b) := by
    intro a b ha hb hb' e
    rw [hout b (by linarith [h.le_half]) hb'] at e
    have := h.apart u (s + a) a b ha hb hb'
    rw [← e, lineFamily, sub_add_cancel_left, norm_neg] at this
    exact lt_irrefl _ this
  by_cases hin : |α| ≤ w₀ ∧ |β| ≤ w₀
  · have hd' : ∀ a, HasDerivAt
        (fun a => ⟪lineFamily (F.curve i) s w u (s + a), deriv (F.curve i) s⟫)
        ⟪deriv (lineFamily (F.curve i) s w u) (s + a), deriv (F.curve i) s⟫ a := fun a => by
      simpa using ((hcd.differentiable (by simp) (s + a)).hasDerivAt.comp_const_add s a).inner ℝ
        (hasDerivAt_const a (deriv (F.curve i) s))
    have hmono : StrictMonoOn
        (fun a => ⟪lineFamily (F.curve i) s w u (s + a), deriv (F.curve i) s⟫) (Icc (-w₀) w₀) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (continuous_iff_continuousAt.2 fun a => (hd' a).continuousAt).continuousOn fun a ha => by
          rw [interior_Icc] at ha
          rw [(hd' a).deriv]
          exact (h.transverse u a (abs_le.2 ⟨ha.1.le, ha.2.le⟩)).1
    exact hno 0 (by simpa using (hmono.injOn (abs_le.1 hin.1) (abs_le.1 hin.2)
      (congrArg (fun x : E3 => ⟪x, deriv (F.curve i) s⟫) e)).symm)
  · rcases not_and_or.1 hin with hbig | hbig
    · rcases le_or_gt |β| w with hb | hb
      · exact hsep β α hb (not_le.1 hbig).le hα e.symm
      · rw [hout α (by linarith [h.le_half, not_le.1 hbig]) hα, hout β hb.le hβ] at e
        obtain ⟨-, n, hn⟩ := F.eq_imp i i _ _ e
        exact hno n (by linarith)
    · rcases le_or_gt |α| w with hb | hb
      · exact hsep α β hb (not_le.1 hbig).le hβ e
      · rw [hout β (by linarith [h.le_half, not_le.1 hbig]) hβ, hout α hb.le hα] at e
        obtain ⟨-, n, hn⟩ := F.eq_imp i i _ _ e
        exact hno n (by linarith)

variable (F)

/-- A window and the rest of the period are a positive distance apart. -/
lemma exists_separation (i : Fin F.numComponents) (s : ℝ) {w₀ : ℝ} (hw₀ : 0 < w₀)
    (hw₀' : w₀ < 1 / 4) : ∃ m > 0, ∀ a b, |a| ≤ w₀ / 2 → w₀ ≤ |b| → |b| ≤ 1 / 2 →
      m ≤ ‖F.curve i (s + a) - F.curve i (s + b)‖ := by
  set S : Set (ℝ × ℝ) := {z | |z.1| ≤ w₀ / 2 ∧ w₀ ≤ |z.2| ∧ |z.2| ≤ 1 / 2}
  have hS : IsCompact S := by
    refine ((isCompact_Icc (a := -(w₀ / 2)) (b := w₀ / 2)).prod
      (isCompact_Icc (a := -(1 / 2 : ℝ)) (b := 1 / 2))).of_isClosed_subset ?_ fun z hz =>
        ⟨abs_le.1 hz.1, abs_le.1 hz.2.2⟩
    exact (isClosed_le (continuous_abs.comp continuous_fst) continuous_const).inter
      ((isClosed_le continuous_const (continuous_abs.comp continuous_snd)).inter
        (isClosed_le (continuous_abs.comp continuous_snd) continuous_const))
  have hne : S.Nonempty := ⟨(0, 1 / 2), by
    simp only [S, mem_ofPred_eq]
    norm_num
    constructor <;> linarith⟩
  let f : ℝ × ℝ → ℝ := fun z => ‖F.curve i (s + z.1) - F.curve i (s + z.2)‖
  have hf : Continuous f :=
    (((F.smooth i).continuous.comp (continuous_const.add continuous_fst)).sub
      ((F.smooth i).continuous.comp (continuous_const.add continuous_snd))).norm
  obtain ⟨z, hz, hmin⟩ := hS.exists_isMinOn hne hf.continuousOn
  refine ⟨f z, ?_, fun a b ha hb hb' => isMinOn_iff.1 hmin (a, b) ⟨ha, hb, hb'⟩⟩
  refine norm_pos_iff.2 (sub_ne_zero.2 fun e => ?_)
  obtain ⟨-, n, hn⟩ := F.eq_imp i i _ _ e
  obtain ⟨h1, hb₀, hb₀'⟩ := hz
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [Int.cast_zero, add_zero] at hn
    rw [add_left_cancel hn] at hb₀
    linarith
  · have h2 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    have h3 := abs_sub z.2 z.1
    rw [show z.2 - z.1 = n by linarith] at h3
    linarith

/-- Small windows keep within the bounds. -/
lemma exists_isLineWindow (i : Fin F.numComponents) (s : ℝ) :
    ∃ w w₀, F.IsLineWindow i s w w₀ := by
  set γ := F.curve i
  set T := deriv γ s
  set v := F.framing i
  have hT : T ≠ 0 := F.deriv_ne_zero i s
  -- velocities near `T` keep the framing transverse and keep running along `T`
  obtain ⟨ρ, hρ, hρo⟩ := exists_radius_transverse (x₀ := T) (y₀ := v s) hT
    ((LinearIndependent.pair_iff' hT).2 fun a h => (F.isFraming i).ne_smul_deriv s a h.symm)
  obtain ⟨K, hK⟩ : ∃ K, ∀ a, ‖deriv windowProfile a‖ ≤ K :=
    (windowProfile.contDiff.continuous_deriv (le_refl _)).bounded_above_of_compact_support
      windowProfile.hasCompactSupport.deriv
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  set δ := ρ / (2 * (2 + K))
  have hδ : 0 < δ := by positivity
  obtain ⟨ε, hε, hnear⟩ : ∃ ε > 0, ∀ a, |a| < ε →
      ‖deriv γ (s + a) - T‖ < δ ∧ ‖v (s + a) - v s‖ < ρ := by
    have hcd : Continuous fun a => deriv γ (s + a) :=
      ((F.smooth i).continuous_deriv (by simp)).comp (continuous_const.add continuous_id)
    have hcv : Continuous fun a => v (s + a) :=
      (F.isFraming i).smooth.continuous.comp (continuous_const.add continuous_id)
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1
      (((hcd.sub continuous_const).norm.continuousAt.eventually_lt_const
        (show ‖deriv γ (s + 0) - T‖ < δ by simpa [T] using hδ)).and
      ((hcv.sub continuous_const).norm.continuousAt.eventually_lt_const
        (show ‖v (s + 0) - v s‖ < ρ by simpa using hρ)))
    exact ⟨ε, hε, fun a ha => h (by rwa [dist_zero_right, Real.norm_eq_abs])⟩
  set w₀ := min (ε / 2) (1 / 8)
  have hw₀ : 0 < w₀ := by positivity
  have hw₀' : w₀ ≤ 1 / 8 := min_le_right _ _
  have hn : ∀ a, |a| ≤ w₀ → ‖deriv γ (s + a) - T‖ < δ ∧ ‖v (s + a) - v s‖ < ρ := fun a ha =>
    hnear a (by linarith [min_le_left (ε / 2) (1 / 8 : ℝ)])
  obtain ⟨m, hm, hsep⟩ := F.exists_separation i s hw₀ (by linarith : w₀ < 1 / 4)
  obtain ⟨r, hr, hdisj⟩ := F.exists_translate_radius i
  set M := min r m
  have hM : 0 < M := lt_min hr hm
  set w := min (w₀ / 2) (M / (2 * δ))
  have hw : 0 < w := by positivity
  have hww : w ≤ w₀ / 2 := min_le_left _ _
  have hwM : δ * w < M := by
    have := mul_le_mul_of_nonneg_left (min_le_right (w₀ / 2) (M / (2 * δ))) hδ.le
    rw [show δ * (M / (2 * δ)) = M / 2 by field_simp] at this
    linarith
  have hsmall : ∀ a, |a| ≤ w₀ → ‖tangentDefect γ s a‖ ≤ δ * |a| := fun a =>
    norm_tangentDefect_le (F.smooth i) hw₀.le fun b hb => (hn b hb).1.le
  have hCs := norm_windowField_tangentDefect_le (γ := γ) (s := s) hw (by linarith) hδ.le
    (by linarith : w ≤ w₀) hsmall
  refine ⟨w, w₀, hw, hww, by linarith, fun u a ha => ?_,
    fun u t x y hx hy hy' => ?_, fun u t k hk b => hdisj _ ?_ k hk t b⟩
  · have hd := norm_deriv_lineFamily_le (F.smooth i) (F.periodic i) hw (by linarith) (by linarith)
      hK hδ.le (fun b hb => (hn b hb).1.le) hsmall u ha
    have h2 : (2 + K) * δ < ρ := by
      rw [show (2 + K) * δ = ρ / 2 by simp only [δ]; field_simp]
      linarith
    exact (hρo _ _ (hd.trans_lt h2) (hn a ha).2).symm
  · exact (((hCs u t).trans_lt hwM).trans_le (min_le_right _ _)).trans_le
      (hsep x y (hx.trans hww) hy hy')
  · exact ((hCs u t).trans_lt hwM).trans_le (min_le_left _ _)

/-- A component may be replaced near a parameter by its tangent line there. -/
theorem exists_isIsotopicVia_line (i : Fin F.numComponents) (s : ℝ) :
    ∃ (A : SpatialFramedLink) (e : Fin F.numComponents ≃ Fin A.numComponents) (w : ℝ),
      0 < w ∧ F.IsIsotopicVia A e ∧
      (∀ a, |a| ≤ w → A.curve (e i) (s + a) = F.curve i s + a • deriv (F.curve i) s) ∧
      (∀ k, k ≠ i → A.curve (e k) = F.curve k ∧ A.framing (e k) = F.framing k) ∧
      A.framing (e i) = F.framing i ∧
      ∀ u, A.curve (e i) u = F.curve i u ∨
        ⟪A.curve (e i) u - F.curve i s, deriv (F.curve i) s⟫ ≠ 0 := by
  obtain ⟨w, w₀, h⟩ := F.exists_isLineWindow i s
  have hw := h.pos
  have hw' : w < 1 / 2 := by linarith [h.le_half, h.lt_quarter]
  have hiso := F.isIsotopicVia_replace_family (C := lineFamily (F.curve i) s w)
    (W := fun _ => F.framing i)
    (((F.smooth i).comp contDiff_snd).add ((Real.smoothTransition.contDiff.comp contDiff_fst).smul
      ((contDiff_windowField hw hw' (contDiff_tangentDefect (F.smooth i))).comp contDiff_snd)))
    ((F.isFraming i).smooth.comp contDiff_snd) h.fitsAt
    (funext fun t => by simp [lineFamily]) rfl
  refine ⟨replace (h.fitsAt 1), Equiv.refl _, w / 2, by positivity, hiso, fun a ha => ?_,
    fun k hk => ⟨replace_curve_of_ne _ hk, replace_framing_of_ne _ hk⟩, replace_framing_self _,
    fun u => ?_⟩
  · refine (congrFun (replace_curve_self _) (s + a)).trans ?_
    rw [lineFamily_add hw hw' (F.periodic i) 1 (by linarith), Real.smoothTransition.one,
      windowProfile_eq_one (by rw [abs_div, abs_of_pos hw, div_le_iff₀ hw]; linarith)]
    simp [tangentDefect]
  · show (replace (h.fitsAt 1)).curve i u = F.curve i u ∨
      ⟪(replace (h.fitsAt 1)).curve i u - F.curve i s, deriv (F.curve i) s⟫ ≠ 0
    rw [replace_curve_self]
    rcases le_or_gt w |u - s - round (u - s)| with hu | hu
    · exact .inl (lineFamily_of_notMem hw hw' 1 fun n => hu.trans (round_le (u - s) n))
    have e := lineFamily_eq (γ := F.curve i) hw hw' (F.periodic i) 1 (abs_sub_round (u - s))
    set a := u - s - round (u - s) with ha
    by_cases h0 : a = 0
    · refine .inl ?_
      rw [e, h0, show u = s + ((round (u - s) : ℤ) : ℝ) by linarith [ha.symm.trans h0]]
      simpa [tangentDefect] using ((F.periodic i).int_mul (round (u - s)) s).symm
    · refine .inr ?_
      rw [e, ← lineFamily_add hw hw' (F.periodic i) 1 (abs_sub_round (u - s))]
      have hcd := (h.fitsAt 1).smooth
      set f := fun b => ⟪lineFamily (F.curve i) s w 1 (s + b) - F.curve i s, deriv (F.curve i) s⟫
      have hd : ∀ b, HasDerivAt f
          ⟪deriv (lineFamily (F.curve i) s w 1) (s + b), deriv (F.curve i) s⟫ b := fun b => by
        simpa [f] using (((hcd.differentiable (by simp) (s + b)).hasDerivAt.comp_const_add s b
          ).sub_const (F.curve i s)).inner ℝ (hasDerivAt_const b (deriv (F.curve i) s))
      have hmono : StrictMonoOn f (Icc (-w₀) w₀) :=
        strictMonoOn_of_deriv_pos (convex_Icc _ _)
          (continuous_iff_continuousAt.2 fun b => (hd b).continuousAt).continuousOn fun b hb => by
            rw [interior_Icc] at hb
            rw [(hd b).deriv]
            exact (h.transverse 1 b (abs_le.2 ⟨hb.1.le, hb.2.le⟩)).1
      have h00 : f 0 = 0 := by
        simp only [f]
        rw [lineFamily_add hw hw' (F.periodic i) 1 (by norm_num)]
        simp [tangentDefect]
      intro hz
      exact h0 (hmono.injOn (abs_le.1 (by linarith [h.le_half]))
        ⟨by linarith [h.le_half], by linarith [h.le_half]⟩ (hz.trans h00.symm))

/-- A framing may be deformed near a parameter, on whose window the velocity is constant, to a
constant that is joined to its value by transverse vectors. -/
theorem exists_homotopic_constant (i : Fin F.numComponents) {s w : ℝ} (hw : 0 < w) {W : E3}
    (hline : ∀ a, |a| ≤ w → deriv (F.curve i) (s + a) = deriv (F.curve i) s)
    (hW : ∀ μ ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ ![deriv (F.curve i) s, (1 - μ) • F.framing i s + μ • W]) :
    ∃ (v : ℝ → E3) (w' : ℝ), 0 < w' ∧ w' ≤ w ∧ IsFraming (F.curve i) v ∧
      AreFramingsHomotopic (F.curve i) (F.framing i) v ∧ ∀ a, |a| ≤ w' → v (s + a) = W := by
  set T := deriv (F.curve i) s
  have hT : T ≠ 0 := F.deriv_ne_zero i s
  have hev : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ μ ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ ![T, (1 - μ) • F.framing i (s + a) + μ • W] := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun μ hμ => ?_
    have hc : Continuous fun z : ℝ × ℝ =>
        ![T, (1 - z.2) • F.framing i (s + z.1) + z.2 • W] := continuous_pi fun k => by
      have := (F.isFraming i).smooth.continuous
      fin_cases k <;> simp <;> fun_prop
    exact hc.continuousAt.eventually (isOpen_setOfPred_linearIndependent.mem_nhds
      (by simpa using hW μ hμ))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set b := min (min (ε / 2) w) (1 / 4)
  have hb : 0 < b := lt_min (lt_min (by positivity) hw) (by norm_num)
  have hb1 : b ≤ ε / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hb2 : b ≤ w := (min_le_left _ _).trans (min_le_right _ _)
  have hb' : b < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  set D := windowField s b fun a => W - F.framing i (s + a)
  have hD : ContDiff ℝ ∞ D := contDiff_windowField hb hb'
    (contDiff_const.sub ((F.isFraming i).smooth.comp (contDiff_const.add contDiff_id)))
  set σ := Real.smoothTransition
  let V : ℝ → ℝ → E3 := fun u t => F.framing i t + σ u • D t
  have hdper : Periodic (deriv (F.curve i)) 1 := fun x => by
    rw [← deriv_comp_add_const]
    exact congrArg (fun f => deriv f x) (funext (F.periodic i))
  have hV : ∀ u, IsFraming (F.curve i) (V u) := fun u => by
    refine ⟨(F.isFraming i).smooth.add (hD.const_smul _),
      fun t => by simp [V, D, (F.isFraming i).periodic t, periodic_windowField t],
      fun t c h => ?_⟩
    have hD' := windowField_eq hb hb' (d := fun a => W - F.framing i (s + a))
      (abs_sub_round (t - s))
    set n := round (t - s)
    set a := t - s - n
    have hv : F.framing i t = F.framing i (s + a) := by
      rw [show s + a = t - n by simp only [a]; ring]
      simpa using ((F.isFraming i).periodic.sub_int_mul_eq n (x := t)).symm
    rcases le_or_gt b |a| with ha | ha
    · rw [show V u t = F.framing i t by
        simp [V, D, hD', windowProfile_smul_eq_zero (d := fun a => W - F.framing i (s + a)) hb ha]]
        at h
      exact (F.isFraming i).ne_smul_deriv t c h
    · have hd : deriv (F.curve i) t = T := by
        rw [← hline a (ha.le.trans hb2), show s + a = t - n by simp only [a]; ring]
        simpa using (hdper.sub_int_mul_eq n (x := t)).symm
      refine (LinearIndependent.pair_iff' hT).1 (hball (y := a)
        (by rw [dist_zero_right, Real.norm_eq_abs]; linarith) (σ u * windowProfile (a / b))
        ⟨mul_nonneg (Real.smoothTransition.nonneg _) windowProfile.nonneg,
          mul_le_one₀ (Real.smoothTransition.le_one _) windowProfile.nonneg windowProfile.le_one⟩) c ?_
      rw [← hd, ← h]
      simp only [V, D, hD', hv]
      module
  refine ⟨V 1, b / 2, by positivity, by linarith, hV 1, ⟨V, ((F.isFraming i).smooth.comp
    contDiff_snd).add ((Real.smoothTransition.contDiff.comp contDiff_fst).smul
      (hD.comp contDiff_snd)), hV, funext fun t => by simp [V, σ], rfl⟩, fun a ha => ?_⟩
  have ha' : |s + a - s - ((0 : ℤ) : ℝ)| ≤ 1 / 2 := by simp; linarith
  simp only [V, D, windowField_eq hb hb' ha', σ, Real.smoothTransition.one, one_smul,
    Int.cast_zero, sub_zero, add_sub_cancel_left]
  rw [windowProfile_eq_one (by rw [abs_div, abs_of_pos hb, div_le_iff₀ hb]; linarith)]
  simp

/-- A component is isotopic to one that near a parameter is its tangent line with a given
constant transverse framing, and off the normal plane there where it was changed. -/
theorem exists_isIsotopicVia_straight (i : Fin F.numComponents) (s : ℝ) {Z : E3}
    (hZ : LinearIndependent ℝ ![deriv (F.curve i) s, Z]) :
    ∃ (A : SpatialFramedLink) (e : Fin F.numComponents ≃ Fin A.numComponents) (w : ℝ),
      0 < w ∧ F.IsIsotopicVia A e ∧
      (∀ a, |a| ≤ w → A.curve (e i) (s + a) = F.curve i s + a • deriv (F.curve i) s ∧
        A.framing (e i) (s + a) = Z) ∧
      (∀ k, k ≠ i → A.curve (e k) = F.curve k ∧ A.framing (e k) = F.framing k) ∧
      ∀ u, A.curve (e i) u = F.curve i u ∨
        ⟪A.curve (e i) u - F.curve i s, deriv (F.curve i) s⟫ ≠ 0 := by
  obtain ⟨B, e, w, hw, hB, hline, hrest, hfr, hoff⟩ := F.exists_isIsotopicVia_line i s
  set T := deriv (F.curve i) s
  have hT : T ≠ 0 := F.deriv_ne_zero i s
  have hd : ∀ a, |a| < w → deriv (B.curve (e i)) (s + a) = T := by
    intro a ha
    have he : B.curve (e i) =ᶠ[𝓝 (s + a)] fun t => F.curve i s + (t - s) • T := by
      have : ∀ᶠ t in 𝓝 (s + a), |t - s| < w :=
        ((continuous_id.sub continuous_const).abs.continuousAt).eventually_lt_const
          (show |s + a - s| < w by rwa [add_sub_cancel_left])
      filter_upwards [this] with t ht
      simpa using hline (t - s) ht.le
    rw [he.deriv_eq, (show deriv (fun t => F.curve i s + (t - s) • T) (s + a) = _ from
      ((((hasDerivAt_id _).sub_const s).smul_const T).const_add _).deriv), one_smul]
  have hd0 : deriv (B.curve (e i)) s = T := by simpa using hd 0 (by simpa using hw)
  -- an intermediate vector off both planes
  obtain ⟨x, -, hx⟩ := exists_small_notMem_range (ι := Bool)
    (fun k z => z.1 • T + z.2 • if k then Z else F.framing i s)
    (fun k => (contDiff_fst.smul contDiff_const).add (contDiff_snd.smul contDiff_const)) one_pos
  have hcomb : ∀ (k : Bool) (y : E3), (y = if k then Z else F.framing i s) →
      LinearIndependent ℝ ![T, y] → ∀ μ ∈ Icc (0 : ℝ) 1,
        LinearIndependent ℝ ![T, (1 - μ) • y + μ • x] := by
    intro k y hy hli μ _
    refine (LinearIndependent.pair_iff' hT).2 fun a ha => ?_
    rcases eq_or_ne μ 0 with rfl | hμ
    · exact (LinearIndependent.pair_iff' hT).1 hli a (by simpa using ha)
    · refine hx k (μ⁻¹ * a, -(μ⁻¹ * (1 - μ))) ?_
      simp only [← hy]
      rw [mul_smul, ha, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hμ, one_smul]
      module
  obtain ⟨v₁, w₁, hw₁, hw₁', hv₁, hh₁, he₁⟩ :=
    B.exists_homotopic_constant (e i) (s := s) (W := x) (half_pos hw)
      (fun a ha => by rw [hd a (by linarith), hd0]) (by
        rw [hd0, hfr]
        exact hcomb false _ rfl ((LinearIndependent.pair_iff' hT).2 fun a h =>
          (F.isFraming i).ne_smul_deriv s a h.symm))
  have hfit₁ : FitsAt B (e i) (B.curve (e i)) v₁ := { fitsAt_self B (e i) with isFraming := hv₁ }
  set B₁ := replace hfit₁
  have hc₁ : B₁.curve (e i) = B.curve (e i) := replace_curve_self _
  have hf₁ : B₁.framing (e i) = v₁ := replace_framing_self _
  obtain ⟨v₂, w₂, hw₂, hw₂', hv₂, hh₂, he₂⟩ :=
    B₁.exists_homotopic_constant (e i) (s := s) (W := Z) hw₁
      (fun a ha => by rw [hc₁, hd a (by linarith), hd0]) (by
        rw [hc₁, hd0, hf₁, show v₁ s = x by simpa using he₁ 0 (by simpa using hw₁.le)]
        intro μ hμ
        rw [add_comm]
        have := hcomb true Z rfl hZ (1 - μ) ⟨by linarith [hμ.2], by linarith [hμ.1]⟩
        rwa [sub_sub_cancel] at this)
  rw [hc₁] at hv₂
  rw [hc₁, hf₁] at hh₂
  have hfit₂ : FitsAt B (e i) (B.curve (e i)) v₂ := { fitsAt_self B (e i) with isFraming := hv₂ }
  obtain ⟨W, hW, hWf, hW0, hW1⟩ := hh₁.trans hh₂
  have hiso := B.isIsotopicVia_replace_family (i := e i) (C := fun _ => B.curve (e i)) (W := W)
    ((B.smooth _).comp contDiff_snd) hW
    (fun u => { fitsAt_self B (e i) with isFraming := hWf u }) rfl hW0
  have hfit₃ : FitsAt B (e i) (B.curve (e i)) (W 1) :=
    { fitsAt_self B (e i) with isFraming := hWf 1 }
  refine ⟨replace hfit₃, e, w₂, hw₂, hB.trans hiso, fun a ha => ⟨?_, ?_⟩, fun k hk => ?_,
    fun u => ?_⟩
  · exact (congrFun (replace_curve_self hfit₃) (s + a)).trans (hline a (by linarith))
  · refine (congrFun (replace_framing_self hfit₃) (s + a)).trans ?_
    rw [hW1]
    exact he₂ a ha
  · exact ⟨(replace_curve_of_ne hfit₃ (e.injective.ne hk)).trans (hrest k hk).1,
      (replace_framing_of_ne hfit₃ (e.injective.ne hk)).trans (hrest k hk).2⟩
  · exact (congrFun (replace_curve_self hfit₃) u).symm ▸ hoff u

end SpatialFramedLink

end Canon

end
