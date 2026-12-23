import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianPair.CrescentShrink
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianPair.CrescentSlide
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianPair.Extended
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianPair.HopfDisc
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianPair.Unknotting
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Deleting a small circle and its meridian

A small circle of any framing number with a meridian of framing number zero is deleted from a
framed link by Kirby moves, if the rest of the link is far away. A blow-up of a second circle and
a slide over it lower the framing number of the circle by one, the slid circle being lifted off
the second circle before this is blown down, and at framing number `-1` two blow-ups and a slide
give the pair.

## Main results

* `Canon.SurgeryExamples.exists_radius_deletion`
-/

noncomputable section

open Set Function Real Filter Metric MeasureTheory
open scoped ContDiff

namespace Canon.SurgeryExamples

open SpatialFramedLink GeneralPosition

private abbrev E := EuclideanSpace ℝ (Fin 3)

private lemma norm_le_ten {x : E} (h : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 100) : ‖x‖ ≤ 10 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_le_left (by norm_num)]
  simp only [Real.norm_eq_abs, sq_abs]
  linarith

private lemma exp_neg_one_le : exp (-1) < 1 / 2 := by
  rw [exp_neg, ← one_div]
  exact one_div_lt_one_div_of_lt two_pos exp_one_gt

private lemma exp_one_le : exp 1 ≤ 3 := exp_one_lt_d9.le.trans (by norm_num)

private lemma norm_circle_le {r z : ℝ} (hr : |r| ≤ 3) (hz : |z| ≤ 3) (t : ℝ) :
    ‖circle r z t‖ ≤ 6 := by
  obtain ⟨w, hw, e⟩ := (range_circle r z).subset ⟨t, rfl⟩
  rw [← e]
  exact norm_flatDisc_le hr hz (mem_sphere_zero_iff_norm.1 hw).le

private lemma norm_inner_le (t : ℝ) : ‖circle (exp (-1)) 0 t‖ ≤ 6 :=
  norm_circle_le (by rw [abs_of_pos (exp_pos _)]; linarith [exp_neg_one_le]) (by norm_num) t

private lemma norm_outer_le (t : ℝ) : ‖circle (exp 1) (-3) t‖ ≤ 6 :=
  norm_circle_le (by rw [abs_of_pos (exp_pos _)]; exact exp_one_le) (by norm_num) t

private lemma norm_twistedCrescent_le (u : ℝ) : ‖twistedCrescent u‖ ≤ 10 := by
  have hr := slidRadius_pos u
  have ho0 : 0 ≤ outerPart u := smoothTransition.nonneg _
  have ho1 : outerPart u ≤ 1 := smoothTransition.le_one _
  have he : crescentRadius u ≤ 3 :=
    (crescentRadius_eq u).trans_le ((exp_le_exp.2 (by linarith)).trans exp_one_le)
  obtain ⟨a, a'⟩ := abs_le.1 (abs_radialTurn_le (crescentTurn u))
  obtain ⟨b, b'⟩ := abs_le.1 (abs_upTurn_le (crescentTurn u))
  have h1 : slidRadius u ≤ 4 := by unfold slidRadius; nlinarith
  have h2 : -6 ≤ slidHeight u ∧ slidHeight u ≤ 0 := by
    unfold slidHeight
    constructor <;> nlinarith
  refine norm_le_ten ?_
  simp [twistedCrescent, circle]
  rw [show (slidRadius u * cos (2 * π * crescentTurn u)) ^ 2 +
      (slidRadius u * sin (2 * π * crescentTurn u)) ^ 2 = slidRadius u ^ 2 by
    linear_combination slidRadius u ^ 2 * sin_sq_add_cos_sq (2 * π * crescentTurn u)]
  nlinarith

private lemma norm_meridianCircle_le (t : ℝ) : ‖meridianCircle t‖ ≤ 6 := by
  have he := exp_neg_one_le
  have := exp_pos (-1)
  have := neg_one_le_cos (2 * π * t)
  have := cos_le_one (2 * π * t)
  have := neg_one_le_sin (2 * π * t)
  have := sin_le_one (2 * π * t)
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_le_left (by norm_num)]
  simp [meridianCircle]
  have h1 : exp (-1) ^ 2 ≤ 1 := by nlinarith
  have h2 : (cos (2 * π * t) - 1) ^ 2 + sin (2 * π * t) ^ 2 ≤ 5 := by nlinarith
  rw [mul_pow, mul_pow, sq_abs, sq_abs]
  nlinarith [mul_le_mul h1 h2 (by positivity) zero_le_one]

private lemma norm_chart_le {q : E} (hq : q ∈ bandCube) : ‖chart q‖ ≤ 10 := by
  refine norm_le_ten ?_
  simp [chart]
  rw [show (exp (q 0) * cos (arctan (q 1))) ^ 2 + (exp (q 0) * sin (arctan (q 1))) ^ 2 =
      exp (q 0) ^ 2 by
    linear_combination exp (q 0) ^ 2 * sin_sq_add_cos_sq (arctan (q 1))]
  have h0 : exp (q 0) ≤ exp 2 := exp_le_exp.2 (abs_le.1 (hq 0)).2
  have h2 : q 2 ^ 2 ≤ 4 := by nlinarith [abs_le.1 (hq 2)]
  have h3 : exp 2 ≤ 9 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
    nlinarith [exp_pos 1, exp_one_le]
  nlinarith [exp_pos (q 0)]

private lemma far_of_pushOff {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 3) (t : ℝ) :
    ‖twistedBefore.pushOff (1 : Fin 2) s t‖ ≤ 10 ∧
      1 < twistedBefore.pushOff (1 : Fin 2) s t 0 ^ 2 +
        twistedBefore.pushOff (1 : Fin 2) s t 1 ^ 2 := by
  have hr := pushOff_radius_gt hs t
  obtain ⟨a, a'⟩ := abs_le.1 (abs_radialTurn_le t)
  obtain ⟨b, b'⟩ := abs_le.1 (abs_upTurn_le t)
  have h1 : exp 1 + s * radialTurn t ≤ 4 := by nlinarith [exp_one_le, hs.1, hs.2]
  have h2 : -6 ≤ -3 + s * upTurn t ∧ -3 + s * upTurn t ≤ 0 :=
    ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
  have e : ((exp 1 + s * radialTurn t) * cos (2 * π * t)) ^ 2 +
      ((exp 1 + s * radialTurn t) * sin (2 * π * t)) ^ 2 = (exp 1 + s * radialTurn t) ^ 2 := by
    linear_combination (exp 1 + s * radialTurn t) ^ 2 * sin_sq_add_cos_sq (2 * π * t)
  rw [pushOff_twistedBefore]
  refine ⟨norm_le_ten ?_, ?_⟩ <;> simp [circle] <;> rw [e] <;> nlinarith

variable {G : SpatialFramedLink}

/-- A closed curve near a point that the link stays away from can be added. -/
private lemma isExtraCurve_of_far {M : Link} {c : ℝ → E} {a : E} {r : ℝ} (hs : ContDiff ℝ ∞ c)
    (hp : Periodic c 1) (hd : ∀ t, deriv c t ≠ 0)
    (hi : ∀ s t, c s = c t → ∃ k : ℤ, t = s + k) (hb : ∀ t, ‖c t‖ ≤ r)
    (hM : ∀ k t, r < ‖M.curve k t - a‖) : M.IsExtraCurve fun t => c t + a :=
  ⟨hs.add contDiff_const, fun t => by simp [hp t], fun t => by rw [deriv_add_const]; exact hd t,
    fun s t e => hi s t (add_right_cancel e), fun k s t e => by
      have := hM k t
      rw [← e, add_sub_cancel_right] at this
      exact this.not_ge (hb s)⟩

private lemma isExtraCurve_add_zero {M : Link} {c : ℝ → E}
    (h : M.IsExtraCurve fun t => c t + 0) : M.IsExtraCurve c := by
  simpa using h

private lemma inner_eq_imp {s t : ℝ} (h : circle (exp (-1)) 0 s = circle (exp (-1)) 0 t) :
    ∃ k : ℤ, t = s + k :=
  (circle_eq_imp (exp_pos _) (exp_pos _) h).2.2

private lemma isExtraCurve_inner {M : Link} {a : E} (hM : ∀ k t, 10 < ‖M.curve k t - a‖) :
    M.IsExtraCurve fun t => circle (exp (-1)) 0 t + a :=
  isExtraCurve_of_far (contDiff_circle _ _) (circle_periodic _ _)
    (deriv_circle_ne_zero (exp_ne_zero _) _) (fun _ _ => inner_eq_imp)
    (fun t => (norm_inner_le t).trans (by norm_num)) hM

private lemma isExtraCurve_crescent {M : Link} {a : E} (hM : ∀ k t, 10 < ‖M.curve k t - a‖) :
    M.IsExtraCurve fun t => twistedCrescent t + a :=
  isExtraCurve_of_far contDiff_twistedCrescent twistedCrescent_periodic
    deriv_twistedCrescent_ne_zero (fun _ _ => twistedCrescent_eq_imp) norm_twistedCrescent_le hM

private lemma isExtraCurve_outer {M : Link}
    (hM : ∀ k s t, circle (exp 1) (-3) s ≠ M.curve k t) : M.IsExtraCurve (circle (exp 1) (-3)) :=
  ⟨contDiff_circle _ _, circle_periodic _ _, deriv_circle_ne_zero (exp_ne_zero _) _,
    fun _ _ e => (circle_eq_imp (exp_pos _) (exp_pos _) e).2.2, hM⟩

/-- A meridian circle of a component can be added. -/
private lemma isExtraCurve_meridian {M : Link} {i : Fin M.numComponents} {a : E}
    (h : M.IsMeridian i fun t => meridianCircle t + a) :
    M.IsExtraCurve fun t => meridianCircle t + a := by
  have hs : ContDiff ℝ ∞ meridianCircle := contDiff_euclidean.2 fun j => by
    fin_cases j <;> simp [meridianCircle] <;> fun_prop
  refine ⟨hs.add contDiff_const, fun t => by simp [meridianCircle, mul_add], fun t e => ?_,
    fun s t e => ?_, fun k s t e => ?_⟩
  · refine (isFraming_meridianCircle a).ne_smul_deriv t 0 ?_ |>.elim
    exact absurd e fun e => by
      rw [deriv_add_const] at e
      have hd := (hs.differentiable (by simp) t).hasDerivAt
      rw [e] at hd
      have hl : HasDerivAt (fun u : ℝ => 2 * π * u) (2 * π) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * π)
      have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hd
      have h2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hd
      simp [Function.comp_def, meridianCircle] at h0 h2
      have e0 := h0.unique ((hl.cos.sub_const 1).const_mul (exp (-1)))
      have e2 := h2.unique (hl.sin.const_mul (exp (-1)))
      simp [exp_ne_zero, pi_ne_zero] at e0 e2
      simpa [e0, e2] using sin_sq_add_cos_sq (2 * π * t)
  · have e := add_right_cancel e
    have e0 := congrArg (fun p : E => p 0) e
    have e2 := congrArg (fun p : E => p 2) e
    simp [meridianCircle, exp_ne_zero] at e0 e2
    exact exists_int_of_cos_sin e0 e2
  · obtain ⟨η, hη, hr⟩ := h
    obtain ⟨z, hz, hzs⟩ := hr.subset ⟨s, rfl⟩
    refine hη.avoids z (sphere_subset_closedBall hz) (fun h0 => ?_) (mem_iUnion.2 ⟨k, t, ?_⟩)
    · simp [h0] at hz
    · rw [hzs]; exact e.symm

private lemma link_snoc_last {M : Link} {c : ℝ → E} {hc : M.IsExtraCurve c} :
    (M.snoc hc).curve (Fin.last M.numComponents) = c :=
  Fin.snoc_last (α := fun _ => ℝ → E) ..

private lemma link_snoc_castSucc {M : Link} {c : ℝ → E} {hc : M.IsExtraCurve c}
    (k : Fin M.numComponents) : (M.snoc hc).curve k.castSucc = M.curve k :=
  Fin.snoc_castSucc (α := fun _ => ℝ → E) ..

private lemma snoc_others {M : Link} {c : ℝ → E} {hc : M.IsExtraCurve c} {P : E → Prop}
    (h : ∀ k t, P (M.curve k t)) (k : Fin (M.snoc hc).numComponents) (hk : k ≠ Fin.last _) (t : ℝ) :
    P ((M.snoc hc).curve k t) := by
  change Fin (M.numComponents + 1) at k
  cases k using Fin.lastCases with
  | last => exact absurd rfl hk
  | cast k => simpa [Link.snoc] using h k t

/-- The component next to last, when the last stays away. -/
private lemma snoc_snoc_others {M : Link} {c d : ℝ → E} {hc : M.IsExtraCurve c}
    {hd : (M.snoc hc).IsExtraCurve d} {P : E → Prop} (h : ∀ k t, P (M.curve k t))
    (h' : ∀ t, P (d t)) (k : Fin ((M.snoc hc).snoc hd).numComponents)
    (hk : k ≠ (Fin.last M.numComponents).castSucc) (t : ℝ) :
    P (((M.snoc hc).snoc hd).curve k t) := by
  change Fin (M.numComponents + 1 + 1) at k
  cases k using Fin.lastCases with
  | last => simpa [Link.snoc] using h' t
  | cast k =>
    cases k using Fin.lastCases with
    | last => exact absurd rfl hk
    | cast k => simpa [Link.snoc] using h k t

private lemma framingNumber_snoc {c v : ℝ → E} {hc : G.toLink.IsExtraCurve c}
    {hv : IsFraming c v} {n : ℤ} (hn : HasPushOffLinking c v n) :
    (G.snoc hc hv).framingNumber = Fin.snoc (α := fun _ => ℤ) G.framingNumber n :=
      funext fun k => by
  change Fin (G.numComponents + 1) at k
  cases k using Fin.lastCases with
  | last => rw [Fin.snoc_last]; exact snoc_framingNumber_last hn
  | cast k => rw [Fin.snoc_castSucc]; exact snoc_framingNumber_castSucc k

private lemma isRinged_pair {c v d w : ℝ → E} {hc : G.toLink.IsExtraCurve c} {hv : IsFraming c v}
    {hd : (G.snoc hc hv).toLink.IsExtraCurve d} {hw : IsFraming d w} {n m : ℤ}
    (hn : HasPushOffLinking c v n) (hm : HasPushOffLinking d w m)
    (hmer : (G.toLink.snoc hc).IsMeridian (Fin.last _) d) :
    ((G.snoc hc hv).snoc hd hw).IsRinged (G.toLink.snoc hc) (Fin.last _)
      (Fin.snoc (α := fun _ => ℤ) G.framingNumber n) m := by
  rw [← framingNumber_snoc (hv := hv) hn]
  exact isRinged_snoc (F := G.snoc hc hv) (i := Fin.last G.numComponents) hmer hm

private lemma isIsotopicUnoriented_of_eq {A B : SpatialFramedLink}
    (e : Fin A.numComponents ≃ Fin B.numComponents)
    (h : ∀ k, B.curve (e k) = A.curve k ∧ B.framing (e k) = A.framing k) :
    A.IsIsotopicUnoriented B :=
  isIsotopicUnoriented_of_image e .refl
    (fun k => by
      show id '' _ = _
      rw [image_id, (h k).1])
    fun k => framingNumber_eq_of_hasPushOffLinking B _ (by
      rw [(h k).1, (h k).2]
      exact hasPushOffLinking_framingNumber A k)

private lemma translate {c v : ℝ → E} (hs : ContDiff ℝ ∞ c) (hp : Periodic c 1)
    (hd : ∀ t, deriv c t ≠ 0) (hi : ∀ s t, c s = c t → ∃ k : ℤ, t = s + k) (hv : IsFraming c v)
    {n : ℤ} (hn : HasPushOffLinking c v n) (a : E) :
    IsFraming (fun t => c t + a) v ∧ HasPushOffLinking (fun t => c t + a) v n := by
  have hf : ∀ b : E, IsFraming (fun t => c t + b) v := fun b =>
    ⟨hv.smooth, hv.periodic, fun t r e => hv.ne_smul_deriv t r (by rwa [deriv_add_const] at e)⟩
  refine ⟨hf a, ?_⟩
  have h := HasPushOffLinking.of_family (Γ := fun r t => c t + r • a) (W := fun _ => v)
    ((hs.comp contDiff_snd).add (contDiff_fst.smul contDiff_const)) (hv.smooth.comp contDiff_snd)
    (fun r t => by simp [hp t]) (fun r s t e => hi s t (add_right_cancel e))
    (fun r t => by rw [deriv_add_const]; exact hd t) (fun r => hf _) (by simpa using hn)
  simpa using h

private lemma isMeridian_inner_zero {M : Link} {c : ℝ → E} {hc : M.IsExtraCurve c}
    (hce : c = circle (exp (-1)) 0) (hM : ∀ k t, 10 < ‖M.curve k t‖) :
    (M.snoc hc).IsMeridian (Fin.last _) fun t => meridianCircle t + 0 :=
  isMeridian_meridianCircle_inner 0 (by simp [Link.snoc, hce])
    (snoc_others (P := fun x => 1 < ‖x - 0‖) fun k t => by
      rw [sub_zero]; linarith [hM k t])

/-- Replacing the next to last component is adding the new curve before the last one. -/
private lemma isIsotopicUnoriented_replace_snoc {c v d w c' v' : ℝ → E}
    {hc : G.toLink.IsExtraCurve c} {hv : IsFraming c v}
    {hd : (G.snoc hc hv).toLink.IsExtraCurve d} {hw : IsFraming d w}
    (h : ((G.snoc hc hv).snoc hd hw).FitsAt (Fin.last G.numComponents).castSucc c' v')
    {hc' : G.toLink.IsExtraCurve c'} {hv' : IsFraming c' v'}
    {hd' : (G.snoc hc' hv').toLink.IsExtraCurve d} :
    (replace h).IsIsotopicUnoriented ((G.snoc hc' hv').snoc hd' hw) := by
  refine isIsotopicUnoriented_of_eq (Equiv.refl _) fun k => ?_
  change Fin (G.numComponents + 1 + 1) at k
  by_cases hk : k = (Fin.last G.numComponents).castSucc
  · subst hk
    erw [replace_curve_self, replace_framing_self, snoc_curve_castSucc, snoc_curve_last,
      snoc_framing_castSucc, snoc_framing_last]
    exact ⟨rfl, rfl⟩
  erw [replace_curve_of_ne h hk, replace_framing_of_ne h hk]
  cases k using Fin.lastCases with
  | last =>
    erw [snoc_curve_last, snoc_curve_last, snoc_framing_last, snoc_framing_last]
    exact ⟨rfl, rfl⟩
  | cast k =>
    cases k using Fin.lastCases with
    | last => exact absurd rfl hk
    | cast k =>
      erw [snoc_curve_castSucc, snoc_curve_castSucc, snoc_curve_castSucc, snoc_curve_castSucc,
        snoc_framing_castSucc, snoc_framing_castSucc, snoc_framing_castSucc, snoc_framing_castSucc]
      exact ⟨rfl, rfl⟩

/-- The same with one component more after them. -/
private lemma isIsotopicUnoriented_replace_snoc_snoc {c v d w b u c' v' : ℝ → E}
    {hc : G.toLink.IsExtraCurve c} {hv : IsFraming c v}
    {hd : (G.snoc hc hv).toLink.IsExtraCurve d} {hw : IsFraming d w}
    {hb : ((G.snoc hc hv).snoc hd hw).toLink.IsExtraCurve b} {hu : IsFraming b u}
    (h : (((G.snoc hc hv).snoc hd hw).snoc hb hu).FitsAt
      (Fin.last G.numComponents).castSucc.castSucc c' v')
    {hc' : G.toLink.IsExtraCurve c'} {hv' : IsFraming c' v'}
    {hd' : (G.snoc hc' hv').toLink.IsExtraCurve d}
    {hb' : ((G.snoc hc' hv').snoc hd' hw).toLink.IsExtraCurve b} :
    (replace h).IsIsotopicUnoriented (((G.snoc hc' hv').snoc hd' hw).snoc hb' hu) := by
  refine isIsotopicUnoriented_of_eq (Equiv.refl _) fun k => ?_
  change Fin (G.numComponents + 1 + 1 + 1) at k
  by_cases hk : k = (Fin.last G.numComponents).castSucc.castSucc
  · subst hk
    erw [replace_curve_self, replace_framing_self, snoc_curve_castSucc, snoc_curve_castSucc,
      snoc_curve_last, snoc_framing_castSucc, snoc_framing_castSucc, snoc_framing_last]
    exact ⟨rfl, rfl⟩
  erw [replace_curve_of_ne h hk, replace_framing_of_ne h hk]
  cases k using Fin.lastCases with
  | last =>
    erw [snoc_curve_last, snoc_curve_last, snoc_framing_last, snoc_framing_last]
    exact ⟨rfl, rfl⟩
  | cast k =>
    cases k using Fin.lastCases with
    | last =>
      erw [snoc_curve_castSucc, snoc_curve_castSucc, snoc_curve_last, snoc_curve_last,
        snoc_framing_castSucc, snoc_framing_castSucc, snoc_framing_last, snoc_framing_last]
      exact ⟨rfl, rfl⟩
    | cast k =>
      cases k using Fin.lastCases with
      | last => exact absurd rfl hk
      | cast k =>
        erw [snoc_curve_castSucc, snoc_curve_castSucc, snoc_curve_castSucc, snoc_curve_castSucc,
          snoc_curve_castSucc, snoc_curve_castSucc, snoc_framing_castSucc, snoc_framing_castSucc,
          snoc_framing_castSucc, snoc_framing_castSucc, snoc_framing_castSucc,
          snoc_framing_castSucc]
        exact ⟨rfl, rfl⟩

/-- On the way from the meridian circle to the inner circle. -/
private def turningCircle (u t : ℝ) : E :=
  !₂[exp (-1) * (cos (2 * π * t) - (1 - u)), u * (exp (-1) * sin (2 * π * t)),
    (1 - u) * (exp (-1) * sin (2 * π * t))]

private lemma contDiff_turningCircle : ContDiff ℝ ∞ (uncurry turningCircle) :=
  contDiff_euclidean.2 fun j => by
    fin_cases j <;> simp [uncurry, turningCircle] <;> fun_prop

private lemma contDiff_turningCircle_stage (u : ℝ) : ContDiff ℝ ∞ (turningCircle u) :=
  contDiff_euclidean.2 fun j => by fin_cases j <;> simp [turningCircle] <;> fun_prop

private lemma deriv_turningCircle_ne_zero (u t : ℝ) : deriv (turningCircle u) t ≠ 0 := fun h0 => by
  have hd := ((contDiff_turningCircle_stage u).differentiable (by simp) t).hasDerivAt
  rw [h0] at hd
  have hl : HasDerivAt (fun u : ℝ => 2 * π * u) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hd
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hd
  have h2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hd
  simp [Function.comp_def, turningCircle] at h0 h1 h2
  have e0 := h0.unique ((hl.cos.sub_const (1 - u)).const_mul (exp (-1)))
  have e1 := h1.unique ((hl.sin.const_mul (exp (-1))).const_mul u)
  have e2 := h2.unique ((hl.sin.const_mul (exp (-1))).const_mul (1 - u))
  simp [exp_ne_zero, pi_ne_zero] at e0 e1 e2
  have hc : cos (2 * π * t) = 0 := e1.elim (fun h => e2.elim (fun h' => by linarith) id) id
  simpa [e0, hc] using sin_sq_add_cos_sq (2 * π * t)

private lemma turningCircle_eq_imp {u s t : ℝ} (e : turningCircle u s = turningCircle u t) :
    ∃ k : ℤ, t = s + k := by
  have e0 := congrArg (fun p : E => p 0) e
  have e1 := congrArg (fun p : E => p 1) e
  have e2 := congrArg (fun p : E => p 2) e
  simp [turningCircle, exp_ne_zero] at e0 e1 e2
  exact exists_int_of_cos_sin e0 (e1.elim id fun h => e2.elim id fun h' => by linarith)

private lemma norm_turningCircle_le {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    ‖turningCircle u t‖ ≤ 10 := by
  have he := exp_neg_one_le
  have hp := exp_pos (-1)
  refine norm_le_ten ?_
  simp [turningCircle]
  have h1 : exp (-1) ^ 2 ≤ 1 := by nlinarith
  have h2 : (cos (2 * π * t) - (1 - u)) ^ 2 ≤ 9 := by
    nlinarith [neg_one_le_cos (2 * π * t), cos_le_one (2 * π * t), hu.1, hu.2]
  have h3 : u ^ 2 * sin (2 * π * t) ^ 2 + (1 - u) ^ 2 * sin (2 * π * t) ^ 2 ≤ 9 := by
    nlinarith [sin_sq_le_one (2 * π * t), hu.1, hu.2, sq_nonneg (sin (2 * π * t))]
  nlinarith [mul_le_mul h1 (add_le_add h2 h3) (by positivity) zero_le_one]

/-- The meridian circle is turned into the inner circle, keeping a link far away. -/
private lemma exists_turned_meridian {M : Link} (hM : ∀ k t, 10 < ‖M.curve k t‖) :
    ∃ χ : AmbientIsotopy, (∀ k t, χ.toFun 1 (M.curve k t) = M.curve k t) ∧
      ∀ t, χ.toFun 1 (meridianCircle t) = circle (exp (-1)) 0 t := by
  obtain ⟨χ, hχG, hχ⟩ := M.exists_ambientIsotopy_of_extraFamily contDiff_turningCircle fun u hu =>
    ⟨contDiff_turningCircle_stage u, fun t => by simp [turningCircle, mul_add],
      deriv_turningCircle_ne_zero u, fun _ _ => turningCircle_eq_imp, fun k s t e => by
        have := hM k t
        rw [← e] at this
        exact this.not_ge (norm_turningCircle_le hu s)⟩
  refine ⟨χ, hχG, fun t => ?_⟩
  have e0 : meridianCircle t = turningCircle 0 t := by
    ext j; fin_cases j <;> simp [turningCircle, meridianCircle]
  rw [e0, hχ]
  ext j; fin_cases j <;> simp [turningCircle, circle]

/-- A zero-framed inner circle with a meridian framed `-1` is a circle framed `-1` with a
meridian framed zero. -/
private lemma isIsotopicUnoriented_turned {L L' : SpatialFramedLink}
    (hG : ∀ k t, 10 < ‖G.curve k t‖)
    {hin : G.toLink.IsExtraCurve (circle (exp (-1)) 0)}
    (hL : L.IsRinged (G.toLink.snoc hin) (Fin.last _)
      (Fin.snoc (α := fun _ => ℤ) G.framingNumber (-1)) 0)
    (hL' : L'.IsRinged (G.toLink.snoc hin) (Fin.last _)
      (Fin.snoc (α := fun _ => ℤ) G.framingNumber 0) (-1)) : L'.IsIsotopicUnoriented L := by
  obtain ⟨v₀, hv₀, hv₀n, -, -⟩ := exists_innerFraming 0
  have hmi := isMeridian_inner_zero (hc := hin) rfl hG
  set m : ℝ → E := fun t => meridianCircle t + 0 with hmdef
  have hm' := isExtraCurve_meridian hmi
  have hmG : G.toLink.IsExtraCurve m :=
    ⟨hm'.smooth, hm'.periodic, hm'.deriv_ne_zero, hm'.eq_imp,
      fun k s t e => hm'.ne_curve k.castSucc s t
      (e.trans (congrFun (Fin.snoc_castSucc (α := fun _ => ℝ → E) ..).symm t))⟩
  obtain ⟨V, hV, hVn⟩ := exists_framingNumber_eq_apply (G.toLink.snoc hmG) fun _ => -1
  set μ := V (Fin.last G.numComponents)
  have hcur : (G.toLink.snoc hmG).curve (Fin.last G.numComponents) = m := link_snoc_last
  have hμ : IsFraming m μ := hcur ▸ hV (Fin.last G.numComponents)
  have hμn : HasPushOffLinking m μ (-1) := by
    have e := hasPushOffLinking_framingNumber ⟨_, V, hV⟩ (Fin.last G.numComponents)
    rw [show SpatialFramedLink.framingNumber ⟨G.toLink.snoc hmG, V, hV⟩
      (Fin.last G.numComponents) = -1 from hVn _] at e
    exact hcur ▸ e
  have hmF' : (G.snoc hin hv₀).toLink.IsExtraCurve m := isExtraCurve_meridian hmi
  set La := (G.snoc hin hv₀).snoc hmF' hμ
  have hLa : L'.IsIsotopicUnoriented La :=
    hL'.isIsotopicUnoriented (isRinged_pair (hd := hmF') (hw := hμ) hv₀n hμn hmi)
  -- the inner circle is a meridian of the meridian
  have hiM : (G.toLink.snoc hmG).IsMeridian (Fin.last _) (circle (exp (-1)) 0) :=
    isMeridian_inner (by simp [Link.snoc, hmdef])
      (snoc_others (P := fun x => 1 < ‖x‖) fun k t => by linarith [hG k t])
  have hiG : (G.snoc hmG hμ).toLink.IsExtraCurve (circle (exp (-1)) 0) :=
    ⟨hin.smooth, hin.periodic, hin.deriv_ne_zero, hin.eq_imp, fun k s t e => by
        change Fin (G.numComponents + 1) at k
        cases k using Fin.lastCases with
        | last =>
          rw [snoc_curve_last] at e
          exact hmF'.ne_curve (Fin.last _) t s
            (e.symm.trans (congrFun snoc_curve_last.symm s))
        | cast k => rw [snoc_curve_castSucc] at e; exact hin.ne_curve k s t e⟩
  set Lb := (G.snoc hmG hμ).snoc hiG hv₀
  have hswap : La.IsIsotopicUnoriented Lb := snoc_snoc_isIsotopicUnoriented
  obtain ⟨χ, hχG, hχ⟩ := exists_turned_meridian (M := G.toLink) hG
  refine (hLa.trans hswap).trans
    ((isRinged_pair (hd := hiG) (hw := hv₀) hμn hv₀n hiM).isIsotopicUnoriented_of_isotopy
      (M' := G.toLink.snoc hin) χ (Equiv.refl _) hL (fun k => ?_) fun k => rfl)
  change Fin (G.numComponents + 1) at k
  show χ.toFun 1 '' range ((G.toLink.snoc hmG).curve k) = range ((G.toLink.snoc hin).curve k)
  rw [← range_comp]
  refine congrArg range (funext fun t => ?_)
  cases k using Fin.lastCases with
  | last =>
    erw [link_snoc_last, link_snoc_last]
    simpa [hmdef] using hχ t
  | cast k =>
    erw [link_snoc_castSucc, link_snoc_castSucc]
    exact hχG k t

/-- The slide lowers the framing number of the small circle and links it with the second
circle. -/
private theorem exists_slid (hG : ∀ k t, 10 < ‖G.curve k t‖) {n : ℤ} {L : SpatialFramedLink}
    {hin : G.toLink.IsExtraCurve (circle (exp (-1)) 0)}
    (hL : L.IsRinged (G.toLink.snoc hin) (Fin.last _)
      (Fin.snoc (α := fun _ => ℤ) G.framingNumber n) 0) :
    ∃ (w : ℝ → E) (hcr : G.toLink.IsExtraCurve twistedCrescent)
      (hw : IsFraming twistedCrescent w)
      (ho : (G.snoc hcr hw).toLink.IsExtraCurve (circle (exp 1) (-3)))
      (hv : IsFraming (circle (exp 1) (-3)) twistVec) (Y : SpatialFramedLink),
      HasPushOffLinking twistedCrescent w (n - 1) ∧
      Y.IsRinged ((G.snoc hcr hw).snoc ho hv).toLink (Fin.last G.numComponents).castSucc
        ((G.snoc hcr hw).snoc ho hv).framingNumber 0 ∧ L.IsKirbyEquivalent Y := by
  have hG0 : ∀ k t, 10 < ‖G.curve k t - 0‖ := fun k t => by simpa using hG k t
  have htw : IsFraming (circle (exp 1) (-3)) twistVec := twistedBefore.isFraming (1 : Fin 2)
  have htn : HasPushOffLinking (circle (exp 1) (-3)) twistVec (-1) := by
    rw [← framingNumber_twistedBefore]
    exact twistedBefore.hasPushOffLinking_framingNumber (1 : Fin 2)
  obtain ⟨v, hv, hvn, hup, hang⟩ := exists_innerFraming n
  set m : ℝ → E := fun t => meridianCircle t + 0
  have hm : IsFraming m fun _ => ey := isFraming_meridianCircle 0
  have hmn : HasPushOffLinking m (fun _ => ey) 0 := hasPushOffLinking_meridianCircle 0
  have hmi := isMeridian_inner_zero (hc := hin) rfl hG
  set F := G.snoc hin hv
  have hmF : F.toLink.IsExtraCurve m := isExtraCurve_meridian hmi
  have hiso₀ : L.IsIsotopicUnoriented (F.snoc hmF hm) :=
    hL.isIsotopicUnoriented (isRinged_pair hvn hmn hmi)
  -- the outer circle is blown up
  have houtG : ∀ k s t, circle (exp 1) (-3) s ≠ G.curve k t := fun k s t e => by
    have := hG k t
    rw [← e] at this
    linarith [norm_outer_le s]
  have houtF : ∀ k s t, circle (exp 1) (-3) s ≠ F.curve k t := fun k s t e => by
    change Fin (G.numComponents + 1) at k
    cases k using Fin.lastCases with
    | last =>
      rw [snoc_curve_last] at e
      have := congrArg (fun p : E => p 2) e
      simp [circle] at this
    | cast k => rw [snoc_curve_castSucc] at e; exact houtG k s t e
  have hm2 : ∀ s : ℝ, -1 < m s 2 ∧ m s 0 ≤ 0 ∧ -1 < m s 0 ∧ m s 1 = 0 := fun s => by
    have he := exp_neg_one_le
    have := exp_pos (-1)
    simp [m, meridianCircle]
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [neg_one_le_sin (2 * π * s), neg_one_le_cos (2 * π * s),
      cos_le_one (2 * π * s)]
  have ho₀ : (F.snoc hmF hm).toLink.IsExtraCurve (circle (exp 1) (-3)) :=
    isExtraCurve_outer fun k s t e => by
      change Fin (F.numComponents + 1) at k
      cases k using Fin.lastCases with
      | last =>
        rw [snoc_curve_last] at e
        have h2 := congrArg (fun p : E => p 2) e
        simp [circle] at h2
        linarith [(hm2 t).1]
      | cast k => rw [snoc_curve_castSucc] at e; exact houtF k s t e
  have hblow : (F.snoc hmF hm).IsBlowUp ((F.snoc hmF hm).snoc ho₀ htw) :=
    isBlowUp_snoc (contDiff_flatDisc _ _) (fun z _ => injective_fderiv_flatDisc (exp_ne_zero 1) _ z)
      (injective_flatDisc (exp_ne_zero 1) _).injOn (range_circle _ _)
      (fun z hz k t e => by
        change Fin (F.numComponents + 1) at k
        cases k using Fin.lastCases with
        | last =>
          rw [snoc_curve_last] at e
          have h2 := congrArg (fun p : E => p 2) e
          simp [flatDisc] at h2
          linarith [(hm2 t).1]
        | cast k =>
          rw [snoc_curve_castSucc] at e
          change Fin (G.numComponents + 1) at k
          cases k using Fin.lastCases with
          | last =>
            rw [snoc_curve_last] at e
            have h2 := congrArg (fun p : E => p 2) e
            simp [flatDisc, circle] at h2
          | cast k =>
            rw [snoc_curve_castSucc] at e
            have := hG k t
            rw [e] at this
            linarith [norm_flatDisc_le (r := exp 1) (h := -3)
              (by rw [abs_of_pos (exp_pos 1)]; exact exp_one_le) (by norm_num) hz])
      htn (.inr rfl)
  -- the outer circle is moved before the meridian
  have hoF : F.toLink.IsExtraCurve (circle (exp 1) (-3)) := isExtraCurve_outer houtF
  have hmFo : (F.snoc hoF htw).toLink.IsExtraCurve m :=
    ⟨hmF.smooth, hmF.periodic, hmF.deriv_ne_zero, hmF.eq_imp, fun k s t e => by
        change Fin (F.numComponents + 1) at k
        cases k using Fin.lastCases with
        | last =>
          rw [snoc_curve_last] at e
          have h2 := congrArg (fun p : E => p 2) e
          simp [circle] at h2
          linarith [(hm2 s).1]
        | cast k => rw [snoc_curve_castSucc] at e; exact hmF.ne_curve k s t e⟩
  have hswap : ((F.snoc hmF hm).snoc ho₀ htw).IsIsotopicUnoriented
      ((F.snoc hoF htw).snoc hmFo hm) := snoc_snoc_isIsotopicUnoriented
  set B := (F.snoc hoF htw).snoc hmFo hm
  set i : Fin B.numComponents := (Fin.last G.numComponents).castSucc.castSucc
  set j : Fin B.numComponents := (Fin.last (G.numComponents + 1)).castSucc
  have hothers : ∀ k : Fin B.numComponents, k ≠ i → k ≠ j →
      B.curve k = m ∨ ∃ l, B.curve k = G.curve l := fun k hi hj => by
    change Fin (G.numComponents + 1 + 1 + 1) at k
    cases k using Fin.lastCases with
    | last => exact .inl snoc_curve_last
    | cast k =>
      cases k using Fin.lastCases with
      | last => exact absurd rfl hj
      | cast k =>
        cases k using Fin.lastCases with
        | last => exact absurd rfl hi
        | cast k => exact .inr ⟨k, snoc_curve_castSucc _ |>.trans (snoc_curve_castSucc _ |>.trans
            (snoc_curve_castSucc _))⟩
  have hmcr : (G.toLink.snoc (isExtraCurve_add_zero (isExtraCurve_crescent hG0))).IsMeridian
      (Fin.last _) m :=
    isMeridian_meridianCircle_twistedCrescent 0 (by simp [Link.snoc])
      (snoc_others (P := fun x => 1 < ‖x - 0‖) fun k t => by linarith [hG0 k t])
  obtain ⟨h, hslide, -, hnum⟩ := exists_isBandedAlong_twistedCrescent hv hup hang
    (F := B) (i := i) (j := j) (fun e => by simpa [i, j] using congrArg Fin.val e)
    ((snoc_curve_castSucc _).trans ((snoc_curve_castSucc _).trans snoc_curve_last))
    ((snoc_framing_castSucc _).trans ((snoc_framing_castSucc _).trans snoc_framing_last))
    ((snoc_curve_castSucc _).trans snoc_curve_last)
    ((snoc_framing_castSucc _).trans snoc_framing_last)
    (fun k hi hj => by
      rw [Set.disjoint_left]
      rintro x ⟨t, rfl⟩ ⟨q, hq, e⟩
      rcases hothers k hi hj with h | ⟨l, h⟩ <;> rw [h] at e
      · have := chart_zero_pos q
        rw [e] at this
        linarith [(hm2 t).2.1]
      · have := hG l t
        rw [← e] at this
        linarith [norm_chart_le hq])
    (fun k hi hj s hs t u e => by
      obtain ⟨h1, h2⟩ := far_of_pushOff hs t
      rcases hothers k hi hj with h | ⟨l, h⟩ <;> rw [h] at e <;> rw [e] at h1 h2
      · rw [(hm2 u).2.2.2] at h2
        nlinarith [hm2 u]
      · linarith [hG l u])
    (fun k hi hj t u e => by
      rcases hothers k hi hj with h | ⟨l, h⟩ <;> rw [h] at e
      · exact (isExtraCurve_meridian hmcr).ne_curve (Fin.last _) u t
          (e.symm.trans (congrFun (Fin.snoc_last (α := fun _ => ℝ → E) ..).symm t))
      · have := hG l u
        rw [← e] at this
        linarith [norm_twistedCrescent_le t])
  have hcr := isExtraCurve_add_zero (isExtraCurve_crescent hG0)
  have hw := isFraming_slidFraming hv hup hang
  have hwn : HasPushOffLinking twistedCrescent (slidFraming v) (n - 1) := by
    have e := hasPushOffLinking_framingNumber (replace h) i
    rw [replace_curve_self, replace_framing_self, hnum] at e
    convert e using 1
    rw [show B.framingNumber i = n from (snoc_framingNumber_castSucc _).trans
      ((snoc_framingNumber_castSucc _).trans (snoc_framingNumber_last hvn))]
  set F₁ := G.snoc hcr hw
  have ho₁ : F₁.toLink.IsExtraCurve (circle (exp 1) (-3)) := isExtraCurve_outer fun k s t e => by
    change Fin (G.numComponents + 1) at k
    cases k using Fin.lastCases with
    | last => rw [snoc_curve_last] at e; exact twistedCrescent_ne_outer t s e.symm
    | cast k => rw [snoc_curve_castSucc] at e; exact houtG k s t e
  have hmY : ((F₁.snoc ho₁ htw).toLink).IsMeridian (Fin.last G.numComponents).castSucc m :=
    isMeridian_meridianCircle_twistedCrescent 0
      ((snoc_curve_castSucc _).trans (snoc_curve_last.trans (funext fun t => (add_zero _).symm)))
      (snoc_snoc_others (M := G.toLink) (hc := hcr) (hd := ho₁) (P := fun x => 1 < ‖x - 0‖)
        (fun k t => by linarith [hG0 k t]) fun t => by
        have h2 : 3 ≤ ‖circle (exp 1) (-3) t‖ := by
          refine le_trans ?_ (PiLp.norm_apply_le _ (2 : Fin 3))
          simp [circle]
        rw [sub_zero]; linarith)
  have hmY' : (F₁.snoc ho₁ htw).toLink.IsExtraCurve m := isExtraCurve_meridian hmY
  set Y := (F₁.snoc ho₁ htw).snoc hmY' hm
  have hiso₁ : (replace h).IsIsotopicUnoriented Y := isIsotopicUnoriented_replace_snoc_snoc h
  refine ⟨_, hcr, hw, ho₁, htw, Y, hwn, isRinged_snoc hmY hmn, ?_⟩
  exact ((((Relation.EqvGen.rel _ _ (.inl hiso₀)).trans _ _ _
    (.rel _ _ (.inr (.inl hblow)))).trans _ _ _ (.rel _ _ (.inl hswap))).trans _ _ _
      (.rel _ _ (.inr (.inr (.inr hslide))))).trans _ _ _ (.rel _ _ (.inl hiso₁))

/-- Past the lifted crescent the outer circle is blown down. -/
private lemma exists_blown_down (hG : ∀ k t, 10 < ‖G.curve k t‖) {a : E}
    (hGa : ∀ k t, 10 < ‖G.curve k t - a‖)
    (houta : ∀ z, ‖z‖ ≤ 1 → 10 < ‖flatDisc (exp 1) (-3) z - a‖) {w : ℝ → E} {n : ℤ}
    {hca : G.toLink.IsExtraCurve fun t => twistedCrescent t + a}
    {hwa : IsFraming (fun t => twistedCrescent t + a) w}
    (hwan : HasPushOffLinking (fun t => twistedCrescent t + a) w n)
    {htw : IsFraming (circle (exp 1) (-3)) twistVec}
    {ho : (G.snoc hca hwa).toLink.IsExtraCurve (circle (exp 1) (-3))} :
    ∃ Y L₁ : SpatialFramedLink,
      Y.IsRinged ((G.snoc hca hwa).snoc ho htw).toLink (Fin.last G.numComponents).castSucc
        ((G.snoc hca hwa).snoc ho htw).framingNumber 0 ∧
      L₁.IsRinged (G.toLink.snoc hca) (Fin.last _)
        (Fin.snoc (α := fun _ => ℤ) G.framingNumber n) 0 ∧ L₁.IsKirbyEquivalent Y := by
  set F := G.snoc hca hwa
  have hm : IsFraming (fun t => meridianCircle t + a) fun _ => ey := isFraming_meridianCircle a
  have hmn : HasPushOffLinking (fun t => meridianCircle t + a) (fun _ => ey) 0 :=
    hasPushOffLinking_meridianCircle a
  have hota : ∀ t, 10 < ‖circle (exp 1) (-3) t - a‖ := fun t => by
    obtain ⟨z, hz, e⟩ := (range_circle (exp 1) (-3)).subset ⟨t, rfl⟩
    rw [← e]
    exact houta z (mem_sphere_zero_iff_norm.1 hz).le
  have hmY : (F.snoc ho htw).toLink.IsMeridian (Fin.last G.numComponents).castSucc
      fun t => meridianCircle t + a :=
    isMeridian_meridianCircle_twistedCrescent a ((snoc_curve_castSucc _).trans snoc_curve_last)
      (snoc_snoc_others (M := G.toLink) (hc := hca) (hd := ho) (P := fun x => 1 < ‖x - a‖)
        (fun k t => by linarith [hGa k t]) fun t => by linarith [hota t])
  have hmY' := isExtraCurve_meridian hmY
  have hm₁ : (G.toLink.snoc hca).IsMeridian (Fin.last _) fun t => meridianCircle t + a :=
    isMeridian_meridianCircle_twistedCrescent a link_snoc_last
      (snoc_others (P := fun x => 1 < ‖x - a‖) fun k t => by linarith [hGa k t])
  have hmF : F.toLink.IsExtraCurve fun t => meridianCircle t + a := isExtraCurve_meridian hm₁
  set L₁ := F.snoc hmF hm
  have hout : ∀ z, ‖z‖ ≤ 1 → ∀ k t, L₁.curve k t ≠ flatDisc (exp 1) (-3) z := fun z hz k t e => by
    change Fin (G.numComponents + 1 + 1) at k
    cases k using Fin.lastCases with
    | last =>
      erw [snoc_curve_last] at e
      have := houta z hz
      rw [← e, add_sub_cancel_right] at this
      linarith [norm_meridianCircle_le t]
    | cast k =>
      cases k using Fin.lastCases with
      | last =>
        erw [snoc_curve_castSucc, snoc_curve_last] at e
        have := houta z hz
        rw [← e, add_sub_cancel_right] at this
        linarith [norm_twistedCrescent_le t]
      | cast k =>
        erw [snoc_curve_castSucc, snoc_curve_castSucc] at e
        have := hG k t
        rw [e] at this
        linarith [norm_flatDisc_le (r := exp 1) (h := -3)
          (by rw [abs_of_pos (exp_pos 1)]; exact exp_one_le) (by norm_num) hz]
  have ho₁ : L₁.toLink.IsExtraCurve (circle (exp 1) (-3)) := isExtraCurve_outer fun k s t e => by
    obtain ⟨z, hz, hz'⟩ := (range_circle (exp 1) (-3)).subset ⟨s, rfl⟩
    exact hout z (mem_sphere_zero_iff_norm.1 hz).le k t (e.symm.trans hz'.symm)
  have hblow : L₁.IsBlowUp (L₁.snoc ho₁ htw) :=
    isBlowUp_snoc (contDiff_flatDisc _ _) (fun z _ => injective_fderiv_flatDisc (exp_ne_zero 1) _ z)
      (injective_flatDisc (exp_ne_zero 1) _).injOn (range_circle _ _) hout
      (twistedBefore.hasPushOffLinking_framingNumber (1 : Fin 2))
      (.inr framingNumber_twistedBefore)
  have hswap : (L₁.snoc ho₁ htw).IsIsotopicUnoriented ((F.snoc ho htw).snoc hmY' hm) :=
    snoc_snoc_isIsotopicUnoriented
  exact ⟨_, L₁, isRinged_snoc hmY hmn, isRinged_pair hwan hmn hm₁,
    (Relation.EqvGen.rel _ _ (.inr (.inl hblow))).trans _ _ _ (.rel _ _ (.inl hswap))⟩

/-- An isotopy that shrinks the lifted crescent carries its pair to the lifted inner pair. -/
private lemma isIsotopicUnoriented_shrunk {a : E} {ψ : AmbientIsotopy}
    (hψG : ∀ k t, ψ.toFun 1 (G.curve k t) = G.curve k t)
    (hψ : ψ.toFun 1 '' range (fun t => twistedCrescent t + a) =
      range fun t => circle (exp (-1)) 0 t + a)
    {hca : G.toLink.IsExtraCurve fun t => twistedCrescent t + a}
    {hia : G.toLink.IsExtraCurve fun t => circle (exp (-1)) 0 t + a}
    {f : Fin (G.numComponents + 1) → ℤ} {L L' : SpatialFramedLink}
    (hL : L.IsRinged (G.toLink.snoc hca) (Fin.last _) f 0)
    (hL' : L'.IsRinged (G.toLink.snoc hia) (Fin.last _) f 0) : L.IsIsotopicUnoriented L' := by
  refine hL.isIsotopicUnoriented_of_isotopy (M' := G.toLink.snoc hia) ψ (Equiv.refl _) hL'
    (fun k => ?_) fun k => rfl
  change Fin (G.numComponents + 1) at k
  show ψ.toFun 1 '' range ((G.toLink.snoc hca).curve k) = range ((G.toLink.snoc hia).curve k)
  cases k using Fin.lastCases with
  | last =>
    erw [link_snoc_last, link_snoc_last]
    exact hψ
  | cast k =>
    erw [link_snoc_castSucc, link_snoc_castSucc]
    rw [← range_comp]
    exact congrArg range (funext (hψG k))

/-- The numbers of two links with two more components are compared one by one. -/
private lemma framingNumber_snoc_snoc {c v c' v' d w : ℝ → E} {hc : G.toLink.IsExtraCurve c}
    {hv : IsFraming c v} {hc' : G.toLink.IsExtraCurve c'} {hv' : IsFraming c' v'}
    {hd : (G.snoc hc hv).toLink.IsExtraCurve d} {hd' : (G.snoc hc' hv').toLink.IsExtraCurve d}
    {hw : IsFraming d w} {n m : ℤ} (hn : HasPushOffLinking c v n) (hn' : HasPushOffLinking c' v' n)
    (hm : HasPushOffLinking d w m) :
    ((G.snoc hc' hv').snoc hd' hw).framingNumber = ((G.snoc hc hv).snoc hd hw).framingNumber := by
  rw [framingNumber_snoc hm, framingNumber_snoc hm, framingNumber_snoc hn, framingNumber_snoc hn']
  rfl

/-- Through the lifted crescent the framing number of the small circle falls by one. -/
private theorem exists_radius_step :
    ∃ R, 10 ≤ R ∧ ∀ {G : SpatialFramedLink}, (∀ k t, R < ‖G.curve k t‖) →
      ∀ {hin : G.toLink.IsExtraCurve (circle (exp (-1)) 0)} (n : ℤ) {L L' : SpatialFramedLink},
      L.IsRinged (G.toLink.snoc hin) (Fin.last _)
        (Fin.snoc (α := fun _ => ℤ) G.framingNumber n) 0 →
      L'.IsRinged (G.toLink.snoc hin) (Fin.last _)
        (Fin.snoc (α := fun _ => ℤ) G.framingNumber (n - 1)) 0 → L.IsKirbyEquivalent L' := by
  obtain ⟨R₀, hR₀⟩ := exists_twistedCrescent_shrink
  refine ⟨max R₀ 10, le_max_right _ _, fun {G} hGR {hin} n {L L'} hL hL' => ?_⟩
  set R := max R₀ 10
  have hR : (10 : ℝ) ≤ R := le_max_right _ _
  have hG : ∀ k t, 10 < ‖G.curve k t‖ := fun k t => hR.trans_lt (hGR k t)
  obtain ⟨w, hcr, hw, ho, htw, Y, hwn, hY, hLY⟩ := exists_slid hG hL
  -- a direction that is generic for both links
  obtain ⟨v, hv₁, hv₂⟩ : ∃ v : ℝ × ℝ,
      (shearLink ((G.snoc hcr hw).snoc ho htw).toLink v).IsGeneric ∧
      (shearLink (G.toLink.snoc hin) v).IsGeneric := by
    by_contra h
    push Not at h
    have hsub : (univ : Set (ℝ × ℝ)) ⊆
        {v | ¬ (shearLink ((G.snoc hcr hw).snoc ho htw).toLink v).IsGeneric} ∪
        {v | ¬ (shearLink (G.toLink.snoc hin) v).IsGeneric} := fun v _ =>
      (em (shearLink ((G.snoc hcr hw).snoc ho htw).toLink v).IsGeneric).symm.imp id (h v)
    have := measure_mono_null hsub
      (measure_union_null (volume_not_isGeneric_shearLink _) (volume_not_isGeneric_shearLink _))
    exact (isOpen_univ.measure_pos volume univ_nonempty).ne' this
  obtain ⟨B, hB⟩ := G.toLink.isCompact_image.isBounded.subset_closedBall 0
  obtain ⟨C, hC₁, hC₂, hC⟩ := ((eventually_isKirbyEquivalent_lifted hv₁
    (Fin.last G.numComponents).castSucc).and
    ((eventually_isKirbyEquivalent_lifted hv₂ (Fin.last G.numComponents)).and
      (eventually_gt_atTop (max B 10 + R)))).exists
  set a : E := C • !₂[-v.1, -v.2, 1] with ha
  have hfar : ∀ x : E, ‖x‖ ≤ max B 10 → R < ‖x - a‖ := fun x hx => by
    have h2 : C ≤ ‖a‖ := by
      refine le_trans ?_ (PiLp.norm_apply_le a (2 : Fin 3))
      simp [a]
      exact le_abs_self C
    have := norm_sub_norm_le a x
    rw [norm_sub_rev] at this
    linarith
  have hGa : ∀ k t, R < ‖G.curve k t - a‖ := fun k t => hfar _ <|
    le_trans (mem_closedBall_zero_iff.1 (hB (mem_iUnion.2 ⟨k, t, rfl⟩))) (le_max_left _ _)
  have hGa' : ∀ k t, 10 < ‖G.curve k t - a‖ := fun k t => hR.trans_lt (hGa k t)
  have houta : ∀ z, ‖z‖ ≤ 1 → 10 < ‖flatDisc (exp 1) (-3) z - a‖ := fun z hz =>
    hR.trans_lt (hfar _ (((norm_flatDisc_le (by rw [abs_of_pos (exp_pos 1)]; exact exp_one_le)
      (by norm_num) hz).trans (by norm_num)).trans (le_max_right _ _)))
  obtain ⟨hwa, hwan⟩ := translate contDiff_twistedCrescent twistedCrescent_periodic
    deriv_twistedCrescent_ne_zero (fun _ _ => twistedCrescent_eq_imp) hw hwn a
  have hca := isExtraCurve_crescent hGa'
  have ho₂ : (G.snoc hca hwa).toLink.IsExtraCurve (circle (exp 1) (-3)) :=
    isExtraCurve_outer fun k s t e => by
      change Fin (G.numComponents + 1) at k
      cases k using Fin.lastCases with
      | last =>
        rw [snoc_curve_last] at e
        obtain ⟨z, hz, hz'⟩ := (range_circle (exp 1) (-3)).subset ⟨s, rfl⟩
        have h1 := houta z (mem_sphere_zero_iff_norm.1 hz).le
        rw [hz', e, add_sub_cancel_right] at h1
        linarith [norm_twistedCrescent_le t]
      | cast k =>
        rw [snoc_curve_castSucc] at e
        have := hG k t
        rw [← e] at this
        linarith [norm_outer_le s]
  obtain ⟨Y₂, L₁, hY₂, hL₁, hLY₂⟩ := exists_blown_down hG hGa' houta hwan (htw := htw) (ho := ho₂)
  have hg := framingNumber_snoc_snoc (hd := ho) (hd' := ho₂) (hw := htw) hwn hwan
    (twistedBefore.hasPushOffLinking_framingNumber (1 : Fin 2))
  have hYY₂ : Y.IsKirbyEquivalent Y₂ := by
    refine hC₁ (M' := ((G.snoc hca hwa).snoc ho₂ htw).toLink) (Equiv.refl _) hY (hg ▸ hY₂)
      (fun k hk => ?_) ?_
    · change Fin (G.numComponents + 1 + 1) at k
      refine congrArg range ?_
      cases k using Fin.lastCases with
      | last => exact snoc_curve_last.trans snoc_curve_last.symm
      | cast k =>
        cases k using Fin.lastCases with
        | last => exact absurd rfl hk
        | cast k =>
          erw [snoc_curve_castSucc, snoc_curve_castSucc, snoc_curve_castSucc, snoc_curve_castSucc]
    · refine congrArg range (((snoc_curve_castSucc _).trans snoc_curve_last).trans
        (funext fun t => ?_))
      erw [snoc_curve_castSucc, snoc_curve_last]
  -- the crescent shrinks to the lifted inner circle
  obtain ⟨ψ, hψG, hψ⟩ := hR₀ G.toLink a fun k t => (le_max_left _ _).trans_lt (hGa k t)
  have hia := isExtraCurve_inner hGa'
  obtain ⟨L₃, hL₃⟩ := SpatialFramedLink.exists_isRinged (G.toLink.snoc hia) (Fin.last _)
    (Fin.snoc (α := fun _ => ℤ) G.framingNumber (n - 1)) 0
  -- and is lifted back
  have hL₃L' : L'.IsKirbyEquivalent L₃ := by
    refine hC₂ (M' := G.toLink.snoc hia) (Equiv.refl _) hL' hL₃ (fun k hk => ?_) ?_
    · change Fin (G.numComponents + 1) at k
      cases k using Fin.lastCases with
      | last => exact absurd rfl hk
      | cast k =>
        erw [link_snoc_castSucc, link_snoc_castSucc]
    · erw [link_snoc_last, link_snoc_last]
  exact (((hLY.trans _ _ _ hYY₂).trans _ _ _ (.symm _ _ hLY₂)).trans _ _ _
    (.rel _ _ (.inl (isIsotopicUnoriented_shrunk hψG hψ hL₁ hL₃)))).trans _ _ _ (.symm _ _ hL₃L')

/-- At framing number `-1` the pair comes from two blow-ups and a slide. -/
private theorem exists_radius_base :
    ∃ R, ∀ {G : SpatialFramedLink}, (∀ k t, R < ‖G.curve k t‖) →
      ∀ {hin : G.toLink.IsExtraCurve (circle (exp (-1)) 0)} {L : SpatialFramedLink},
      L.IsRinged (G.toLink.snoc hin) (Fin.last _)
        (Fin.snoc (α := fun _ => ℤ) G.framingNumber (-1)) 0 → L.IsKirbyEquivalent G := by
  obtain ⟨R₀, hR₀⟩ := exists_twistedCrescent_shrink
  refine ⟨max R₀ 10, fun {G} hGR {hin L} hL => ?_⟩
  have hG : ∀ k t, 10 < ‖G.curve k t‖ := fun k t => (le_max_right _ _).trans_lt (hGR k t)
  have hG0 : ∀ k t, 10 < ‖G.curve k t - 0‖ := fun k t => by simpa using hG k t
  have htw : IsFraming (circle (exp 1) (-3)) twistVec := twistedBefore.isFraming (1 : Fin 2)
  have htn : HasPushOffLinking (circle (exp 1) (-3)) twistVec (-1) := by
    rw [← framingNumber_twistedBefore]
    exact twistedBefore.hasPushOffLinking_framingNumber (1 : Fin 2)
  -- two blow-ups
  obtain ⟨v, hv, hvn, hup, hang⟩ := exists_innerFraming 1
  have hblow₁ : G.IsBlowUp (G.snoc hin hv) :=
    isBlowUp_snoc (contDiff_flatDisc _ _)
      (fun z _ => injective_fderiv_flatDisc (exp_ne_zero (-1)) _ z)
      (injective_flatDisc (exp_ne_zero (-1)) _).injOn (range_circle _ _)
      (fun z hz k t e => by
        have := hG k t
        rw [e] at this
        linarith [norm_flatDisc_le (r := exp (-1)) (h := 0)
          (by rw [abs_of_pos (exp_pos _)]; linarith [exp_neg_one_le]) (by norm_num) hz])
      hvn (.inl rfl)
  set F := G.snoc hin hv
  have hdisc : ∀ z, ‖z‖ ≤ 1 → ∀ k t, F.curve k t ≠ flatDisc (exp 1) (-3) z := fun z hz k t e => by
    change Fin (G.numComponents + 1) at k
    cases k using Fin.lastCases with
    | last =>
      rw [snoc_curve_last] at e
      have := congrArg (fun p : E => p 2) e
      simp [flatDisc, circle] at this
    | cast k =>
      rw [snoc_curve_castSucc] at e
      have := hG k t
      rw [e] at this
      linarith [norm_flatDisc_le (r := exp 1) (h := -3)
        (by rw [abs_of_pos (exp_pos 1)]; exact exp_one_le) (by norm_num) hz]
  have hoF : F.toLink.IsExtraCurve (circle (exp 1) (-3)) := isExtraCurve_outer fun k s t e => by
    obtain ⟨z, hz, hz'⟩ := (range_circle (exp 1) (-3)).subset ⟨s, rfl⟩
    exact hdisc z (mem_sphere_zero_iff_norm.1 hz).le k t (e.symm.trans hz'.symm)
  have hblow₂ : F.IsBlowUp (F.snoc hoF htw) :=
    isBlowUp_snoc (contDiff_flatDisc _ _) (fun z _ => injective_fderiv_flatDisc (exp_ne_zero 1) _ z)
      (injective_flatDisc (exp_ne_zero 1) _).injOn (range_circle _ _) hdisc htn (.inr rfl)
  -- the slide
  set B := F.snoc hoF htw
  set i : Fin B.numComponents := (Fin.last G.numComponents).castSucc
  set j : Fin B.numComponents := Fin.last (G.numComponents + 1)
  have hothers : ∀ k : Fin B.numComponents, k ≠ i → k ≠ j → ∃ l, B.curve k = G.curve l :=
    fun k hi hj => by
      change Fin (G.numComponents + 1 + 1) at k
      cases k using Fin.lastCases with
      | last => exact absurd rfl hj
      | cast k =>
        cases k using Fin.lastCases with
        | last => exact absurd rfl hi
        | cast k => exact ⟨k, (snoc_curve_castSucc _).trans (snoc_curve_castSucc _)⟩
  obtain ⟨h, hslide, -, hnum⟩ := exists_isBandedAlong_twistedCrescent hv hup hang
    (F := B) (i := i) (j := j) (fun e => by simpa [i, j] using congrArg Fin.val e)
    ((snoc_curve_castSucc _).trans snoc_curve_last)
    ((snoc_framing_castSucc _).trans snoc_framing_last) snoc_curve_last snoc_framing_last
    (fun k hi hj => by
      rw [Set.disjoint_left]
      rintro x ⟨t, rfl⟩ ⟨q, hq, e⟩
      obtain ⟨l, h⟩ := hothers k hi hj
      rw [h] at e
      have := hG l t
      rw [← e] at this
      linarith [norm_chart_le hq])
    (fun k hi hj s hs t u e => by
      obtain ⟨l, h⟩ := hothers k hi hj
      rw [h] at e
      have := hG l u
      rw [← e] at this
      linarith [(far_of_pushOff hs t).1])
    (fun k hi hj t u e => by
      obtain ⟨l, h⟩ := hothers k hi hj
      rw [h] at e
      have := hG l u
      rw [← e] at this
      linarith [norm_twistedCrescent_le t])
  have hw := isFraming_slidFraming hv hup hang
  have hwn : HasPushOffLinking twistedCrescent (slidFraming v) 0 := by
    have e := hasPushOffLinking_framingNumber (replace h) i
    rw [replace_curve_self, replace_framing_self, hnum] at e
    convert e using 1
    rw [show B.framingNumber i = 1 from (snoc_framingNumber_castSucc _).trans
      (snoc_framingNumber_last hvn)]
    norm_num
  have hcr : G.toLink.IsExtraCurve twistedCrescent :=
    isExtraCurve_add_zero (isExtraCurve_crescent hG0)
  set F₁ := G.snoc hcr hw
  have ho₁ : F₁.toLink.IsExtraCurve (circle (exp 1) (-3)) := isExtraCurve_outer fun k s t e => by
    change Fin (G.numComponents + 1) at k
    cases k using Fin.lastCases with
    | last => rw [snoc_curve_last] at e; exact twistedCrescent_ne_outer t s e.symm
    | cast k =>
      rw [snoc_curve_castSucc] at e
      have := hG k t
      rw [← e] at this
      linarith [norm_outer_le s]
  set Y := F₁.snoc ho₁ htw
  have hiso₁ : (replace h).IsIsotopicUnoriented Y := isIsotopicUnoriented_replace_snoc h
  have hY : Y.IsRinged (G.toLink.snoc hcr) (Fin.last _)
      (Fin.snoc (α := fun _ => ℤ) G.framingNumber 0) (-1) :=
    isRinged_pair hwn htn (isMeridian_outer (by simp [Link.snoc])
      (snoc_others (P := fun x => 6 < ‖x‖) fun k t => by linarith [hG k t]))
  -- the crescent shrinks
  obtain ⟨ψ, hψG, hψ⟩ := hR₀ G.toLink 0 fun k t => by
    rw [sub_zero]; exact (le_max_left _ _).trans_lt (hGR k t)
  simp only [add_zero] at hψ
  obtain ⟨L', hL'⟩ := SpatialFramedLink.exists_isRinged (G.toLink.snoc hin) (Fin.last _)
    (Fin.snoc (α := fun _ => ℤ) G.framingNumber 0) (-1)
  have hYL' : Y.IsIsotopicUnoriented L' := by
    refine hY.isIsotopicUnoriented_of_isotopy (M' := G.toLink.snoc hin) ψ (Equiv.refl _) hL'
      (fun k => ?_) fun k => rfl
    change Fin (G.numComponents + 1) at k
    show ψ.toFun 1 '' range ((G.toLink.snoc hcr).curve k) = range ((G.toLink.snoc hin).curve k)
    cases k using Fin.lastCases with
    | last =>
      erw [link_snoc_last, link_snoc_last]
      exact hψ
    | cast k =>
      erw [link_snoc_castSucc, link_snoc_castSucc]
      rw [← range_comp]
      exact congrArg range (funext (hψG k))
  refine .symm _ _ ((((Relation.EqvGen.rel _ _ (.inr (.inl hblow₁))).trans _ _ _
    (.rel _ _ (.inr (.inl hblow₂)))).trans _ _ _ (.rel _ _ (.inr (.inr (.inr hslide))))).trans _ _ _
      ((Relation.EqvGen.rel _ _ (.inl hiso₁)).trans _ _ _
        ((Relation.EqvGen.rel _ _ (.inl hYL')).trans _ _ _
          (.rel _ _ (.inl (isIsotopicUnoriented_turned hG hL hL'))))))

/-- Outside some ball, a small circle of any framing number with a zero-framed meridian is
deleted. -/
theorem exists_radius_deletion :
    ∃ R, 10 ≤ R ∧ ∀ {G : SpatialFramedLink}, (∀ k t, R < ‖G.curve k t‖) →
      ∀ {hin : G.toLink.IsExtraCurve (circle (exp (-1)) 0)} (n : ℤ) {L : SpatialFramedLink},
      L.IsRinged (G.toLink.snoc hin) (Fin.last _)
        (Fin.snoc (α := fun _ => ℤ) G.framingNumber n) 0 → L.IsKirbyEquivalent G := by
  obtain ⟨R₁, hR₁, step⟩ := exists_radius_step
  obtain ⟨R₂, base⟩ := exists_radius_base
  refine ⟨max R₁ R₂, hR₁.trans (le_max_left _ _), fun {G} hG {hin} n => ?_⟩
  have h₁ := step (G := G) (fun k t => (le_max_left _ _).trans_lt (hG k t)) (hin := hin)
  induction n using Int.inductionOn' (b := -1) with
  | zero => exact fun hL => base (fun k t => (le_max_right _ _).trans_lt (hG k t)) hL
  | succ k _ ih =>
    intro L hL
    obtain ⟨L', hL'⟩ := SpatialFramedLink.exists_isRinged (G.toLink.snoc hin) (Fin.last _)
      (Fin.snoc (α := fun _ => ℤ) G.framingNumber k) 0
    exact (h₁ (k + 1) hL (by rwa [add_sub_cancel_right])).trans _ _ _ (ih hL')
  | pred k _ ih =>
    intro L hL
    obtain ⟨L', hL'⟩ := SpatialFramedLink.exists_isRinged (G.toLink.snoc hin) (Fin.last _)
      (Fin.snoc (α := fun _ => ℤ) G.framingNumber k) 0
    exact (Relation.EqvGen.symm _ _ (h₁ k hL' hL)).trans _ _ _ (ih hL')

end Canon.SurgeryExamples
