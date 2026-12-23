import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.DiscArcs
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.HalfPlaneChart
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FennRourke.FingerArcs
import Canon.Other.Proofs.Lemmas.Manifold.Unknot.Tube

/-!
# Pushing a finger out of a side of the band

A motion of the plane with compact support in the disc of radius two carries the side
`re = -1`, `|im| ≤ 2` onto the finger.

## Main results

* `Canon.exists_motion_fingerArc`
-/

noncomputable section

open Set Filter Metric Real
open scoped Topology ContDiff Manifold

namespace Canon

variable {d : ℝ}

/-- The side `re = -1` of the band in horizontal coordinates. -/
def bandLeftSide : Set ℂ := (fun Y : ℝ => (⟨-1, Y⟩ : ℂ)) '' Icc (-2) 2

/-- Before it has reached the side evenly the finger lies in the disc of radius `5 / 3`. -/
lemma sq_norm_fingerArc_le (hd : 0 < d) (hd' : d ≤ 1 / 4) {y : ℝ} (h : |y| ≤ 7 / 2) :
    ‖fingerArc d y‖ ^ 2 ≤ 25 / 9 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  rcases le_or_gt |y| (5 / 2) with h5 | h5
  · rw [fingerArc_of_abs_le d h5]
    have hR := half_le_sq_arcRadius y
    have hR' : arcRadius y ≤ 5 / 2 := by
      rcases le_or_gt 1 |y| with h1 | h1
      · rwa [arcRadius_of_one_le h1]
      · nlinarith [sq_arcRadius_le h1.le, arcRadius_pos y]
    have hx := abs_le.1 (abs_arcTurn_le y)
    have hR'' : 7 / 10 ≤ arcRadius y := by nlinarith [arcRadius_pos y]
    have hdR : d * (arcRadius y - 1) ≤ 3 / 8 := by
      nlinarith [mul_le_mul_of_nonneg_left (show arcRadius y - 1 ≤ 3 / 2 by linarith) hd.le]
    have hdR' : -(3 / 40) ≤ d * (arcRadius y - 1) := by
      nlinarith [mul_le_mul_of_nonneg_left (show -(3 / 10) ≤ arcRadius y - 1 by linarith) hd.le]
    simp only
    nlinarith [sq_nonneg (40 / 9 * arcTurn y)]
  · have hre : |(fingerArc d y).re| ≤ 1 :=
      abs_le.2 ⟨(fingerArc_re_mem hd hd' y).1,
        (fingerArc_re_le hd hd' (by linarith)).trans (by linarith)⟩
    have him : |(fingerArc d y).im| ≤ 4 / 3 := by
      have key : ∀ z : ℝ, 5 / 2 < z → z ≤ 7 / 2 → |(fingerArc d z).im| ≤ 4 / 3 := fun z h₁ h₂ => by
        have e : (fingerArc d z).im = 40 / 9 * (1 / 4 + tailShift z) := by
          simp [fingerArc, fingerTurn, arcTurn_of_ge (show 1 ≤ z by linarith)]
        rw [e, abs_le]
        constructor <;> nlinarith [tailShift_pos h₁, tailShift_le h₁.le]
      rcases lt_abs.1 h5 with h' | h'
      · exact key y h' (abs_le.1 h).2
      · simpa [fingerArc_im_neg] using key (-y) h' (by linarith [(abs_le.1 h).1])
    nlinarith [abs_le.1 hre, abs_le.1 him]

/-- Late on, either end of the finger runs along the side. -/
lemma fingerArc_of_abs_ge (d : ℝ) {y : ℝ} (h : 7 / 2 ≤ |y|) :
    fingerArc d y = ⟨-1, if 0 ≤ y then (5 + 2 * y) / 9 else -(5 - 2 * y) / 9⟩ := by
  rcases le_abs.1 h with h' | h'
  · rw [fingerArc_of_ge d h', if_pos (by linarith)]
  · have e := fingerArc_of_ge d h'
    rw [fingerArc_neg, ← eq_comm] at e
    rw [← Complex.conj_conj (fingerArc d y), ← e, if_neg (by linarith)]
    apply Complex.ext <;> simp
    ring

/-- The height from which on the finger is outside the open disc of radius two. -/
private def discFoot : ℝ := (9 * √3 - 5) / 2

private lemma discFoot_mem : discFoot ∈ Ioo (5 : ℝ) (13 / 2) := by
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have := Real.sqrt_nonneg 3
  unfold discFoot
  constructor <;> nlinarith

/-- A motion with compact support in the disc of radius two carries the side onto the finger. -/
theorem exists_motion_fingerArc (hd : 0 < d) (hd' : d ≤ 1 / 4) :
    ∃ (T : LinkMotion 𝓘(ℝ, ℂ) ℂ) (K : Set ℂ), IsCompact K ∧ K ⊆ ball 0 2 ∧
      (∀ τ, ∀ x ∉ K, T.toFun τ x = x) ∧
      T.toFun 1 '' bandLeftSide = fingerArc d '' Icc (-(13 / 2)) (13 / 2) := by
  obtain ⟨hD, hD'⟩ := discFoot_mem
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h30 : 0 < √3 := by positivity
  set u : ℝ → ℂ := fun t => ⟨-1 / 2, √3 / 2 * (2 * t - 1)⟩
  set v : ℝ → ℂ := fun t => (1 / 2 : ℝ) • fingerArc d (discFoot * (2 * t - 1))
  have hline : ∀ a t : ℝ, HasDerivAt (fun t : ℝ => a * (2 * t - 1)) (a * 2) t := fun a t => by
    simpa using (((hasDerivAt_id' t).const_mul (2 : ℝ)).sub_const 1).const_mul a
  have hus : ContDiff ℝ ∞ u := UnknotTube.contDiff_mk contDiff_const
    (contDiff_const.mul ((contDiff_const.mul contDiff_id).sub contDiff_const))
  have hvs : ContDiff ℝ ∞ v := ((contDiff_fingerArc d).comp
    (contDiff_const.mul ((contDiff_const.mul contDiff_id).sub contDiff_const))).const_smul _
  have hvd : ∀ t, deriv v t = (1 / 2 : ℝ) • (discFoot * 2) •
      deriv (fingerArc d) (discFoot * (2 * t - 1)) := fun t =>
    ((((contDiff_fingerArc d).differentiable (by simp) _).hasDerivAt.scomp t
      (hline discFoot t)).const_smul (1 / 2 : ℝ)).deriv
  have hvn : ∀ t, ‖v t‖ = ‖fingerArc d (discFoot * (2 * t - 1))‖ / 2 := fun t => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
  have hsqu : ∀ t, ‖u t‖ ^ 2 = (1 + 3 * (2 * t - 1) ^ 2) / 4 := fun t => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [u]
    linear_combination (2 * t - 1) ^ 2 / 4 * h3
  -- the height of the finger late on
  have hlate : ∀ y, 7 / 2 ≤ |y| → |y| ≤ discFoot →
      (4 / 3 ≤ |(fingerArc d y).im| ∧ |(fingerArc d y).im| ≤ √3) ∧ (fingerArc d y).re = -1 ∧
        (|y| < discFoot → |(fingerArc d y).im| < √3) := fun y h₁ h₂ => by
    rw [fingerArc_of_abs_ge d h₁]
    have e : |if 0 ≤ y then (5 + 2 * y) / 9 else -(5 - 2 * y) / 9| = (5 + 2 * |y|) / 9 := by
      split_ifs with h
      · rw [abs_of_nonneg h, abs_of_nonneg (by linarith)]
      · rw [abs_of_neg (not_le.1 h), abs_of_neg (by linarith)]; ring
    simp only [e, discFoot] at h₂ ⊢
    exact ⟨⟨by linarith, by linarith⟩, trivial, fun h => by linarith⟩
  have hend : ∀ t, t = 0 ∨ t = 1 → v t = u t := fun t ht => by
    have hf : fingerArc d discFoot = ⟨-1, √3⟩ := by
      rw [fingerArc_of_ge d (by linarith), discFoot]
      congr 1; ring
    rcases ht with rfl | rfl
    · simp only [u, v, mul_zero, zero_sub, mul_neg, mul_one, fingerArc_neg, hf]
      apply Complex.ext <;> simp <;> ring
    · simp only [u, v, mul_one, show (2 : ℝ) - 1 = 1 by norm_num, hf]
      apply Complex.ext <;> simp <;> ring
  have hu1 : ∀ t, t = 0 ∨ t = 1 → ‖u t‖ = 1 := fun t ht => by
    have h := hsqu t
    have := norm_nonneg (u t)
    rcases ht with rfl | rfl <;> nlinarith
  have hu : PlaneCurves.IsSmoothDiscArc u := by
    refine ⟨⟨hus.continuous.continuousOn, fun s _ t _ e => ?_, hu1 0 (.inl rfl), hu1 1 (.inr rfl),
      fun t ht => ?_⟩, ⟨univ, isOpen_univ, subset_univ _, hus.contDiffOn⟩, fun t _ e => ?_,
      fun t ht => ?_⟩
    · have := congrArg Complex.im e
      simp only [u] at this
      nlinarith
    · rw [mem_ball_zero_iff]
      nlinarith [hsqu t, norm_nonneg (u t), mul_pos ht.1 (sub_pos.2 ht.2)]
    · have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t
        (hus.differentiable (by simp) t).hasDerivAt
      rw [e, map_zero] at h
      have := h.unique (hline (√3 / 2) t)
      linarith
    · rw [show (fun x => Complex.normSq (u x)) = fun x => (1 + 3 * (2 * x - 1) ^ 2) / 4 from
        funext fun x => by rw [Complex.normSq_eq_norm_sq, hsqu],
        ((((((hasDerivAt_id' t).const_mul (2 : ℝ)).sub_const 1).fun_pow 2).const_mul
          (3 : ℝ)).const_add 1 |>.div_const 4).deriv]
      rcases ht with rfl | rfl <;> norm_num
  have harg : ∀ t ∈ Icc (0 : ℝ) 1, |discFoot * (2 * t - 1)| ≤ discFoot ∧
      (t ∈ Ioo (0 : ℝ) 1 → |discFoot * (2 * t - 1)| < discFoot) := fun t ht =>
    ⟨abs_le.2 ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩,
      fun ht' => abs_lt.2 ⟨by nlinarith [ht'.1], by nlinarith [ht'.2]⟩⟩
  have hv : PlaneCurves.IsSmoothDiscArc v := by
    refine ⟨⟨hvs.continuous.continuousOn, fun s _ t _ e => ?_, by rw [hend 0 (.inl rfl), hu1 0
      (.inl rfl)], by rw [hend 1 (.inr rfl), hu1 1 (.inr rfl)], fun t ht => ?_⟩,
      ⟨univ, isOpen_univ, subset_univ _, hvs.contDiffOn⟩, fun t _ e => ?_, fun t ht => ?_⟩
    · have := injective_fingerArc hd (smul_right_injective ℂ (by norm_num : (1 / 2 : ℝ) ≠ 0) e)
      nlinarith
    · rw [mem_ball_zero_iff, hvn]
      have hn := norm_nonneg (fingerArc d (discFoot * (2 * t - 1)))
      rcases le_or_gt |discFoot * (2 * t - 1)| (7 / 2) with h | h
      · nlinarith [sq_norm_fingerArc_le hd hd' h]
      · obtain ⟨hle, hlt⟩ := harg t (Ioo_subset_Icc_self ht)
        obtain ⟨-, hre, him⟩ := hlate _ h.le hle
        have hsq := Complex.sq_norm (fingerArc d (discFoot * (2 * t - 1)))
        rw [Complex.normSq_apply, hre] at hsq
        nlinarith [him (hlt ht), sq_abs (fingerArc d (discFoot * (2 * t - 1))).im,
          abs_nonneg (fingerArc d (discFoot * (2 * t - 1))).im]
    · rw [hvd] at e
      simp [deriv_fingerArc_ne_zero hd, (show discFoot ≠ 0 by linarith)] at e
    · have key : (fun x => Complex.normSq (v x)) =ᶠ[𝓝 t]
          fun x => (1 + ((5 + 2 * |discFoot * (2 * x - 1)|) / 9) ^ 2) / 4 := by
        have hc : Continuous fun x : ℝ => |discFoot * (2 * x - 1)| := by fun_prop
        filter_upwards [hc.continuousAt.eventually (lt_mem_nhds
          (show 7 / 2 < |discFoot * (2 * t - 1)| by
            rcases ht with rfl | rfl <;>
              norm_num [abs_of_pos (show (0 : ℝ) < discFoot by linarith)] <;> linarith))] with x hx
        simp only [v, Complex.real_smul, Complex.normSq_mul, Complex.normSq_ofReal,
          fingerArc_of_abs_ge d hx.le, Complex.normSq_mk]
        split_ifs with h
        · rw [abs_of_nonneg h]; ring
        · rw [abs_of_neg (not_le.1 h)]; ring
      obtain ⟨σ, hσ, hsgn⟩ : ∃ σ : ℝ, σ * (2 * t - 1) = 1 ∧
          ∀ᶠ x in 𝓝 t, |discFoot * (2 * x - 1)| = σ * (discFoot * (2 * x - 1)) := by
        rcases ht with rfl | rfl
        · refine ⟨-1, by norm_num, ?_⟩
          filter_upwards [gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)] with x hx
          rw [abs_of_neg (by nlinarith), neg_one_mul]
        · refine ⟨1, by norm_num, ?_⟩
          filter_upwards [lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)] with x hx
          rw [abs_of_pos (by nlinarith), one_mul]
      have key' : (fun x => Complex.normSq (v x)) =ᶠ[𝓝 t]
          fun x => (1 + ((5 + 2 * (σ * (discFoot * (2 * x - 1)))) / 9) ^ 2) / 4 := by
        filter_upwards [key, hsgn] with x hx hx'
        rw [hx, hx']
      rw [key'.deriv_eq, (((((((hline discFoot t).const_mul σ).const_mul
        (2 : ℝ)).const_add 5).div_const 9).fun_pow 2).const_add 1 |>.div_const 4).deriv]
      have hσ0 : σ ≠ 0 := fun h => by simp [h] at hσ
      rw [show σ * (discFoot * (2 * t - 1)) = discFoot by linear_combination discFoot * hσ]
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      refine div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) (div_ne_zero
        (mul_ne_zero two_ne_zero (mul_ne_zero hσ0 ?_)) (by norm_num))) (by norm_num) <;>
        linarith
  have hrange : ∀ Y : ℝ, (⟨-1 / 2, Y⟩ : ℂ) ∉ closedBall 0 (19 / 20) → |Y| ≤ √3 / 2 →
      (⟨-1 / 2, Y⟩ : ℂ) ∈ u '' Icc 0 1 ∧ (⟨-1 / 2, Y⟩ : ℂ) ∈ v '' Icc 0 1 := fun Y hY hY' => by
    obtain ⟨hY₁, hY₂⟩ := abs_le.1 hY'
    have hbig : 4 / 3 < 2 * |Y| := by
      rw [mem_closedBall_zero_iff, not_le] at hY
      have := Complex.sq_norm (⟨-1 / 2, Y⟩ : ℂ)
      rw [Complex.normSq_mk] at this
      nlinarith [sq_abs Y, abs_nonneg Y]
    have hsy : ∀ y, 7 / 2 ≤ |y| → |y| ≤ discFoot → (1 / 2 : ℝ) • fingerArc d y ∈ v '' Icc 0 1 :=
      fun y _ hy => by
        obtain ⟨hy₁, hy₂⟩ := abs_le.1 hy
        refine ⟨(y / discFoot + 1) / 2, ⟨?_, ?_⟩, ?_⟩
        · have : -1 ≤ y / discFoot := by rw [le_div_iff₀ (by linarith)]; linarith
          linarith
        · have : y / discFoot ≤ 1 := by rw [div_le_iff₀ (by linarith)]; linarith
          linarith
        · simp only [v]
          congr 2
          field_simp
          ring
    refine ⟨⟨(Y / (√3 / 2) + 1) / 2, ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · have : -1 ≤ Y / (√3 / 2) := by rw [le_div_iff₀ (by positivity)]; linarith
      linarith
    · have : Y / (√3 / 2) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
      linarith
    · simp only [u]
      congr 1
      field_simp
      ring
    rcases le_or_gt 0 Y with h | h
    · rw [abs_of_nonneg h] at hbig
      have hy : 7 / 2 ≤ (18 * Y - 5) / 2 := by linarith
      have := hsy ((18 * Y - 5) / 2) (le_abs.2 (.inl hy))
        (abs_le.2 ⟨by linarith, by simp only [discFoot]; linarith⟩)
      rwa [fingerArc_of_ge d hy, show (1 / 2 : ℝ) • (⟨-1, (5 + 2 * ((18 * Y - 5) / 2)) / 9⟩ : ℂ) =
        ⟨-1 / 2, Y⟩ by apply Complex.ext <;> simp <;> ring] at this
    · rw [abs_of_neg h] at hbig
      have hy : 7 / 2 ≤ |(18 * Y + 5) / 2| := le_abs.2 (.inr (by linarith))
      have := hsy ((18 * Y + 5) / 2) hy
        (abs_le.2 ⟨by simp only [discFoot]; linarith, by linarith⟩)
      rwa [fingerArc_of_abs_ge d hy, if_neg (by linarith), show (1 / 2 : ℝ) •
        (⟨-1, -(5 - 2 * ((18 * Y + 5) / 2)) / 9⟩ : ℂ) = ⟨-1 / 2, Y⟩ by
          apply Complex.ext <;> simp <;> ring] at this
  have hout : u '' Icc 0 1 \ closedBall 0 (19 / 20) = v '' Icc 0 1 \ closedBall 0 (19 / 20) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨t, ht, rfl⟩, hn⟩
      refine ⟨(hrange _ hn (abs_le.2 ⟨?_, ?_⟩)).2, hn⟩ <;> nlinarith [ht.1, ht.2]
    · rintro _ ⟨⟨t, ht, rfl⟩, hn⟩
      refine ⟨?_, hn⟩
      set y := discFoot * (2 * t - 1)
      have hy : 7 / 2 < |y| := by
        by_contra h
        refine hn (mem_closedBall_zero_iff.2 ?_)
        rw [hvn]
        nlinarith [sq_norm_fingerArc_le hd hd' (not_lt.1 h), norm_nonneg (fingerArc d y)]
      obtain ⟨⟨-, him⟩, hre, -⟩ := hlate y hy.le (harg t ht).1
      have e : v t = ⟨-1 / 2, (fingerArc d y).im / 2⟩ := by
        apply Complex.ext <;> simp [v, ← show y = discFoot * (2 * t - 1) from rfl, hre] <;> ring
      rw [e] at hn ⊢
      exact (hrange _ hn (by rw [abs_div, abs_two]; linarith)).1
  obtain ⟨T₀, K₀, hK₀, hK₀b, hT₀, hT₀i⟩ := PlaneCurves.exists_motion_discArcs (n := 1)
    (u := fun _ => u) (v := fun _ => v) (fun _ => hu) (fun _ => hv)
    (fun a b h => absurd (Subsingleton.elim a b) h) (fun a b h => absurd (Subsingleton.elim a b) h)
    (fun _ => hend 0 (.inl rfl)) (fun _ => hend 1 (.inr rfl))
    (show (19 / 20 : ℝ) < 1 by norm_num) (by simpa [iUnion_const] using hout)
  obtain ⟨T, hT, hTc⟩ := PlaneCurves.exists_motion_conj isOpen_univ isOpen_univ
    (e := fun z : ℂ => (2 : ℝ) • z) (e' := fun z : ℂ => (1 / 2 : ℝ) • z)
    (contDiff_id.const_smul _).contDiffOn (contDiff_id.const_smul _).contDiffOn (mapsTo_univ _ _)
    (mapsTo_univ _ _) (fun x _ => by rw [smul_smul]; norm_num)
    (fun y _ => by rw [smul_smul]; norm_num) T₀ hK₀ (subset_univ _) hT₀
  refine ⟨T, _, hK₀.image (continuous_const_smul _), ?_, hT, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_two]
    linarith [mem_ball_zero_iff.1 (hK₀b hz)]
  have hfar : ∀ z : ℂ, 2 ≤ ‖z‖ → T.toFun 1 z = z := fun z hz => hT 1 z <| by
    rintro ⟨x, hx, rfl⟩
    rw [norm_smul, Real.norm_eq_abs, abs_two] at hz
    linarith [mem_ball_zero_iff.1 (hK₀b hx)]
  set S : Set ℂ := (fun Y : ℝ => (⟨-1, Y⟩ : ℂ)) '' {Y | √3 ≤ |Y| ∧ |Y| ≤ 2}
  have hS : T.toFun 1 '' S = S := by
    refine (image_congr fun z hz => ?_).trans (image_id' S)
    obtain ⟨Y, hY, rfl⟩ := hz
    refine hfar _ ?_
    have := Complex.sq_norm (⟨-1, Y⟩ : ℂ)
    rw [Complex.normSq_mk] at this
    nlinarith [sq_abs Y, hY.1, norm_nonneg (⟨-1, Y⟩ : ℂ), abs_nonneg Y]
  have hl : bandLeftSide = (fun z : ℂ => (2 : ℝ) • z) '' (u '' Icc 0 1) ∪ S := by
    ext z
    constructor
    · rintro ⟨Y, hY, rfl⟩
      rcases le_or_gt √3 |Y| with h | h
      · exact Or.inr ⟨Y, ⟨h, abs_le.2 hY⟩, rfl⟩
      · obtain ⟨h₁, h₂⟩ := abs_lt.1 h
        refine Or.inl ⟨_, ⟨(Y / √3 + 1) / 2, ⟨?_, ?_⟩, rfl⟩, ?_⟩
        · have : -1 ≤ Y / √3 := by rw [le_div_iff₀ h30]; linarith
          linarith
        · have : Y / √3 ≤ 1 := by rw [div_le_iff₀ h30]; linarith
          linarith
        · apply Complex.ext <;> simp [u]
          field_simp
          ring_nf
          field_simp
    · rintro (⟨_, ⟨t, ht, rfl⟩, rfl⟩ | ⟨Y, hY, rfl⟩)
      · exact ⟨√3 * (2 * t - 1), ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩, by
          apply Complex.ext <;> simp [u] <;> ring⟩
      · exact ⟨Y, abs_le.1 hY.2, rfl⟩
  have hr : fingerArc d '' Icc (-(13 / 2)) (13 / 2) =
      (fun z : ℂ => (2 : ℝ) • z) '' (v '' Icc 0 1) ∪ S := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      rcases le_or_gt |y| discFoot with h | h
      · obtain ⟨h₁, h₂⟩ := abs_le.1 h
        refine Or.inl ⟨_, ⟨(y / discFoot + 1) / 2, ⟨?_, ?_⟩, rfl⟩, ?_⟩
        · have : -1 ≤ y / discFoot := by rw [le_div_iff₀ (by linarith)]; linarith
          linarith
        · have : y / discFoot ≤ 1 := by rw [div_le_iff₀ (by linarith)]; linarith
          linarith
        · simp only [v, smul_smul]
          norm_num
          field_simp
          ring_nf
      · refine Or.inr ⟨_, ?_, (fingerArc_of_abs_ge d (by linarith)).symm⟩
        have := abs_le.2 hy
        simp only [discFoot] at h
        split_ifs with hs
        · rw [abs_of_nonneg hs] at h this
          exact ⟨le_abs.2 (.inl (by linarith)), abs_le.2 ⟨by linarith, by linarith⟩⟩
        · rw [abs_of_neg (not_le.1 hs)] at h this
          exact ⟨le_abs.2 (.inr (by linarith)), abs_le.2 ⟨by linarith, by linarith⟩⟩
    · rintro (⟨_, ⟨t, ht, rfl⟩, rfl⟩ | ⟨Y, hY, rfl⟩)
      · refine ⟨discFoot * (2 * t - 1), abs_le.1 ((harg t ht).1.trans (by linarith)), ?_⟩
        simp [v]
      · rcases le_or_gt 0 Y with h | h
        · simp only [mem_ofPred_eq, abs_of_nonneg h] at hY
          exact ⟨(9 * Y - 5) / 2, ⟨by nlinarith [hY.1], by linarith [hY.2]⟩, by
            rw [fingerArc_of_ge d (by nlinarith [hY.1])]; congr 1; ring⟩
        · simp only [mem_ofPred_eq, abs_of_neg h] at hY
          refine ⟨(9 * Y + 5) / 2, ⟨by linarith [hY.2], by nlinarith [hY.1]⟩, ?_⟩
          rw [fingerArc_of_abs_ge d (le_abs.2 (.inr (by nlinarith [hY.1]))),
            if_neg (by nlinarith [hY.1])]
          congr 1; ring
  rw [hl, hr, image_union, hS, ← hT₀i 0, image_image (T.toFun 1), image_image _ (T₀.toFun 1)]
  congr 1
  exact image_congr fun t _ => hTc 1 _ (mem_univ _)

end Canon
