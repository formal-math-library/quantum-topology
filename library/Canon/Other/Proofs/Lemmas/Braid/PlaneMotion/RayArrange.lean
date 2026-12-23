import Canon.Other.Proofs.Lemmas.Analysis.SmallDisplacement
import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Twist
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.Basic

/-!
# Points near centres moved onto rays

Finitely many points in small discs about finitely many centres, other than the centres, are
moved onto the rays to the right of their centres by a motion that moves nothing outside the discs
and fixes the centres.

## Main results

* `Canon.PlaneMotion.exists_motion_onto_rays`
-/

noncomputable section

open Set Metric Filter
open scoped ContDiff NNReal Topology
open Real (smoothTransition)

namespace Canon.PlaneMotion

variable {κ : Type*}

/-- The turn of the band, run with the time. -/
private def partTurn (c : ℂ) (a b b' d θ : ℝ) : PlaneMotion where
  toFun z := turn c a b b' d (θ * smoothTransition z)
  invFun z := turn c a b b' d (-(θ * smoothTransition z))
  contDiff_toFun := (contDiff_turn c a b b' d).comp (f := fun p : ℝ × ℂ =>
    (θ * smoothTransition p.1, p.2))
    ((contDiff_const.mul (smoothTransition.contDiff.comp contDiff_fst)).prodMk contDiff_snd)
  contDiff_invFun := (contDiff_turn c a b b' d).comp (f := fun p : ℝ × ℂ =>
    (-(θ * smoothTransition p.1), p.2))
    (((contDiff_const.mul (smoothTransition.contDiff.comp contDiff_fst)).neg).prodMk contDiff_snd)
  left_inv z v := by rw [turn_turn, neg_add_cancel, turn_zero]
  right_inv z v := by rw [turn_turn, add_neg_cancel, turn_zero]
  before z hz v := by rw [smoothTransition.zero_of_nonpos hz, mul_zero, turn_zero]
  after z hz v := by rw [smoothTransition.one_of_one_le hz, smoothTransition.one]

/-- A point of a disc turned onto the ray, the points of other radii fixed. -/
private theorem exists_motion_point {c w : ℂ} {r : ℝ} (hr : 0 < r) (hw : w ≠ c)
    (hwr : ‖w - c‖ < r)
    (R : Finset ℝ) :
    ∃ G : PlaneMotion, G.SupportedIn (ball c r) ∧ (∀ z, G.toFun z c = c) ∧
      G.toFun 1 w = c + (‖w - c‖ : ℝ) ∧
      (∀ z v, ‖v - c‖ ∈ R → ‖v - c‖ ≠ ‖w - c‖ → G.toFun z v = v) := by
  set x := ‖w - c‖ ^ 2 with hx
  have hx0 : 0 < x := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hw)) 2
  have hxr : x < r ^ 2 := pow_lt_pow_left₀ hwr (norm_nonneg _) two_ne_zero
  obtain ⟨ε, hε, hεx, hεr, hεR⟩ : ∃ ε > (0 : ℝ), ε < x ∧ x + ε < r ^ 2 ∧
      ∀ s ∈ R, s ^ 2 ≠ x → ε ≤ |s ^ 2 - x| := by
    classical
    let T : Finset ℝ := insert x (insert (r ^ 2 - x) (R.image fun s => if s ^ 2 = x then x
      else |s ^ 2 - x|))
    have hT : T.Nonempty := ⟨x, by simp [T]⟩
    have hpos : ∀ y ∈ T, 0 < y := by
      intro y hy
      simp only [T, Finset.mem_insert, Finset.mem_image] at hy
      rcases hy with rfl | rfl | ⟨s, -, rfl⟩
      · exact hx0
      · linarith
      · split_ifs with h
        · exact hx0
        · exact abs_pos.2 (sub_ne_zero.2 h)
    have hm := hpos _ (T.min'_mem hT)
    refine ⟨T.min' hT / 2, by linarith, ?_, ?_, fun s hs hne => ?_⟩
    · linarith [T.min'_le x (by simp [T])]
    · linarith [T.min'_le (r ^ 2 - x) (by simp [T])]
    · have := T.min'_le |s ^ 2 - x| (by
        simp only [T, Finset.mem_insert, Finset.mem_image]
        exact Or.inr (Or.inr ⟨s, hs, by rw [if_neg hne]⟩))
      linarith
  set θ : ℝ := -Complex.arg (w - c) / (2 * Real.pi) with hθ
  refine ⟨partTurn c (x - ε) x x (x + ε) θ, fun z v hv => ?_, fun z => ?_, ?_,
    fun z v hv hne => ?_⟩
  · refine turn_of_profile_eq_zero (smoothCutOff_eq_zero_of_ge (by linarith) ?_) _
    rw [mem_ball, dist_eq_norm, not_lt] at hv
    linarith [pow_le_pow_left₀ hr.le hv 2]
  · exact turn_of_profile_eq_zero (smoothCutOff_eq_zero_of_le (by linarith) (by simp; linarith)) _
  · show turn c _ _ _ _ (θ * smoothTransition 1) w = _
    rw [smoothTransition.one, mul_one, turn,
      smoothCutOff_eq_one (by linarith) (by linarith) ⟨le_rfl, le_rfl⟩, mul_one,
      show 2 * Real.pi * θ = -Complex.arg (w - c) by rw [hθ]; field_simp]
    congr 1
    conv_lhs => arg 2; rw [← Complex.norm_mul_exp_arg_mul_I (w - c)]
    rw [mul_left_comm, ← Complex.exp_add]
    simp
  · refine turn_of_profile_eq_zero ?_ _
    have := hεR _ hv fun h => hne ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h)
    rcases le_total (‖v - c‖ ^ 2) x with h | h
    · rw [abs_of_nonpos (by linarith)] at this
      exact smoothCutOff_eq_zero_of_le (by linarith) (by linarith)
    · rw [abs_of_nonneg (by linarith)] at this
      exact smoothCutOff_eq_zero_of_ge (by linarith) (by linarith)

/-- Points of different radii about their centres are turned onto the rays. -/
private theorem exists_motion_turns {c : κ → ℂ} {r : ℝ} (hr : 0 < r)
    (hsep : ∀ i j, i ≠ j → 2 * r ≤ ‖c i - c j‖) (ι : ℂ → κ) (W : Finset ℂ)
    (hW : ∀ w ∈ W, w ≠ c (ι w) ∧ ‖w - c (ι w)‖ < r)
    (hdist : ∀ w ∈ W, ∀ w' ∈ W, ι w = ι w' → ‖w - c (ι w)‖ = ‖w' - c (ι w)‖ → w = w') :
    ∀ W₀ ⊆ W, ∃ F : PlaneMotion, F.SupportedIn (⋃ i, ball (c i) r) ∧
      (∀ z i, F.toFun z (c i) = c i) ∧ (∀ w ∈ W₀, F.toFun 1 w = c (ι w) + (‖w - c (ι w)‖ : ℝ)) ∧
      ∀ w ∈ W, w ∉ W₀ → F.toFun 1 w = w := by
  classical
  intro W₀
  induction W₀ using Finset.induction with
  | empty => exact fun _ => ⟨.refl, fun _ _ _ => rfl, fun _ _ => rfl, by simp, fun _ _ _ => rfl⟩
  | insert w₀ W₀ hw₀ ih =>
    intro hsub
    obtain ⟨F, hF, hFc, hF₀, hF₁⟩ := ih ((Finset.subset_insert _ _).trans hsub)
    have hm := hsub (Finset.mem_insert_self _ _)
    obtain ⟨G, hG, hGc, hGw, hGo⟩ := exists_motion_point hr (hW _ hm).1 (hW _ hm).2
      (W.image fun w => ‖w - c (ι w₀)‖)
    have hball : ball (c (ι w₀)) r ⊆ ⋃ i, ball (c i) r := subset_iUnion (fun i => ball (c i) r) _
    -- a point in another disc stays
    have hout : ∀ z j v, j ≠ ι w₀ → ‖v - c j‖ < r → G.toFun z v = v := fun z j v hj hv =>
      hG z v fun h => by
        rw [mem_ball, dist_eq_norm] at h
        have := hsep j (ι w₀) hj
        have := norm_sub_le (v - c (ι w₀)) (v - c j)
        rw [show (v - c (ι w₀)) - (v - c j) = c j - c (ι w₀) by ring] at this
        linarith
    refine ⟨F.trans G, hF.trans (hG.mono hball), fun z i => ?_, fun w hw => ?_,
      fun w hw hw' => ?_⟩
    · rw [trans_toFun, hFc]
      by_cases hi : i = ι w₀
      · rw [hi, hGc]
      · exact hout _ i _ hi (by simpa using hr)
    · rw [trans_toFun_one]
      rcases Finset.mem_insert.1 hw with rfl | hw'
      · rw [hF₁ _ hm hw₀, hGw]
      · have hwW := hsub (Finset.mem_insert_of_mem hw')
        rw [hF₀ w hw']
        by_cases hi : ι w = ι w₀
        · refine hGo _ _ ?_ ?_
          · rw [Finset.mem_image]
            exact ⟨w, hwW, by rw [hi, add_sub_cancel_left, Complex.norm_real, norm_norm]⟩
          · rw [hi, add_sub_cancel_left, Complex.norm_real, norm_norm]
            exact fun e => (ne_of_mem_of_not_mem hw' hw₀)
              (hdist w hwW w₀ hm hi (by rw [hi]; exact e))
        · exact hout _ _ _ hi (by simpa using (hW w hwW).2)
    · rw [trans_toFun_one, hF₁ w hw fun h => hw' (Finset.mem_insert_of_mem h)]
      by_cases hi : ι w = ι w₀
      · refine hGo _ _ (Finset.mem_image.2 ⟨w, hw, rfl⟩) fun e => hw' ?_
        rw [hdist w hw w₀ hm hi (by rw [hi]; exact e)]
        exact Finset.mem_insert_self _ _
      · exact hout _ _ _ hi (hW w hw).2

/-- Avoiding the perpendiculars of finitely many vectors. -/
private theorem exists_direction (D : Finset ℂ) :
    ∃ b : ℂ, ∀ u ∈ D, u ≠ 0 → u.re * b.re + u.im * b.im ≠ 0 := by
  obtain ⟨t, ht⟩ := (D.image fun u => -u.re / u.im).exists_notMem
  refine ⟨⟨1, t⟩, fun u hu hu0 e => ?_⟩
  simp only [mul_one] at e
  by_cases him : u.im = 0
  · exact hu0 (Complex.ext (by simpa [him] using e) him)
  · exact ht (Finset.mem_image.2 ⟨u, hu, by field_simp; linarith⟩)

/-- Finitely many points in discs about centres, other than the centres, are moved onto the rays
to the right of the centres by a motion supported in the discs that fixes the centres. -/
theorem exists_motion_onto_rays [Finite κ] {c : κ → ℂ} {r : ℝ} (hr : 0 < r)
    (hsep : ∀ i j, i ≠ j → 2 * r ≤ ‖c i - c j‖) (W : Finset ℂ)
    (hW : ∀ w ∈ W, ∃ i, w ≠ c i ∧ ‖w - c i‖ < r) :
    ∃ F : PlaneMotion, F.SupportedIn (⋃ i, ball (c i) r) ∧ (∀ z i, F.toFun z (c i) = c i) ∧
      ∀ w ∈ W, ∃ i, ∃ ρ ∈ Ioo 0 r, F.toFun 1 w = c i + (ρ : ℝ) := by
  classical
  rcases W.eq_empty_or_nonempty with rfl | ⟨w₁, hw₁⟩
  · exact ⟨.refl, fun _ _ _ => rfl, fun _ _ => rfl, by simp⟩
  have : Nonempty κ := ⟨(hW w₁ hw₁).choose⟩
  have : Fintype κ := .ofFinite κ
  let ι : ℂ → κ := fun w => if h : ∃ i, w ≠ c i ∧ ‖w - c i‖ < r then h.choose
    else Classical.arbitrary κ
  have hι : ∀ w ∈ W, w ≠ c (ι w) ∧ ‖w - c (ι w)‖ < r := fun w hw => by
    simp only [ι, dif_pos (hW w hw)]
    exact (hW w hw).choose_spec
  have hι' : ∀ i v, ‖v - c i‖ < r → ∀ j, ‖v - c j‖ < r → i = j := fun i v hi j hj => by
    by_contra hne
    have := hsep i j hne
    have := norm_sub_le (v - c j) (v - c i)
    rw [show (v - c j) - (v - c i) = c i - c j by ring] at this
    linarith
  -- the band round the centres that holds all the points
  obtain ⟨a, b, b', d, hab, hbb, hbd, ha, hd, hband⟩ : ∃ a b b' d : ℝ, a < b ∧ b ≤ b' ∧ b' < d ∧
      0 < a ∧ d < r ^ 2 ∧ ∀ w ∈ W, ‖w - c (ι w)‖ ^ 2 ∈ Icc b b' := by
    have hne : (W.image fun w => ‖w - c (ι w)‖ ^ 2).Nonempty := ⟨_, Finset.mem_image_of_mem _ hw₁⟩
    obtain ⟨w, hw, he⟩ := Finset.mem_image.1 ((W.image _).min'_mem hne)
    obtain ⟨w', hw', he'⟩ := Finset.mem_image.1 ((W.image _).max'_mem hne)
    have h0 : 0 < ‖w - c (ι w)‖ ^ 2 := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 (hι w hw).1)) 2
    have h1 : ‖w' - c (ι w')‖ ^ 2 < r ^ 2 :=
      pow_lt_pow_left₀ (hι w' hw').2 (norm_nonneg _) two_ne_zero
    refine ⟨‖w - c (ι w)‖ ^ 2 / 2, _, _, (‖w' - c (ι w')‖ ^ 2 + r ^ 2) / 2, by linarith, ?_,
      by linarith, by linarith, by linarith, fun v hv =>
        ⟨he ▸ Finset.min'_le _ _ (Finset.mem_image_of_mem _ hv),
          he' ▸ Finset.le_max' _ _ (Finset.mem_image_of_mem _ hv)⟩⟩
    rw [he, he']
    exact (W.image _).min'_le _ ((W.image _).max'_mem hne)
  set χ : ℂ → ℝ := fun v => ∑ i, smoothCutOff a b b' d (‖v - c i‖ ^ 2) with hχ
  have hχs : ContDiff ℝ ∞ χ := ContDiff.sum fun i _ =>
    (smoothTransition.contDiff.comp ((((contDiff_norm_sq ℝ).comp
      (contDiff_id.sub contDiff_const)).sub contDiff_const).div_const _)).mul
    (smoothTransition.contDiff.comp ((contDiff_const.sub ((contDiff_norm_sq ℝ).comp
      (contDiff_id.sub contDiff_const))).div_const _))
  have hχout : ∀ v ∉ ⋃ i, ball (c i) r, χ v = 0 := fun v hv =>
    Finset.sum_eq_zero fun i _ => smoothCutOff_eq_zero_of_ge hbd (by
      simp only [mem_iUnion, mem_ball, dist_eq_norm, not_exists, not_lt] at hv
      linarith [pow_le_pow_left₀ hr.le (hv i) 2])
  have hχc : ∀ i, χ (c i) = 0 := fun i => Finset.sum_eq_zero fun j _ => by
    rcases eq_or_ne i j with rfl | hne
    · exact smoothCutOff_eq_zero_of_le hab (by simp; linarith)
    · exact smoothCutOff_eq_zero_of_ge hbd (by
        linarith [pow_le_pow_left₀ hr.le (le_trans (by linarith) (hsep i j hne)) 2])
  have hχ1 : ∀ w ∈ W, χ w = 1 := fun w hw => by
    simp only [χ]
    rw [Finset.sum_eq_single (ι w)]
    · exact smoothCutOff_eq_one hab hbd (hband w hw)
    · intro j _ hj
      refine smoothCutOff_eq_zero_of_ge hbd (le_of_lt (hd.trans_le (pow_le_pow_left₀ hr.le ?_ 2)))
      by_contra hlt
      exact hj (hι' j w (not_le.1 hlt) (ι w) (hι w hw).2)
    · simp
  obtain ⟨u, hu⟩ := exists_direction ((W ×ˢ W).image fun p => p.1 - p.2)
  have hcs : HasCompactSupport χ := HasCompactSupport.intro (K := ⋃ i, closedBall (c i) r)
    (isCompact_iUnion fun i => isCompact_closedBall _ _) fun v hv =>
      hχout v fun h => hv (iUnion_mono (fun i => ball_subset_closedBall) h)
  obtain ⟨L, hL⟩ := (hcs.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hχs.continuous_fderiv (by simp))
  -- a short push along `u` separates the radii
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), |s| * (L * ‖u‖) ≤ 1 / 2 ∧
      (∀ w ∈ W, w + s • u ≠ c (ι w) ∧ ‖w + s • u - c (ι w)‖ < r) ∧
      ∀ p ∈ W ×ˢ W, ι p.1 = ι p.2 → p.1 ≠ p.2 →
        ‖p.1 + s • u - c (ι p.1)‖ ≠ ‖p.2 + s • u - c (ι p.1)‖ := by
    have hc : ∀ w : ℂ, Continuous fun s : ℝ => ‖w + s • u - c (ι w)‖ := fun w => by fun_prop
    refine Filter.Eventually.and (Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_)
      (Filter.Eventually.and (Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_) ?_)
    · exact (((continuous_abs.mul continuous_const).tendsto' 0 0 (by simp)).eventually
        (eventually_le_nhds (by norm_num)))
    · refine (Finset.eventually_all W).2 fun w hw => ?_
      obtain ⟨h1, h2⟩ := hι w hw
      filter_upwards [((hc w).tendsto 0).eventually_const_lt (u := 0)
        (by simpa using sub_ne_zero.2 h1), ((hc w).tendsto 0).eventually_lt_const (u := r)
        (by simpa using h2)] with s h3 h4
      exact ⟨sub_ne_zero.1 (norm_pos_iff.1 h3), h4⟩
    · refine (Finset.eventually_all _).2 fun p hp => ?_
      by_cases hk : ι p.1 = ι p.2 ∧ p.1 ≠ p.2
      · set k := c (ι p.1)
        set α : ℝ := 2 * ((p.1 - p.2).re * u.re + (p.1 - p.2).im * u.im)
        have hα : α ≠ 0 := mul_ne_zero two_ne_zero
          (hu _ (Finset.mem_image.2 ⟨p, hp, rfl⟩) (sub_ne_zero.2 hk.2))
        have hne : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ≠ (‖p.2 - k‖ ^ 2 - ‖p.1 - k‖ ^ 2) / α := by
          rcases eq_or_ne (0 : ℝ) ((‖p.2 - k‖ ^ 2 - ‖p.1 - k‖ ^ 2) / α) with h0 | h0
          · rw [← h0]
            exact eventually_nhdsWithin_of_forall fun s hs => hs.out.ne'
          · exact (eventually_ne_nhds h0).filter_mono nhdsWithin_le_nhds
        filter_upwards [hne] with s hs _ _ e
        refine hs ?_
        have e2 := congrArg (· ^ 2) e
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
          Complex.sub_im, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
          smul_eq_mul] at e2 ⊢
        rw [eq_div_iff hα]
        simp only [α, Complex.sub_re, Complex.sub_im]
        linarith
      · exact Eventually.of_forall fun s h1 h2 => absurd ⟨h1, h2⟩ hk
  obtain ⟨s, hs, hsW, hsd⟩ := hev.exists
  have hX : ContDiff ℝ ∞ fun v => χ v • (s • u) := hχs.smul contDiff_const
  obtain ⟨T, U, hT, hU, hUT, hTU, hTX⟩ := exists_displacement_family hX fun v => by
    rw [((hχs.differentiable (by simp) v).hasFDerivAt.smul_const (s • u)).fderiv,
      ← NNReal.coe_le_coe, coe_nnnorm, ContinuousLinearMap.norm_smulRight_apply, norm_smul,
      Real.norm_eq_abs]
    calc ‖fderiv ℝ χ v‖ * (|s| * ‖u‖) ≤ L * (|s| * ‖u‖) :=
          mul_le_mul_of_nonneg_right (hL v) (by positivity)
      _ = |s| * (L * ‖u‖) := by ring
      _ ≤ _ := by push_cast; linarith
  let P : PlaneMotion :=
    { toFun := T
      invFun := U
      contDiff_toFun := hT
      contDiff_invFun := hU
      left_inv := hUT
      right_inv := hTU
      before := fun z hz v => by rw [hTX, smoothTransition.zero_of_nonpos hz, zero_smul, add_zero]
      after := fun z hz v => by
        rw [hTX, hTX, smoothTransition.one_of_one_le hz, smoothTransition.one] }
  have hP : P.SupportedIn (⋃ i, ball (c i) r) := fun z v hv => by
    show T z v = v
    rw [hTX, hχout v hv]
    simp
  have hP1 : ∀ w ∈ W, P.toFun 1 w = w + s • u := fun w hw => by
    show T 1 w = _
    rw [hTX, hχ1 w hw, smoothTransition.one, one_smul, one_smul]
  have hW' : ∀ v ∈ W.image (P.toFun 1), ∃ w ∈ W, v = w + s • u := fun v hv => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
    exact ⟨w, hw, hP1 w hw⟩
  obtain ⟨G, hG, hGc, hGw, -⟩ := exists_motion_turns hr hsep (fun v => ι (v - s • u))
    (W.image (P.toFun 1))
    (fun v hv => by
      obtain ⟨w, hw, rfl⟩ := hW' v hv
      simpa using hsW w hw)
    (fun v hv v' hv' hi e => by
      obtain ⟨w, hw, rfl⟩ := hW' v hv
      obtain ⟨w', hw', rfl⟩ := hW' v' hv'
      simp only [add_sub_cancel_right] at hi e
      by_contra hne
      exact hsd (w, w') (Finset.mem_product.2 ⟨hw, hw'⟩) hi
          (fun h => hne (by rw [show w = w' from h])) e)
    _ subset_rfl
  refine ⟨P.trans G, hP.trans hG, fun z i => ?_, fun w hw => ?_⟩
  · show G.toFun _ (T _ (c i)) = c i
    rw [hTX, hχc, zero_smul, smul_zero, add_zero, hGc]
  · have h1 := hGw _ (Finset.mem_image_of_mem _ hw)
    rw [hP1 w hw, add_sub_cancel_right] at h1
    exact ⟨ι w, ‖w + s • u - c (ι w)‖, ⟨norm_pos_iff.2 (sub_ne_zero.2 (hsW w hw).1),
      (hsW w hw).2⟩, by rw [trans_toFun_one, hP1 w hw, h1]⟩

end Canon.PlaneMotion
