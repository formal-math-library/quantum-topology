import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Convergence.CurveBounds
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Deformation.ConstantFamily
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Positions on the arcs near a fixed level

Along a family with constant critical parameters and values the position on an arc at a level
tends, together with its derivative in the member, to the one at a given level as the square root
of the distance of the levels, also when that level is an end of the arc.

## Main results

* `Canon.Kontsevich.IsConstantFamily.exists_arcPosition_estimate`: the estimate.
-/

noncomputable section

open Set Function Filter Topology
open scoped ContDiff

namespace Canon.Kontsevich

variable {n : ℕ}

/-- A function whose slope is at least a multiple of the distance to `q` moves away from its value
there at least as half that multiple of the squared distance. -/
lemma mul_sq_le_abs_sub {f : ℝ → ℝ} (hf : Differentiable ℝ f) {c q s : ℝ}
    (hc : ∀ x ∈ uIcc q s, c * |x - q| ≤ |deriv f x|) : c / 2 * (s - q) ^ 2 ≤ |f s - f q| := by
  rcases eq_or_ne s q with rfl | hsq
  · simp
  obtain ⟨ξ, hξ, he⟩ : ∃ ξ ∈ uIoo q s, (f s - f q) * (2 * (ξ - q)) = (s - q) ^ 2 * deriv f ξ := by
    have hg : ∀ x, HasDerivAt (fun x => (x - q) ^ 2) (2 * (x - q)) x := fun x => by
      simpa using ((hasDerivAt_id' x).sub_const q).fun_pow 2
    rcases hsq.lt_or_gt with hlt | hgt
    · obtain ⟨ξ, hξ, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f (deriv f) hlt
        hf.continuous.continuousOn (fun x _ => (hf x).hasDerivAt) (fun x => (x - q) ^ 2)
        (fun x => 2 * (x - q)) (by fun_prop) fun x _ => hg x
      refine ⟨ξ, by rwa [uIoo_of_gt hlt], ?_⟩
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub] at he
      linarith
    · obtain ⟨ξ, hξ, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f (deriv f) hgt
        hf.continuous.continuousOn (fun x _ => (hf x).hasDerivAt) (fun x => (x - q) ^ 2)
        (fun x => 2 * (x - q)) (by fun_prop) fun x _ => hg x
      refine ⟨ξ, by rwa [uIoo_of_lt hgt], ?_⟩
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at he
      linarith
  have hne : 0 < |ξ - q| := abs_pos.2 (sub_ne_zero.2 fun e => by
    subst e
    rcases hsq.lt_or_gt with hlt | hgt
    · rw [uIoo_of_gt hlt] at hξ; exact lt_irrefl _ hξ.2
    · rw [uIoo_of_lt hgt] at hξ; exact lt_irrefl _ hξ.1)
  refine le_of_mul_le_mul_right ?_ (mul_pos two_pos hne)
  have habs := congrArg abs he
  rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg (sq_nonneg (s - q))] at habs
  rw [habs]
  calc c / 2 * (s - q) ^ 2 * (2 * |ξ - q|) = (s - q) ^ 2 * (c * |ξ - q|) := by ring
    _ ≤ (s - q) ^ 2 * |deriv f ξ| :=
        mul_le_mul_of_nonneg_left (hc ξ (uIoo_subset_uIcc_self hξ)) (sq_nonneg _)

/-- A function of two variables with a derivative in the second bounded on a segment changes there
by at most that bound times the length. -/
lemma norm_sub_le_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ × ℝ → E}
    {B u p q : ℝ} (hF : ∀ s ∈ uIcc p q, DifferentiableAt ℝ F (u, s))
    (hB : ∀ s ∈ uIcc p q, ‖fderiv ℝ F (u, s) (0, 1)‖ ≤ B) :
    ‖F (u, q) - F (u, p)‖ ≤ B * |q - p| := by
  refine (convex_uIcc p q).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => F (u, s)) (f' := fun s => fderiv ℝ F (u, s) (0, 1)) (fun s hs => ?_) hB
    left_mem_uIcc right_mem_uIcc
  exact ((hF s hs).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_const s u).prodMk (hasDerivAt_id s))).hasDerivWithinAt

namespace IsConstantFamily

variable {M : Mesh n} {G : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsConstantFamily M G)

include h

/-- The family is continuous with its velocities and second derivatives of heights. -/
lemma isC2Family : IsC2Family G where
  smooth u i := (h.smooth i).comp (contDiff_const.prodMk contDiff_id)
  periodic u i := (h.mesh u).periodic i
  cont i := (h.smooth i).continuous
  cont_deriv i := by
    have e : (fun p : ℝ × ℝ => deriv (G p.1 i) p.2) =
        fun p => fderiv ℝ (fun x : ℝ × ℝ => G x.1 i x.2) p (0, 1) := funext fun p => by
      have hd := (((h.smooth i).differentiable (by simp)) p).hasFDerivAt.comp_hasDerivAt p.2
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
      exact hd.deriv
    rw [e]
    exact ((h.smooth i).continuous_fderiv (by simp)).clm_apply continuous_const
  cont_deriv2 i := by
    have hD : ContDiff ℝ ∞ fun x : ℝ × ℝ =>
        fderiv ℝ (fun x : ℝ × ℝ => height (G x.1 i x.2)) x (0, 1) :=
      ((h.contDiff_height i).fderiv_right (le_refl _)).clm_apply contDiff_const
    have e : (fun p : ℝ × ℝ => deriv (deriv (height ∘ G p.1 i)) p.2) = fun p => fderiv ℝ
        (fun x : ℝ × ℝ => fderiv ℝ (fun x : ℝ × ℝ => height (G x.1 i x.2)) x (0, 1)) p (0, 1) := by
      funext p
      refine HasDerivAt.deriv ?_
      refine (((hD.differentiable (by simp)) p).hasFDerivAt.comp_hasDerivAt p.2
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).congr_of_eventuallyEq ?_
      exact Eventually.of_forall fun s => (h.fderiv_height_snd i (p.1, s)).symm
    rw [e]
    exact (hD.continuous_fderiv (by simp)).clm_apply continuous_const

/-- The estimate at a level strictly inside the heights of an arc. -/
lemma exists_estimate_of_mem_Ioo (b : M.Arc) {v : ℝ}
    (hv : v ∈ Ioo (M.bottom (G 0) b) (M.top (G 0) b)) :
    ∃ C, ∀ᶠ t in 𝓝 v, ∀ u ∈ Icc (0 : ℝ) 1,
      ‖M.arcPosition G b (u, t) - M.arcPosition G b (u, v)‖ ≤ C * √|t - v| ∧
        ‖fderiv ℝ (M.arcPosition G b) (u, t) (1, 0) -
          deriv (fun u => M.arcPosition G b (u, v)) u‖ ≤ C * √|t - v| := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (isOpen_Ioo.mem_nhds hv)
  set K := Icc (0 : ℝ) 1 ×ˢ Metric.closedBall v δ
  set D : ℝ × ℝ → ℂ := fun x => fderiv ℝ (M.arcPosition G b) x (1, 0)
  have hat : ∀ x ∈ K, ContDiffAt ℝ ∞ (M.arcPosition G b) x := fun x hx =>
    h.contDiffAt_arcPosition (hsub hx.2)
  have hatD : ∀ x ∈ K, ContDiffAt ℝ ∞ D x := fun x hx =>
    ((hat x hx).fderiv_right (le_refl _)).clm_apply contDiffAt_const
  have hcont : ∀ {F : ℝ × ℝ → ℂ}, (∀ x ∈ K, ContDiffAt ℝ ∞ F x) →
      ContinuousOn (fun x => fderiv ℝ F x (0, 1)) K := fun hF x hx =>
    (((hF x hx).fderiv_right (m := ∞) (le_refl _)).continuousAt.clm_apply
      continuousAt_const).continuousWithinAt
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall v δ)
  obtain ⟨B₁, hB₁⟩ := hK.exists_bound_of_continuousOn (hcont hat)
  obtain ⟨B₂, hB₂⟩ := hK.exists_bound_of_continuousOn (hcont hatD)
  refine ⟨max 0 (max B₁ B₂), ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds v hδ, Metric.closedBall_mem_nhds v one_pos]
    with t ht ht1 u hu
  rw [Metric.mem_closedBall, Real.dist_eq] at ht1
  have hsq : |t - v| ≤ √|t - v| := Real.le_sqrt_of_sq_le (by nlinarith [abs_nonneg (t - v)])
  have hseg : ∀ s ∈ uIcc v t, (u, s) ∈ K := fun s hs =>
    ⟨hu, (convex_closedBall v δ).segment_subset (Metric.mem_closedBall_self hδ.le) ht
      (segment_eq_uIcc v t ▸ hs)⟩
  have hline :=
    ((hat _ (hseg v left_mem_uIcc)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt u
      ((hasDerivAt_id u).prodMk (hasDerivAt_const u v))
  have hderiv : deriv (fun u => M.arcPosition G b (u, v)) u = D (u, v) := hline.deriv
  rw [hderiv]
  have hb : B₁ ≤ max 0 (max B₁ B₂) ∧ B₂ ≤ max 0 (max B₁ B₂) :=
    ⟨(le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  have hstep : max 0 (max B₁ B₂) * |t - v| ≤ max 0 (max B₁ B₂) * √|t - v| :=
    mul_le_mul_of_nonneg_left hsq (le_max_left _ _)
  exact ⟨(norm_sub_le_snd (B := max 0 (max B₁ B₂))
      (fun s hs => (hat _ (hseg s hs)).differentiableAt (by simp))
      fun s hs => (hB₁ _ (hseg s hs)).trans hb.1).trans hstep,
    (norm_sub_le_snd (F := D) (B := max 0 (max B₁ B₂))
      (fun s hs => (hatD _ (hseg s hs)).differentiableAt (by simp))
      fun s hs => (hB₂ _ (hseg s hs)).trans hb.2).trans hstep⟩

/-- The estimate at the level of an end of an arc. -/
lemma exists_estimate_of_end (b : M.Arc) {q : ℝ} (hq : q = M.start b ∨ q = M.stop b) :
    ∃ C, ∀ᶠ t in 𝓝 (height (G 0 b.1 q)), ∀ u ∈ Icc (0 : ℝ) 1,
      t ∈ Ioo (M.bottom (G 0) b) (M.top (G 0) b) →
      ‖M.arcPosition G b (u, t) - M.arcPosition G b (u, height (G 0 b.1 q))‖ ≤
          C * √|t - height (G 0 b.1 q)| ∧
        ‖fderiv ℝ (M.arcPosition G b) (u, t) (1, 0) -
          deriv (fun u => M.arcPosition G b (u, height (G 0 b.1 q))) u‖ ≤
          C * √|t - height (G 0 b.1 q)| := by
  classical
  set v := height (G 0 b.1 q) with hvdef
  set Hh : ℝ × ℝ → ℝ := fun x => height (G x.1 b.1 x.2)
  set Z : ℝ × ℝ → ℂ := fun x => horizontal (G x.1 b.1 x.2)
  have hl := M.start_lt_stop b
  have hqI : q ∈ Icc (M.start b) (M.stop b) := by
    rcases hq with rfl | rfl
    exacts [left_mem_Icc.2 hl.le, right_mem_Icc.2 hl.le]
  have h01 : ∀ s ∈ Icc (M.start b) (M.stop b), s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨(M.zero_le_start b).trans hs.1, hs.2.trans (M.stop_le_one b)⟩
  have hval : ∀ u, Hh (u, q) = v := fun u => by
    rcases hq with e | e <;> rw [hvdef, e]
    · exact h.value_eq u b
    · show height (G u b.1 (M.stop b)) = _
      rw [M.height_stop (h.mesh u).periodic, M.height_stop (h.mesh 0).periodic]
      exact h.value_eq u _
  have hpoint : ∃ k, M.point b.1 k = q := by
    rcases hq with rfl | rfl
    exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
  have hslope0 : ∀ u, fderiv ℝ Hh (u, q) (0, 1) = 0 := fun u => by
    rw [h.fderiv_height_snd]
    exact ((h.mesh u).critical b.1 q (h01 q hqI)).2 hpoint
  -- the derivative of the height in the member and its derivative along the arc
  set D : ℝ × ℝ → ℝ := fun x => fderiv ℝ Hh x (1, 0)
  set E : ℝ × ℝ → ℝ := fun x => fderiv ℝ D x (0, 1)
  have hsH : ContDiff ℝ ∞ Hh := h.contDiff_height b.1
  have hsD : ContDiff ℝ ∞ D := (hsH.fderiv_right (le_refl _)).clm_apply contDiff_const
  have hsE : ContDiff ℝ ∞ E := (hsD.fderiv_right (le_refl _)).clm_apply contDiff_const
  have hsZ : ContDiff ℝ ∞ Z := h.contDiff_horizontal b.1
  have hsZu : ContDiff ℝ ∞ fun x => fderiv ℝ Z x (1, 0) :=
    (hsZ.fderiv_right (le_refl _)).clm_apply contDiff_const
  have hD0 : ∀ u, D (u, q) = 0 := fun u => by
    have h1 := ((hsH.differentiable (by simp)) (u, q)).hasFDerivAt.comp_hasDerivAt u
      ((hasDerivAt_id u).prodMk (hasDerivAt_const u q))
    exact h1.unique ((hasDerivAt_const u v).congr_of_eventuallyEq
      (Eventually.of_forall fun u => hval u))
  have hE0 : ∀ u, E (u, q) = 0 := fun u => by
    have hd : Differentiable ℝ (fderiv ℝ Hh) :=
      (hsH.fderiv_right (m := ∞) (le_refl _)).differentiable (by simp)
    have hsymm := (hsH.contDiffAt (x := (u, q))).isSymmSndFDerivAt
      (by simpa [minSmoothness_of_isRCLikeNormedField] using
        WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
    have h1 := ((ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).hasFDerivAt.comp (u, q)
      (hd (u, q)).hasFDerivAt).comp_hasDerivAt u ((hasDerivAt_id u).prodMk (hasDerivAt_const u q))
    have h2 : HasDerivAt (fun u => fderiv ℝ Hh (u, q) (0, 1)) 0 u :=
      (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall hslope0)
    have h3 := h1.unique h2
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] at h3
    have h4 := ((ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).hasFDerivAt.comp (u, q)
      (hd (u, q)).hasFDerivAt).fderiv
    show fderiv ℝ D (u, q) (0, 1) = 0
    rw [show D = (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)) ∘ fderiv ℝ Hh from rfl, h4,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      hsymm.eq ((0, 1) : ℝ × ℝ) (1, 0)]
    exact h3
  -- uniform bounds
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (f := fun x => (fderiv ℝ E x (0, 1), fderiv ℝ Z x (0, 1),
      fderiv ℝ (fun x => fderiv ℝ Z x (1, 0)) x (0, 1)))
    ((((hsE.continuous_fderiv (by simp)).clm_apply continuous_const).prodMk
      (((hsZ.continuous_fderiv (by simp)).clm_apply continuous_const).prodMk
        ((hsZu.continuous_fderiv (by simp)).clm_apply continuous_const))).continuousOn)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (0, 0) ⟨left_mem_Icc.2 zero_le_one,
    left_mem_Icc.2 zero_le_one⟩)
  obtain ⟨c, hc, hsl⟩ : ∃ c > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      ∃ k, c * |s - M.point b.1 k| ≤ |deriv (height ∘ G u b.1) s| := by
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (h.isC2Family.exists_slope_bound
      (K := Icc (0 : ℝ) 1) isCompact_Icc b.1 (M.point b.1) (fun x _ => (h.mesh x).critical b.1)
      (fun k => ⟨M.point_zero b.1 ▸ (M.strictMono_point b.1).monotone (Fin.zero_le k),
        M.point_last b.1 ▸ (M.strictMono_point b.1).monotone (Fin.le_last k)⟩)
      fun x _ => (h.mesh x).toIsMorseCurves)
    exact ⟨ε / 2, half_pos hε, fun u hu s hs =>
      hball (y := ε / 2) (by simp [abs_of_pos hε, hε]) (u, s) ⟨hu, hs⟩⟩
  set ρ := (M.stop b - M.start b) / 2 with hρ
  have hρ0 : 0 < ρ := by rw [hρ]; linarith
  -- near the end the slope is at least a multiple of the distance to it
  have hnear : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (M.start b) (M.stop b), |s - q| ≤ ρ →
      c * |s - q| ≤ |deriv (height ∘ G u b.1) s| := by
    intro u hu s hs hsρ
    obtain ⟨k, hk⟩ := hsl u hu s (h01 s hs)
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hc.le) hk
    rw [abs_le] at hsρ
    rcases le_or_gt (k : ℕ) b.2 with hle | hgt
    · have hkp : M.point b.1 k ≤ M.start b :=
        (M.strictMono_point b.1).monotone (by simpa [Fin.le_def] using hle)
      rw [abs_of_nonneg (sub_nonneg.2 (hkp.trans hs.1))]
      rcases hq with e | e <;> rw [e] at hsρ ⊢ <;> refine abs_le.2 ⟨?_, ?_⟩ <;>
        linarith [hs.1, hs.2]
    · have hkp : M.stop b ≤ M.point b.1 k :=
        (M.strictMono_point b.1).monotone (by simpa [Fin.le_def] using hgt)
      rw [abs_of_nonpos (sub_nonpos.2 (hs.2.trans hkp))]
      rcases hq with e | e <;> rw [e] at hsρ ⊢ <;> refine abs_le.2 ⟨?_, ?_⟩ <;>
        linarith [hs.1, hs.2]
  set C₀ := √(2 / c) * (B + B * (B / c))
  refine ⟨√(2 / c) * B + C₀, ?_⟩
  have hsmall : ∀ᶠ t in 𝓝 v, |t - v| < c / 2 * ρ ^ 2 := by
    filter_upwards [Metric.ball_mem_nhds v (show 0 < c / 2 * ρ ^ 2 by positivity)] with t ht
    rwa [Metric.mem_ball, Real.dist_eq] at ht
  filter_upwards [hsmall] with t ht u hu htI
  have htu : t ∈ Ioo (M.bottom (G u) b) (M.top (G u) b) := by rwa [h.bottom_eq, h.top_eq]
  have hM := h.mesh u
  set σ := M.arcParam (G u) b t
  have hσI : σ ∈ Ioo (M.start b) (M.stop b) := hM.arcParam_mem_Ioo htu
  have hσt : Hh (u, σ) = t := (hM.arcParam_mem (Ioo_subset_Icc_self htu)).2
  have hdiff : Differentiable ℝ (height ∘ G u b.1) :=
    (hM.contDiff_height b.1).differentiable (by simp)
  have hσρ : |σ - q| ≤ ρ := by
    by_contra hgt
    rw [not_le] at hgt
    obtain ⟨r, hr, hrq⟩ : ∃ r ∈ uIcc q σ, |r - q| = ρ := by
      rcases le_total q σ with hle | hle
      · exact ⟨q + ρ, by rw [uIcc_of_le hle]; constructor <;>
          linarith [abs_of_nonneg (sub_nonneg.2 hle)], by simp [abs_of_pos hρ0]⟩
      · exact ⟨q - ρ, by rw [uIcc_of_ge hle]; constructor <;>
          linarith [abs_of_nonpos (sub_nonpos.2 hle)], by simp [abs_of_pos hρ0]⟩
    have hsub : uIcc q σ ⊆ Icc (M.start b) (M.stop b) :=
      uIcc_subset_Icc hqI (Ioo_subset_Icc_self hσI)
    have hr1 : c / 2 * (r - q) ^ 2 ≤ |(height ∘ G u b.1) r - (height ∘ G u b.1) q| :=
      mul_sq_le_abs_sub hdiff fun x hx => hnear u hu x (hsub (uIcc_subset_uIcc_left hr hx))
        ((abs_sub_left_of_mem_uIcc hx).trans hrq.le)
    rw [← sq_abs, hrq] at hr1
    have hmono : |(height ∘ G u b.1) r - (height ∘ G u b.1) q| ≤ |t - v| := by
      rw [← hσt, ← hval u]
      simp only [comp_apply, Hh]
      rcases hM.strictMonoOn_or_strictAntiOn b with ⟨-, hm, -⟩ | ⟨-, hm, -⟩
      · rcases le_total q σ with hle | hle
        · rw [uIcc_of_le hle] at hr hsub
          have h1 := hm.monotoneOn hqI (hsub hr) hr.1
          have h2 := hm.monotoneOn (hsub hr) (Ioo_subset_Icc_self hσI) hr.2
          simp only [comp_apply] at h1 h2
          rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
        · rw [uIcc_of_ge hle] at hr hsub
          have h1 := hm.monotoneOn (hsub hr) hqI hr.2
          have h2 := hm.monotoneOn (Ioo_subset_Icc_self hσI) (hsub hr) hr.1
          simp only [comp_apply] at h1 h2
          rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      · rcases le_total q σ with hle | hle
        · rw [uIcc_of_le hle] at hr hsub
          have h1 := hm.antitoneOn hqI (hsub hr) hr.1
          have h2 := hm.antitoneOn (hsub hr) (Ioo_subset_Icc_self hσI) hr.2
          simp only [comp_apply] at h1 h2
          rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
        · rw [uIcc_of_ge hle] at hr hsub
          have h1 := hm.antitoneOn (hsub hr) hqI hr.2
          have h2 := hm.antitoneOn (Ioo_subset_Icc_self hσI) (hsub hr) hr.1
          simp only [comp_apply] at h1 h2
          rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    linarith
  have hsq : |σ - q| ≤ √(2 / c) * √|t - v| := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    have h1 : c / 2 * (σ - q) ^ 2 ≤ |(height ∘ G u b.1) σ - (height ∘ G u b.1) q| :=
      mul_sq_le_abs_sub hdiff fun x hx => hnear u hu x
        (uIcc_subset_Icc hqI (Ioo_subset_Icc_self hσI) hx)
        ((abs_sub_left_of_mem_uIcc hx).trans hσρ)
    simp only [comp_apply] at h1
    rw [show height (G u b.1 σ) = t from hσt, show height (G u b.1 q) = v from hval u] at h1
    rw [sq_abs, div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith
  -- the segment between the end and the point
  have hseg : ∀ s ∈ uIcc q σ, (u, s) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨hu, h01 s (uIcc_subset_Icc hqI (Ioo_subset_Icc_self hσI) hs)⟩
  have hE : ∀ s ∈ uIcc q σ, ‖E (u, s)‖ ≤ B * |σ - q| := fun s hs => by
    have := norm_sub_le_snd (F := E) (u := u) (p := q) (q := s)
      (fun y _ => (hsE.differentiable (by simp)) _) (B := B) fun y hy =>
        (norm_fst_le _).trans (hB _ (hseg y (uIcc_subset_uIcc_left hs hy)))
    rw [hE0, sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hs) hB0)
  have hD : |D (u, σ)| ≤ B * |σ - q| * |σ - q| := by
    have := norm_sub_le_snd (F := D) (fun y _ => (hsD.differentiable (by simp)) _) hE
    rwa [hD0, sub_zero, Real.norm_eq_abs] at this
  -- the parameter as a function of the member
  set par : ℝ × ℝ → ℝ := fun z => M.arcParam (G z.1) b z.2
  have hpar : DifferentiableAt ℝ par (u, t) :=
    (h.contDiffAt_arcParam (x := (u, t)) htI).differentiableAt (by simp)
  set su := fderiv ℝ par (u, t) (1, 0)
  have hsu : D (u, σ) + su * fderiv ℝ Hh (u, σ) (0, 1) = 0 := by
    have hin := hpar.hasFDerivAt.comp_hasDerivAt u
      ((hasDerivAt_id u).prodMk (hasDerivAt_const u t))
    have h0 := ((hsH.differentiable (by simp)) (u, σ)).hasFDerivAt.comp_hasDerivAt_of_eq u
      ((hasDerivAt_id u).prodMk hin) rfl
    have h1 : HasDerivAt (fun u' => Hh (u', par (u', t))) (fderiv ℝ Hh (u, σ) (1, su)) u := h0
    have h2 : HasDerivAt (fun u' => Hh (u', par (u', t))) 0 u :=
      (hasDerivAt_const u t).congr_of_eventuallyEq (Eventually.of_forall fun u' =>
        ((h.mesh u').arcParam_mem (b := b) (t := t)
          (by rw [h.bottom_eq, h.top_eq]; exact Ioo_subset_Icc_self htI)).2)
    have h3 := h1.unique h2
    rwa [show ((1 : ℝ), su) = ((1, 0) : ℝ × ℝ) + su • ((0, 1) : ℝ × ℝ) by simp,
      map_add, map_smul, smul_eq_mul] at h3
  have hσq : 0 < |σ - q| := abs_pos.2 (sub_ne_zero.2 fun e => by
    rcases hq with rfl | rfl <;> linarith [hσI.1, hσI.2])
  have hsu' : |su| ≤ B / c * |σ - q| := by
    have h1 : c * |σ - q| ≤ |fderiv ℝ Hh (u, σ) (0, 1)| := by
      rw [h.fderiv_height_snd]
      exact hnear u hu σ (Ioo_subset_Icc_self hσI) hσρ
    have h2 : |su| * |fderiv ℝ Hh (u, σ) (0, 1)| = |D (u, σ)| := by
      rw [← abs_mul, ← abs_neg (D (u, σ))]
      congr 1
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    refine le_of_mul_le_mul_right ?_ hσq
    calc |su| * c * |σ - q| = |su| * (c * |σ - q|) := by ring
      _ ≤ |su| * |fderiv ℝ Hh (u, σ) (0, 1)| := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ ≤ B * |σ - q| * |σ - q| := h2 ▸ hD
  -- positions
  have hend : ∀ u', M.arcPosition G b (u', v) = Z (u', q) := fun u' => by
    show horizontal (G u' b.1 (M.arcParam (G u') b v)) = _
    rw [← hval u', (h.mesh u').arcParam_height hqI]
  have hZs : ∀ y ∈ uIcc q σ, ‖fderiv ℝ Z (u, y) (0, 1)‖ ≤ B := fun y hy =>
    (norm_fst_le _).trans ((norm_snd_le _).trans (hB _ (hseg y hy)))
  have hσle : |σ - q| * B ≤ √(2 / c) * B * √|t - v| := by
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hsq hB0
  have hC : 0 ≤ √|t - v| := Real.sqrt_nonneg _
  have hC0 : 0 ≤ C₀ := by positivity
  constructor
  · rw [hend]
    refine (norm_sub_le_snd (fun y _ => (hsZ.differentiable (by simp)) _) hZs).trans ?_
    rw [mul_comm B, add_mul]
    exact le_add_of_le_of_nonneg hσle (mul_nonneg hC0 hC)
  · have hfd : fderiv ℝ (M.arcPosition G b) (u, t) (1, 0) =
        fderiv ℝ Z (u, σ) (1, 0) + su • fderiv ℝ Z (u, σ) (0, 1) := by
      have hin : HasFDerivAt (fun z : ℝ × ℝ => (z.1, par z))
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ par (u, t))) (u, t) :=
        hasFDerivAt_fst.prodMk hpar.hasFDerivAt
      have h0 := HasFDerivAt.comp (f := fun z : ℝ × ℝ => (z.1, par z)) (u, t)
        ((hsZ.differentiable (by simp)) (u, σ)).hasFDerivAt hin
      have h1 : HasFDerivAt (M.arcPosition G b)
          ((fderiv ℝ Z (u, σ)).comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ par (u, t))))
          (u, t) := h0
      rw [h1.fderiv, ← map_smul, ← map_add]
      simp [su]
    have hdL : deriv (fun u => M.arcPosition G b (u, v)) u = fderiv ℝ Z (u, q) (1, 0) := by
      rw [funext hend]
      exact (((hsZ.differentiable (by simp)) (u, q)).hasFDerivAt.comp_hasDerivAt u
        ((hasDerivAt_id u).prodMk (hasDerivAt_const u q))).deriv
    rw [hfd, hdL, add_sub_right_comm]
    refine (norm_add_le _ _).trans ?_
    have h1 := norm_sub_le_snd (F := fun x => fderiv ℝ Z x (1, 0)) (u := u)
      (fun y (_ : y ∈ uIcc q σ) => (hsZu.differentiable (by simp)) _) (B := B)
      fun y hy => (norm_snd_le _).trans ((norm_snd_le _).trans (hB _ (hseg y hy)))
    have h2 : ‖su • fderiv ℝ Z (u, σ) (0, 1)‖ ≤ B / c * |σ - q| * B := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hsu' (hZs σ right_mem_uIcc) (norm_nonneg _) (by positivity)
    refine (add_le_add h1 h2).trans ?_
    have hmul : |σ - q| * (B + B * (B / c)) ≤ √(2 / c) * √|t - v| * (B + B * (B / c)) :=
      mul_le_mul_of_nonneg_right hsq (by positivity)
    simp only [C₀]
    nlinarith [mul_nonneg (Real.sqrt_nonneg (2 / c)) (mul_nonneg hB0 hC)]

/-- Near a level in the closed interval of heights of an arc the position on the arc and its
derivative in the member are within a multiple of the square root of the distance from those at
that level. -/
theorem exists_arcPosition_estimate (b : M.Arc) {v : ℝ}
    (hv : v ∈ Icc (M.bottom (G 0) b) (M.top (G 0) b)) :
    ∃ C, ∀ᶠ t in 𝓝 v, ∀ u ∈ Icc (0 : ℝ) 1,
      t ∈ Ioo (M.bottom (G 0) b) (M.top (G 0) b) →
      ‖M.arcPosition G b (u, t) - M.arcPosition G b (u, v)‖ ≤ C * √|t - v| ∧
        ‖fderiv ℝ (M.arcPosition G b) (u, t) (1, 0) -
          deriv (fun u => M.arcPosition G b (u, v)) u‖ ≤ C * √|t - v| := by
  rcases eq_or_lt_of_le hv.1 with hb | hb
  · rcases min_choice (height (G 0 b.1 (M.start b))) (height (G 0 b.1 (M.stop b))) with e | e
    · rw [show v = height (G 0 b.1 (M.start b)) from hb.symm.trans e]
      exact h.exists_estimate_of_end b (.inl rfl)
    · rw [show v = height (G 0 b.1 (M.stop b)) from hb.symm.trans e]
      exact h.exists_estimate_of_end b (.inr rfl)
  rcases eq_or_lt_of_le hv.2 with ht | ht
  · rcases max_choice (height (G 0 b.1 (M.start b))) (height (G 0 b.1 (M.stop b))) with e | e
    · rw [show v = height (G 0 b.1 (M.start b)) from ht.trans e]
      exact h.exists_estimate_of_end b (.inl rfl)
    · rw [show v = height (G 0 b.1 (M.stop b)) from ht.trans e]
      exact h.exists_estimate_of_end b (.inr rfl)
  obtain ⟨C, hC⟩ := h.exists_estimate_of_mem_Ioo b ⟨hb, ht⟩
  exact ⟨C, hC.mono fun t ht u hu _ => ht u hu⟩

end IsConstantFamily

end Canon.Kontsevich
