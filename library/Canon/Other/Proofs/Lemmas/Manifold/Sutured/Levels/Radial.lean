import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.BandTurn
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.RadialIn
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.RadialTurn
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.SheetPath
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.TipChart
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.Turned

/-!
# A path to a radial sheet

A sheet with a band rim of a piece with the sets of a piece in a window is joined by sheets to
one that is radial in the window: on the edge it is turned until it is, on the bands of the filled
sutures, a function of the suture function of the piece in the window, and then it is made
constant along rays near the tips.

## Main results

* `Canon.Sutured.exists_radial`
-/

noncomputable section

open Set Filter Function Topology Metric
open scoped Manifold ContDiff

namespace Canon.Sutured

/-- Two vectors of a plane with nonzero cross product under a linear map make it bijective. -/
private theorem bijective_prod_of_det_ne_zero {h s : ℂ →L[ℝ] ℝ} {w : ℂ}
    (hdet : h w * s (Complex.I * w) - h (Complex.I * w) * s w ≠ 0) :
    Bijective (h.prod s) := by
  have hw : w ≠ 0 := fun h0 => hdet (by simp [h0])
  have hinj : Injective (h.prod s) := (injective_iff_map_eq_zero _).2 fun v hv => by
    have hv' : v = (v / w).re • w + (v / w).im • (Complex.I * w) := by
      rw [Complex.real_smul, Complex.real_smul, ← mul_assoc, ← add_mul, Complex.re_add_im,
        div_mul_cancel₀ _ hw]
    set a := (v / w).re
    set b := (v / w).im
    have h1 : a * h w + b * h (Complex.I * w) = 0 := by
      have := congrArg Prod.fst hv
      rw [hv'] at this
      simpa [-Complex.real_smul] using this
    have h2 : a * s w + b * s (Complex.I * w) = 0 := by
      have := congrArg Prod.snd hv
      rw [hv'] at this
      simpa [-Complex.real_smul] using this
    set d := h w * s (Complex.I * w) - h (Complex.I * w) * s w with hd
    have ha' : a * d = 0 := by
      rw [hd]
      linear_combination (s (Complex.I * w)) * h1 - (h (Complex.I * w)) * h2
    have hb' : b * d = 0 := by
      rw [hd]
      linear_combination (h w) * h2 - (s w) * h1
    have ha := (mul_eq_zero.1 ha').resolve_right hdet
    have hb := (mul_eq_zero.1 hb').resolve_right hdet
    rw [hv', ha, hb]
    simp
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := ((h.prod s : ℂ →L[ℝ] ℝ × ℝ) : ℂ →ₗ[ℝ] ℝ × ℝ)) (by simp)).1 hinj⟩

open ThinPosition

variable {K : Knot} {W : Window K} {P Q : Piece SphereThree} {φ : SphereThree → ℂ}

/-- A sheet with a band rim of a piece with the sets of one in a window is joined by sheets to
one that is radial in the window. -/
theorem exists_radial (hPQ : P.HasSameSets Q) (hwin : IsInWindow W Q)
    (hφ : P.IsSheet φ) (hb : P.HasBandRim φ) :
    ∃ Φ : ℝ → SphereThree → ℂ, Q.IsSheetPath Φ ∧ Φ 0 = φ ∧ IsRadialIn W Q (Φ 1) := by
  obtain ⟨points, V₀, H₀, S₀, hV₀, hsub, hfilled, hprod₀, hrise₀, hseg, e, he₀⟩ := hwin
  have hfilledP : P.filled = W.tube '' (univ ×ˢ (points : Set ℂ)) := hPQ.filled_eq ▸ hfilled
  have hemb := W.seifert.1.isOpenEmbedding
  have hline : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ fun w : ℂ => W.tube (1, w) :=
    W.contMDiff_tube.comp (contMDiff_const.prodMk contMDiff_id)
  set H : ℂ → ℝ := fun w => Q.height (W.tube (1, w))
  set S : ℂ → ℝ := fun w => Q.sign (W.tube (1, w))
  have hH : ContDiff ℝ ∞ H := (Q.isCompactSide.contMDiff.comp hline).contDiff
  have hS : ContDiff ℝ ∞ S := (Q.contMDiff_sign.comp hline).contDiff
  have hprod : ∀ θ, ∀ w ∈ V₀, Q.height (W.tube (θ, w)) = H w ∧ Q.sign (W.tube (θ, w)) = S w :=
    fun θ w hw => ⟨(hprod₀ θ w hw).1.trans (hprod₀ 1 w hw).1.symm,
      (hprod₀ θ w hw).2.trans (hprod₀ 1 w hw).2.symm⟩
  set J : ℂ → ℝ := fun w =>
    fderiv ℝ H w w * fderiv ℝ S w (Complex.I * w) - fderiv ℝ H w (Complex.I * w) * fderiv ℝ S w w
  have hJ : Continuous J := by
    have h1 := hH.continuous_fderiv (by simp)
    have h2 := hS.continuous_fderiv (by simp)
    fun_prop
  have hfd : ∀ w ∈ V₀, fderiv ℝ H w = fderiv ℝ H₀ w ∧ fderiv ℝ S w = fderiv ℝ S₀ w :=
    fun w hw => ⟨Filter.EventuallyEq.fderiv_eq (eventually_of_mem (hV₀.mem_nhds hw) fun v hv =>
      (hprod₀ 1 v hv).1), Filter.EventuallyEq.fderiv_eq (eventually_of_mem (hV₀.mem_nhds hw)
        fun v hv => (hprod₀ 1 v hv).2)⟩
  have hrise : ∀ w ∈ points, 0 < fderiv ℝ H w w ∧ 0 < e * J w := fun w hw => by
    simp only [J, (hfd w (hsub hw).1).1, (hfd w (hsub hw).1).2]
    exact ⟨hrise₀ w hw, he₀ w hw⟩
  have hmemQ : ∀ θ, ∀ w ∈ points, W.tube (θ, w) ∈ Q.filled := fun θ w hw =>
    hfilled ▸ ⟨(θ, w), ⟨mem_univ _, hw⟩, rfl⟩
  obtain ⟨δ₁, hδ₁, hturn⟩ := hφ.exists_bandTurn hPQ hb
  -- disjoint charts about the tips
  obtain ⟨U, hU, hUd⟩ := points.finite_toSet.t2_separation
  set Z : Set ℂ := {w | ∀ θ : Circle, |P.sign (W.tube (θ, w))| < δ₁}
  have hZ : IsOpen Z := isOpen_iff_eventually.2 fun w hw => by
    have hc : Continuous fun a : ℂ × Circle => |P.sign (W.tube (a.2, a.1))| :=
      (P.continuous_sign.comp (hemb.continuous.comp (continuous_snd.prodMk continuous_fst))).abs
    filter_upwards [(isCompact_univ (X := Circle)).eventually_forall_of_forall_eventually
      (P := fun (v : ℂ) θ => |P.sign (W.tube (θ, v))| < δ₁) (x₀ := w)
      fun θ _ => hc.continuousAt.eventually (gt_mem_nhds (hw θ))] with v hv θ
    exact hv θ (mem_univ θ)
  set Opn : ℂ → Set ℂ := fun p => U p ∩ (V₀ ∩ W.tips) ∩ {w | 0 < e * J w} ∩ Z
  have hOpn : ∀ p, IsOpen (Opn p) := fun p => (((hU p).2.inter (hV₀.inter W.isOpen_tips)).inter
    (isOpen_lt continuous_const (continuous_const.mul hJ))).inter hZ
  have hpOpn : ∀ p ∈ points, p ∈ Opn p := fun p hp =>
    ⟨⟨⟨(hU p).1, hsub hp⟩, (hrise p hp).2⟩, fun θ => by
      rw [show P.sign (W.tube (θ, p)) = 0 from
        (P.filled_subset (hPQ.filled_eq ▸ hmemQ θ p hp)).2, abs_zero]
      exact hδ₁⟩
  have hchart := fun i : points => exists_tipChart (hOpn i) hH hS (hpOpn i i.2)
    (Q.filled_subset (hmemQ 1 i i.2)).1 (W.norm_tips i (hsub i.2).2).1 (hrise i i.2).1
    (by
      rw [((hH.differentiable (by simp) (i : ℂ)).hasFDerivAt.prodMk
        (hS.differentiable (by simp) (i : ℂ)).hasFDerivAt).fderiv]
      exact bijective_prod_of_det_ne_zero (w := (i : ℂ)) fun h0 => by
        have := (hrise i i.2).2
        simp only [J, h0, mul_zero, lt_self_iff_false] at this)
    (f := fun a : Circle × ℂ => Q.height (W.tube a)) (Q.continuous_height.comp hemb.continuous)
    (fun θ w hw => (hprod θ w hw.1.1.2.1).1)
    (fun θ s hs => not_le.1 (hseg θ i i.2 s hs))
  choose ch ρ hρ hpch hsrc hch0 hcoord hchs hchsymm hsq hinj hray using hchart
  have hsq2 : ∀ i, ∀ l ∈ Icc (-ρ i) (ρ i), ((0 : ℝ), l) ∈ (ch i).target := fun i l hl =>
    hsq i ⟨⟨by linarith [hρ i], (hρ i).le⟩, hl⟩
  have hV₀' : ∀ i, ∀ w ∈ (ch i).source, w ∈ V₀ := fun i w hw => (hsrc i hw).1.1.2.1
  have hH0 : ∀ i, ∀ l ∈ Icc (-ρ i) (ρ i), H ((ch i).symm (0, l)) = 0 := fun i l hl => by
    have h := ((hcoord i _ ((ch i).map_target (hsq2 i l hl))).1).symm.trans
      ((ch i).right_inv (hsq2 i l hl))
    exact congrArg Prod.fst h
  have hsymm0 : ∀ i, (ch i).symm (0, 0) = i := fun i => by
    rw [show ((0 : ℝ), (0 : ℝ)) = ch i i from (hch0 i).symm, (ch i).left_inv (hpch i)]
  have hband : ∀ i θ, ∀ l ∈ Icc (-ρ i) (ρ i), W.tube (θ, (ch i).symm (0, l)) ∈
      connectedComponentIn {z ∈ P.edge | |P.sign z| ≤ δ₁} (W.tube (1, i)) := by
    intro i θ l hl
    set line : Circle × ℝ → SphereThree := fun a => W.tube (a.1, (ch i).symm (0, a.2))
    have hc : ContinuousOn line (univ ×ˢ Icc (-ρ i) (ρ i)) := hemb.continuous.comp_continuousOn
      (continuousOn_fst.prodMk ((hchsymm i).continuousOn.comp
        (continuousOn_const.prodMk continuousOn_snd) fun a ha => hsq2 i _ ha.2))
    refine ((isPreconnected_univ.prod isPreconnected_Icc).image line hc).subset_connectedComponentIn
      ⟨(1, 0), ⟨mem_univ _, by linarith [hρ i], (hρ i).le⟩, by simp [line, hsymm0]⟩ ?_
      ⟨(θ, l), ⟨mem_univ _, hl⟩, rfl⟩
    rintro _ ⟨a, ⟨-, ha⟩, rfl⟩
    have hm := (ch i).map_target (hsq2 i _ ha)
    exact ⟨(hPQ.height_eq_zero_iff _).1 ((hprod _ _ (hV₀' i _ hm)).1.trans (hH0 i _ ha)),
      ((hsrc i hm).2 a.1).le⟩
  -- the turn on the edge and the turn along the rays
  set T : points → Set ℂ := fun i => (ch i).source ∩
    ch i ⁻¹' (Ioo (-(ρ i / 2)) (ρ i / 2) ×ˢ Ioo (-(ρ i / 2)) (ρ i / 2))
  have hT : ∀ i, IsOpen (T i) := fun i =>
    (ch i).isOpen_inter_preimage (isOpen_Ioo.prod isOpen_Ioo)
  have hpT : ∀ i : points, (i : ℂ) ∈ T i := fun i => ⟨hpch i, by
    rw [mem_preimage, hch0 i]
    exact ⟨⟨by simp [hρ i], by simp [hρ i]⟩, by simp [hρ i], by simp [hρ i]⟩⟩
  obtain ⟨D, L, hL, hD, hD0, hrim, hfill, hpar, hval⟩ := hturn (W.tube '' (univ ×ˢ ⋃ i, T i))
    (hemb.isOpenMap _ (isOpen_univ.prod (isOpen_iUnion hT))) (by
      rw [hfilledP]
      exact image_mono (prod_mono subset_rfl fun p hp => mem_iUnion.2 ⟨⟨p, hp⟩, hpT ⟨p, hp⟩⟩))
  obtain ⟨A, hA, hA0, hAE, -, -⟩ := hφ.exists_turned hD hD0 hrim hfill isOpen_univ (subset_univ _)
  have hQA : Q.IsSheetPath A := ⟨hA.contMDiff, fun u hu => hPQ.isSheet (hA.isSheet u hu)⟩
  obtain ⟨B, κ, hκ, hBsm, hB0, hBE, hBs, hBv⟩ := (hQA.isSheet 1 ⟨zero_le_one, le_rfl⟩
    ).exists_radialTurn hemb W.seifert.1.isLocalDiffeomorph ch ρ hρ hsq hchs hchsymm
    (fun i j hij => (hUd i.2 j.2 fun h => hij (Subtype.ext h)).mono
      (fun w hw => (hsrc i hw).1.1.1) fun w hw => (hsrc j hw).1.1.1)
    (fun i θ w hw => by rw [(hcoord i w hw).1]; exact (hprod θ w (hV₀' i w hw)).1)
  obtain ⟨Φ, hΦ, hΦ0, hΦ1⟩ := hQA.exists_trans ⟨hBsm, hBs⟩ hB0.symm
  refine ⟨Φ, hΦ, hΦ0.trans hA0, ?_⟩
  rw [hΦ1]
  choose f hfs hfpos hfval using fun i : points =>
    hval (W.tube (1, i)) (hPQ.filled_eq ▸ hmemQ 1 i i.2)
  have hAline : ∀ i θ, ∀ l ∈ Icc (-ρ i) (ρ i), A 1 (W.tube (θ, (ch i).symm (0, l))) =
      f i (L * S ((ch i).symm (0, l))) := fun i θ l hl => by
    have h := hband i θ l hl
    rw [hAE 1 _ (connectedComponentIn_subset _ _ h).1, hfval i _ h,
      (hprod θ _ (hV₀' i _ ((ch i).map_target (hsq2 i l hl)))).2]
  set V : points → Set ℂ := fun i => T i ∩ H ⁻¹' Ioo (-κ) κ
  have hl : ∀ i, ∀ w ∈ V i, rayCoord i w ∈ Ioo (-(ρ i / 2)) (ρ i / 2) ∧
      ch i w = (H w, rayCoord i w) := fun i w hw => by
    have h := (hcoord i w hw.1.1).1
    have h2 := hw.1.2.2
    rw [h] at h2
    exact ⟨h2, h⟩
  have hIcc : ∀ i, ∀ l ∈ Ioo (-(ρ i / 2)) (ρ i / 2), l ∈ Icc (-ρ i) (ρ i) := fun i l hl =>
    ⟨by linarith [hl.1, hρ i], by linarith [hl.2, hρ i]⟩
  have hB : ∀ i θ, ∀ w ∈ V i,
      B 1 (W.tube (θ, w)) = f i (L * S ((ch i).symm (0, rayCoord i w))) := fun i θ w hw => by
    obtain ⟨hl, hc⟩ := hl i w hw
    rw [hBv i θ w hw.1.1 (by rw [hc]; exact abs_lt.2 hw.2)
      (by rw [hc]; exact (abs_lt.2 hl).le), hc]
    exact hAline i θ _ (hIcc i _ hl)
  set F : ℂ → ℂ := fun w => B 1 (W.tube (1, w))
  have hF : ContDiff ℝ ∞ F :=
    ((hBs 1 ⟨zero_le_one, le_rfl⟩).contMDiff.comp hline).contDiff
  have hVo : ∀ i, IsOpen (V i) := fun i => (hT i).inter (isOpen_Ioo.preimage hH.continuous)
  have htips : ∀ i, ∀ w ∈ V i, w ∈ W.tips := fun i w hw => (hsrc i hw.1.1).1.1.2.2
  have hray0 : ∀ i, ∀ w ∈ V i, fderiv ℝ F w w = 0 := fun i w hw => by
    have hd : HasDerivAt (fun t : ℝ => F (t • w)) (fderiv ℝ F w w) 1 := by
      have h := (hF.differentiable (by simp) ((1 : ℝ) • w)).hasFDerivAt.comp_hasDerivAt (1 : ℝ)
        ((hasDerivAt_id' (1 : ℝ)).smul_const w)
      simpa only [one_smul, comp_def] using h
    refine hd.unique ((hasDerivAt_const (1 : ℝ) (F w)).congr_of_eventuallyEq ?_)
    have hcont : Tendsto (fun t : ℝ => t • w) (𝓝 1) (𝓝 w) :=
      (continuous_id.smul continuous_const).tendsto' (1 : ℝ) w (one_smul ℝ w)
    filter_upwards [hcont.eventually ((hVo i).mem_nhds hw),
      eventually_ne_nhds (one_ne_zero (α := ℝ))] with t ht ht0
    simp only [F, hB i 1 w hw, hB i 1 _ ht, rayCoord_smul _ _ ht0]
  refine ⟨points, ⋃ i, V i, H, S, F, isOpen_iUnion hVo,
    iUnion_subset fun i w hw => htips i w hw, fun p hp => mem_iUnion.2 ⟨⟨p, hp⟩, hpT ⟨p, hp⟩, by
      rw [mem_preimage, show H p = 0 from (Q.filled_subset (hmemQ 1 p hp)).1]
      exact ⟨neg_neg_of_pos hκ, hκ⟩⟩,
    hfilled, fun θ w hw => ?_, fun w hw => ?_, fun θ w hw s hs => ?_,
    ⟨e, fun w hw => (hrise w hw).2, fun w hw hw0 hw1 => ?_⟩, fun y hy => ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hw
    exact ⟨(hprod θ w (hV₀' i w hi.1.1)).1, (hprod θ w (hV₀' i w hi.1.1)).2,
      (hB i θ w hi).trans (hB i 1 w hi).symm⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hw
    exact ⟨(hcoord i w hi.1.1).2, hray0 i w hi⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hw
    by_cases hside : W.tube (θ, s • w) ∈ Q.side
    swap
    · exact .inl hside
    refine .inr ?_
    obtain ⟨hl, hc⟩ := hl i w hi
    have hwρ : ch i w ∈ Ioo (-ρ i) (ρ i) ×ˢ Ioo (-ρ i) (ρ i) :=
      prod_mono (Ioo_subset_Ioo (by linarith [hρ i]) (by linarith [hρ i]))
        (Ioo_subset_Ioo (by linarith [hρ i]) (by linarith [hρ i])) hi.1.2
    obtain ⟨hsw, hs0, hHs⟩ := hray i θ w hi.1.1 hwρ s (Ico_subset_Icc_self hs) hside
    have hrc : rayCoord i (s • w) = rayCoord i w := rayCoord_smul _ _ hs0.ne'
    have hne : H (s • w) ≠ H w := fun heq => by
      have h : s • w = w := (ch i).injOn hsw hi.1.1 (by rw [(hcoord i _ hsw).1, hc, heq, hrc])
      exact hs.2.ne (smul_left_injective ℝ (W.norm_tips w (htips i w hi)).1
        (h.trans (one_smul ℝ w).symm))
    have hin : s • w ∈ V i := by
      have h1 := hi.1.2.1
      rw [hc] at h1
      refine ⟨⟨hsw, ?_⟩, ⟨by linarith [hHs.1], hHs.2.trans_lt hi.2.2⟩⟩
      rw [mem_preimage, (hcoord i _ hsw).1, hrc]
      exact ⟨⟨by linarith [hHs.1, hρ i], hHs.2.trans_lt h1.2⟩, hl⟩
    exact ⟨mem_iUnion.2 ⟨i, hin⟩,
      (hB i 1 _ hin).trans (by rw [hrc]; exact (hB i 1 w hi).symm), hHs.2.lt_of_ne hne⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hw
    obtain ⟨-, hc⟩ := hl i w hi
    have hmem := hi.1.1
    have hE := (((hchs i).contDiffAt ((ch i).open_source.mem_nhds hmem)).differentiableAt
      (by simp)).hasFDerivAt
    have hSy := (((hchsymm i).contDiffAt ((ch i).open_target.mem_nhds
      ((ch i).map_source hmem))).differentiableAt (by simp)).hasFDerivAt
    set A₁ := fderiv ℝ (ch i) w
    set B₁ := fderiv ℝ (ch i).symm (ch i w)
    have hid : B₁.comp A₁ = ContinuousLinearMap.id ℝ ℂ := (hSy.comp w hE).unique
      ((hasFDerivAt_id w).congr_of_eventuallyEq (eventually_of_mem
        ((ch i).open_source.mem_nhds hmem) fun v hv => (ch i).left_inv hv))
    have hA1 : (ContinuousLinearMap.fst ℝ ℝ ℝ).comp A₁ = fderiv ℝ H w := hE.fst.unique
      ((hH.differentiable (by simp) w).hasFDerivAt.congr_of_eventuallyEq (eventually_of_mem
        ((ch i).open_source.mem_nhds hmem) fun v hv => congrArg Prod.fst (hcoord i v hv).1))
    set Pr : ℝ × ℝ →L[ℝ] ℝ × ℝ := (0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hK : HasFDerivAt (fun v => (ch i).symm (Pr (ch i v))) (B₁.comp (Pr.comp A₁)) w := by
      have h := hSy
      rw [show ch i w = Pr (ch i w) by rw [hc]; simp [Pr, hw0]] at h
      exact h.comp w (Pr.hasFDerivAt.comp w hE)
    have hFeq : F =ᶠ[𝓝 w] fun v => f i (L * S ((ch i).symm (Pr (ch i v)))) :=
      eventually_of_mem ((hVo i).mem_nhds hi) fun v hv => by
        show F v = f i (L * S ((ch i).symm (Pr (ch i v))))
        rw [(hl i v hv).2]
        exact hB i 1 v hv
    have hwK : (ch i).symm (Pr (ch i w)) = w := by
      rw [show Pr (ch i w) = ch i w by rw [hc]; simp [Pr, hw0], (ch i).left_inv hmem]
    have hSK : HasFDerivAt (fun v => L * S ((ch i).symm (Pr (ch i v))))
        (L • (fderiv ℝ S w).comp (B₁.comp (Pr.comp A₁))) w :=
      (((hwK.symm ▸ (hS.differentiable (by simp) w).hasFDerivAt :
        HasFDerivAt S (fderiv ℝ S w) ((ch i).symm (Pr (ch i w)))).comp w hK).const_mul L)
    have hfd : HasDerivAt (f i) (deriv (f i) (L * S ((ch i).symm (Pr (ch i w)))))
        (L * S ((ch i).symm (Pr (ch i w)))) :=
      ((hfs i).differentiable (by simp) _).hasDerivAt
    have hdF := (hfd.hasFDerivAt.comp w hSK).congr_of_eventuallyEq hFeq
    -- a vector along the edge with the same derivative as the turn about the knot
    have hr := (hcoord i w hmem).2
    set v := Complex.I * w - (fderiv ℝ H w (Complex.I * w) / fderiv ℝ H w w) • w
    have hv : fderiv ℝ H w v = 0 := by
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hr.ne', sub_self]
    have hFv : fderiv ℝ F w (Complex.I * w) = fderiv ℝ F w v := by
      rw [map_sub, map_smul, hray0 i w hi, smul_zero, sub_zero]
    have hKv : B₁ (Pr (A₁ v)) = v := by
      rw [show Pr (A₁ v) = A₁ v from Prod.ext
        ((DFunLike.congr_fun hA1 v).trans hv).symm rfl]
      exact DFunLike.congr_fun hid v
    have hS' : fderiv ℝ S w v = J w / fderiv ℝ H w w := by
      simp only [v, map_sub, map_smul, smul_eq_mul, J]
      field_simp
    rw [hFv, hdF.fderiv, hwK]
    have hc1 : f i (L * S w) = 1 := by
      rw [← hw1, hFeq.eq_of_nhds]
      simp only [hwK]
    simp only [smul_apply, ContinuousLinearMap.toSpanSingleton_apply,
      ContinuousLinearMap.comp_apply,
      hKv, hS', Complex.real_smul, Complex.im_ofReal_mul, smul_eq_mul]
    have hJw : 0 < e * J w := (hsrc i hmem).1.2
    calc (0 : ℝ) < L * (e * J w) / fderiv ℝ H w w * (deriv (f i) (L * S w)).im :=
          mul_pos (div_pos (mul_pos hL hJw) hr) (hfpos i _ hc1)
      _ = _ := by ring
  · have hBP : ∀ x ∈ P.edge, B 1 x = φ x * (Circle.exp (D (1, x)) : ℂ) := fun x hx =>
      (hBE 1 (hPQ.edge_eq.symm ▸ hx)).trans (hAE 1 x hx)
    obtain ⟨⟨θ, w⟩, ⟨-, hw⟩, rfl⟩ := hpar (B 1) hBP y (hPQ.isParallelToFilled_iff.1 hy)
    obtain ⟨i, hi⟩ := mem_iUnion.1 hw
    have hyr : Q.height (W.tube (θ, w)) = 0 ∧ B 1 (W.tube (θ, w)) = 1 := hy.1
    have hmem := hi.1
    have hc := (hcoord i w hmem).1
    set l := rayCoord i w
    have hHw : H w = 0 := (hprod θ w (hV₀' i w hmem)).1.symm.trans hyr.1
    have hlρ : l ∈ Ioo (-(ρ i / 2)) (ρ i / 2) := by
      have h := hi.2.2
      rwa [hc] at h
    have hwl : (ch i).symm (0, l) = w := by
      rw [show ((0 : ℝ), l) = ch i w by rw [hc, hHw], (ch i).left_inv hmem]
    have hl0 : l ≠ 0 := fun h0 => by
      rw [h0, hsymm0] at hwl
      exact (hBs 1 ⟨zero_le_one, le_rfl⟩).ne_one_of_filled _ (hwl ▸ hmemQ θ i i.2) hyr.2
    have hseg' : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) * l ∈ Ioo (-(ρ i / 2)) (ρ i / 2) := fun t ht => by
      refine (abs_lt.1 (lt_of_le_of_lt ?_ (abs_lt.2 hlρ)))
      rw [abs_mul, abs_of_nonneg (by linarith [ht.2] : 0 ≤ 1 - t)]
      exact mul_le_of_le_one_left (abs_nonneg l) (by linarith [ht.1])
    refine ⟨θ, fun t => (ch i).symm (0, (1 - t) * l), ?_, fun a ha b hb hab => ?_, ?_, ?_,
      fun t ht => ?_⟩
    · exact (hchsymm i).continuousOn.comp (by fun_prop) fun t ht =>
        hsq2 i _ (hIcc i _ (hseg' t ht))
    · have h := congrArg Prod.snd ((ch i).symm.injOn (hsq2 i _ (hIcc i _ (hseg' a ha)))
        (hsq2 i _ (hIcc i _ (hseg' b hb))) hab)
      have := mul_right_cancel₀ hl0 h
      linarith
    · simp only [sub_zero, one_mul, hwl]
    · simp [hsymm0]
    · have hlt := hseg' t (Ico_subset_Icc_self ht)
      have htgt := hsq2 i _ (hIcc i _ hlt)
      have hg := (ch i).map_target htgt
      refine ⟨mem_iUnion.2 ⟨i, ⟨hg, ?_⟩, ?_⟩, hH0 i _ (hIcc i _ hlt), fun hS0 => ?_⟩
      · rw [mem_preimage, (ch i).right_inv htgt]
        exact ⟨⟨by linarith [hρ i], by linarith [hρ i]⟩, hlt⟩
      · rw [mem_preimage, hH0 i _ (hIcc i _ hlt)]
        exact ⟨neg_neg_of_pos hκ, hκ⟩
      · have h0 : (0 : ℝ) ∈ Icc (-ρ i) (ρ i) := ⟨by linarith [hρ i], (hρ i).le⟩
        have hSp : S ((ch i).symm (0, 0)) = 0 := by
          rw [hsymm0]
          exact (Q.filled_subset (hmemQ 1 i i.2)).2
        exact mul_ne_zero (by linarith [ht.2] : (1 - t) ≠ 0) hl0
          (hinj i (hIcc i _ hlt) h0 (hS0.trans hSp.symm))

end Canon.Sutured

end
