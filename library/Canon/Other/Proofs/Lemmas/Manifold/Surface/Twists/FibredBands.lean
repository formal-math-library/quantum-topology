import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CornerLoops
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# Straight bands at a crossing

Of two curves which cross transversely in one point, either is the fibre of a band about the
other, and the two bands may be chosen to agree near the crossing with the coordinates exchanged.

## Main results

* `Canon.exists_isFibredBand`
* `Canon.exists_isFibredBand_swap`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

omit [IsManifold (𝓡 2) ∞ F] in
/-- A band whose fibre over zero follows a curve near the crossing is fibred by it when narrowed,
if the curve meets the core only there. -/
theorem exists_isFibredBand_of_band {e : ℝ × ℝ → F} {w : ℝ}
    {a b : SimpleClosedCurve (𝓡 2) F} (he : IsBandOn (EuclideanSpace ℝ (Fin 2)) e w)
    (hcore : ∀ x, e (x, 0) = b x) (hfib : ∀ s, |s| < w → e (0, s) = a s)
    (h1 : ∀ s t, a s = b t → ∃ m : ℤ, s = m) {U : Set F} (hU : IsOpen U) (hbU : b.range ⊆ U) :
    ∃ w' : ℝ, 0 < w' ∧ w' ≤ w ∧ IsFibredBand e a w' ∧ e '' strip w' ⊆ U := by
  obtain ⟨w₁, hw₁, hw₁w, hw₁'⟩ : ∃ w₁, 0 < w₁ ∧ w₁ ≤ w ∧ w₁ < 1 / 2 :=
    ⟨min w (1 / 4), lt_min he.pos (by norm_num), min_le_left _ _, by
      linarith [min_le_right w (1 / 4 : ℝ)]⟩
  set K := a.toFun '' Icc w₁ (1 - w₁)
  have hK : IsCompact K := isCompact_Icc.image a.contMDiff_toFun.continuous
  have hcoreK : ∀ x, e (x, 0) ∈ U ∩ Kᶜ := fun x => ⟨by rw [hcore]; exact hbU ⟨x, rfl⟩, by
    rintro ⟨s, ⟨hs₁, hs₂⟩, hs⟩
    rw [hcore] at hs
    obtain ⟨m, rfl⟩ := h1 s x hs
    have h0 : ((0 : ℤ) : ℝ) < m ∧ (m : ℝ) < ((1 : ℤ) : ℝ) := by
      push_cast
      constructor <;> linarith
    obtain ⟨h0, h1'⟩ := h0
    have : (0 : ℤ) < m ∧ m < 1 := ⟨by exact_mod_cast h0, by exact_mod_cast h1'⟩
    omega⟩
  obtain ⟨w₂, hw₂, hw₂w, hsub⟩ := (he.mono hw₁ hw₁w).exists_image_subset
    (hU.inter hK.isClosed.isOpen_compl) hcoreK
  have hw' : 0 < min w₂ (1 / 16) := lt_min hw₂ (by norm_num)
  have hle : min w₂ (1 / 16) ≤ w₂ := min_le_left _ _
  have hstrip : e '' strip (min w₂ (1 / 16)) ⊆ U ∩ Kᶜ :=
    (image_mono fun q hq => lt_of_lt_of_le hq hle).trans hsub
  refine ⟨_, hw', hle.trans (hw₂w.trans hw₁w), ⟨he.mono hw' (hle.trans (hw₂w.trans hw₁w)),
    by linarith [min_le_right w₂ (1 / 16 : ℝ)],
      fun s hs => hfib s (by linarith), fun s hs hmem => ?_⟩,
    hstrip.trans inter_subset_left⟩
  have hoff : ∀ u, |u| < w → min w₂ (1 / 16) ≤ |u| → e (0, u) ∉ e '' strip (min w₂ (1 / 16)) := by
    rintro u hu hu' ⟨q, hq, hqe⟩
    have hq' : |q.2| < min w₂ (1 / 16) := hq
    obtain ⟨h, -⟩ := he.injective_mod q (show |q.2| < w by linarith) (0, u) hu hqe
    rw [h] at hq'
    linarith
  rcases le_or_gt w₁ s with h | h
  · rcases le_or_gt s (1 - w₁) with h' | h'
    · exact (hstrip hmem).2 ⟨s, ⟨h, h'⟩, rfl⟩
    · have habs : |s - 1| < w := abs_lt.2 ⟨by linarith, by linarith [hs.2]⟩
      refine hoff (s - 1) habs ?_ ?_
      · rw [abs_of_neg (by linarith [hs.2])]
        linarith [hs.2]
      · rw [hfib _ habs, a.periodic.sub_eq]
        exact hmem
  · have habs : |s| < w := abs_lt.2 ⟨by linarith [hs.1], by linarith⟩
    refine hoff s habs (hs.1.trans (le_abs_self s)) ?_
    rw [hfib _ habs]
    exact hmem

/-- Of two curves which cross transversely at parameter zero and meet nowhere else, the one is
the fibre over zero of a band of the plane about the other. -/
theorem exists_isFibredBand (o : ManifoldOrientation (𝓡 2) F) {a b : SimpleClosedCurve (𝓡 2) F}
    (h0 : a 0 = b 0) (ht : a.IsTransverse b) (h1 : ∀ s t, a s = b t → ∃ m : ℤ, s = m) {U : Set F}
    (hU : IsOpen U) (hbU : b.range ⊆ U) :
    ∃ e : ℝ × ℝ → F, ∃ w : ℝ, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ e ∧ IsFibredBand e a w ∧
      (∀ x, e (x, 0) = b x) ∧ e '' strip w ⊆ U := by
  obtain ⟨e₀, he₀, hc₀⟩ := exists_annularBand o b
  obtain ⟨L, hL, hL0, hLev⟩ := (he₀.isBandOn (w := 1) one_pos).exists_lift (z := (0 : ℝ))
    (mk_zero_mem_strip one_pos 0) a.contMDiff_toFun (by rw [hc₀, h0])
  -- the lift crosses the axis
  set L' := deriv L 0
  have hLd : HasDerivAt L L' 0 := (hL.differentiableAt (by simp)).hasDerivAt
  have hη : L'.2 ≠ 0 := by
    intro hη
    set D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e₀ (0, 0)
    have hva : a.velocity 0 = D L' := by
      have hev : a.toFun =ᶠ[𝓝 0] e₀ ∘ L := hLev.mono fun u hu => hu.2.symm
      rw [SimpleClosedCurve.velocity, hev.mfderiv_eq, mfderiv_comp (0 : ℝ)
        (he₀.contMDiff.mdifferentiableAt (by simp)) hLd.differentiableAt.mdifferentiableAt,
        mfderiv_eq_fderiv, hLd.hasFDerivAt.fderiv]
      change mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e₀ (L 0) ((1 : ℝ) • L') = D L'
      rw [one_smul, hL0]
      rfl
    have hvb : b.velocity 0 = D (1, 0) := by
      have hd : HasDerivAt (fun u : ℝ => ((u, 0) : ℝ × ℝ)) (1, 0) 0 :=
        (hasDerivAt_id' 0).prodMk (hasDerivAt_const _ _)
      rw [SimpleClosedCurve.velocity, show b.toFun = e₀ ∘ fun u : ℝ => (u, 0) from
          funext fun u => (hc₀ u).symm,
        mfderiv_comp (0 : ℝ) (he₀.contMDiff.mdifferentiableAt (by simp))
          hd.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv]
      change D ((1 : ℝ) • (1, 0)) = _
      rw [one_smul]
    have hspan := ht 0 0 h0
    rw [hva, hvb, ← image_pair, ← ContinuousLinearMap.coe_coe, Submodule.span_image] at hspan
    have hD : Bijective D := he₀.bijective_mfderiv _
    have hle : Submodule.span ℝ {L', ((1 : ℝ), (0 : ℝ))} ≤ LinearMap.ker (LinearMap.snd ℝ ℝ ℝ) :=
      Submodule.span_le.2 fun v hv => by rcases hv with rfl | rfl <;> simp [hη]
    obtain ⟨v, hv, hvz⟩ : D (0, 1) ∈ Submodule.map (D : ℝ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
        (Submodule.span ℝ {L', ((1 : ℝ), (0 : ℝ))}) := by
      rw [hspan]; trivial
    have := hle hv
    simp [hD.1 hvz] at this
  -- the lift, cut off away from the crossing
  obtain ⟨δ, hδ, hδL⟩ := Metric.eventually_nhds_iff.1 hLev
  let χ : ContDiffBump (0 : ℝ) := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  set M : ℝ → ℝ × ℝ := fun s => χ s • L s with hM
  have hMs : ContDiff ℝ ∞ M := contDiff_iff_contDiffAt.2 fun s => by
    rcases lt_or_ge |s| δ with h | h
    · exact (χ.contDiff.contDiffAt).smul (hδL (by simpa [Real.dist_eq] using h)).1
    · refine (contDiffAt_const (c := (0 : ℝ × ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [continuous_abs.continuousAt.eventually
        (lt_mem_nhds (show δ / 2 < |s| by linarith))] with u hu
      simp [hM, χ.zero_of_le_dist (show δ / 2 ≤ dist u 0 by simpa [Real.dist_eq] using hu.le)]
  have hM_eq : ∀ s, |s| ≤ δ / 4 → M s = L s := fun s hs => by
    simp [hM, χ.one_of_mem_closedBall (show s ∈ Metric.closedBall (0 : ℝ) (δ / 4) by
      simpa [Real.dist_eq] using hs)]
  have hM0 : M 0 = (0, 0) := by rw [hM_eq 0 (by simp; positivity), hL0]
  set h : ℝ × ℝ → ℝ × ℝ := fun q => (q.1 + (M q.2).1, (M q.2).2) with hh
  have hhs : ContDiff ℝ ∞ h :=
    (contDiff_fst.add (contDiff_fst.comp (hMs.comp contDiff_snd))).prodMk
      (contDiff_snd.comp (hMs.comp contDiff_snd))
  set e := e₀ ∘ h with he
  have hes : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ e := he₀.contMDiff.comp hhs.contMDiff
  have hcore : ∀ x, e (x, 0) = b x := fun x => by simp [he, hh, hM0, hc₀]
  have hbij : ∀ x : ℝ, Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (x, 0)) := fun x => by
    have hMd : HasDerivAt M L' (((x, 0) : ℝ × ℝ)).2 := by
      refine hLd.congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < δ / 4 by positivity)] with u hu
      exact hM_eq u (by simpa [Real.dist_eq] using (Metric.mem_ball.1 hu).le)
    have hMc := hMd.hasFDerivAt.comp ((x, 0) : ℝ × ℝ) hasFDerivAt_snd
    have hd : HasFDerivAt h
        (((ContinuousLinearMap.fst ℝ ℝ ℝ) + (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          ((ContinuousLinearMap.toSpanSingleton ℝ L').comp (ContinuousLinearMap.snd ℝ ℝ ℝ))).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          ((ContinuousLinearMap.toSpanSingleton ℝ L').comp (ContinuousLinearMap.snd ℝ ℝ ℝ))))
        ((x, 0) : ℝ × ℝ) :=
      (hasFDerivAt_fst.add
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp ((x, 0) : ℝ × ℝ) hMc)).prodMk
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp ((x, 0) : ℝ × ℝ) hMc)
    rw [he, mfderiv_comp (I' := 𝓘(ℝ, ℝ × ℝ)) ((x, 0) : ℝ × ℝ)
      (he₀.contMDiff.mdifferentiableAt (by simp)) hd.differentiableAt.mdifferentiableAt,
      mfderiv_eq_fderiv, hd.fderiv]
    refine (he₀.bijective_mfderiv _).comp ?_
    set A : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ) + (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.toSpanSingleton ℝ L').comp (ContinuousLinearMap.snd ℝ ℝ ℝ))).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.toSpanSingleton ℝ L').comp (ContinuousLinearMap.snd ℝ ℝ ℝ))) with hA
    have happ : ∀ v : ℝ × ℝ, A v = (v.1 + v.2 * L'.1, v.2 * L'.2) := fun v => by simp [hA]
    change Bijective A
    refine ⟨fun u v huv => ?_, fun v => ⟨(v.1 - v.2 / L'.2 * L'.1, v.2 / L'.2), ?_⟩⟩
    · rw [happ, happ, Prod.mk.injEq] at huv
      obtain ⟨e₁, e₂⟩ := huv
      have h₂ := mul_right_cancel₀ hη e₂
      rw [h₂] at e₁
      exact Prod.ext (by linarith) h₂
    · rw [happ]
      ext <;> simp [div_mul_cancel₀ _ hη]
  obtain ⟨w₁, hw₁, hw₁δ, hband⟩ := exists_isBandOn_of_core (e := e) (w₀ := δ / 4) (by positivity)
    (fun x s => by
      change e₀ (x + 1 + (M s).1, (M s).2) = e₀ (x + (M s).1, (M s).2)
      rw [add_right_comm, he₀.periodic])
    (fun q _ => hes q) (fun x y hxy => b.injective_mod x y (by rwa [hcore, hcore] at hxy))
    hbij
  obtain ⟨w, hw, -, hfib, hsub⟩ := exists_isFibredBand_of_band hband hcore
    (fun s hs => by
      have hs' : |s| ≤ δ / 4 := hs.le.trans hw₁δ
      change e₀ (0 + (M s).1, (M s).2) = a s
      rw [hM_eq s hs', zero_add]
      exact (hδL (show dist s 0 < δ by simp; linarith)).2) h1 hU hbU
  exact ⟨e, w, hes, hfib, hcore, hsub⟩

/-- The curve across a fibred band has a fibred band of its own, which agrees with the first near
the crossing with the coordinates exchanged. -/
theorem exists_isFibredBand_swap (o : ManifoldOrientation (𝓡 2) F)
    {a b : SimpleClosedCurve (𝓡 2) F} {e : ℝ × ℝ → F} {w : ℝ}
    (hes : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ e) (hb : IsFibredBand e a w)
    (hcore : ∀ x, e (x, 0) = b x) (h1 : ∀ s t, b s = a t → ∃ m : ℤ, s = m) {U : Set F}
    (hU : IsOpen U) (haU : a.range ⊆ U) :
    ∃ e' : ℝ × ℝ → F, ∃ w' δ : ℝ, 0 < δ ∧ IsFibredBand e' b w' ∧ (∀ x, e' (x, 0) = a x) ∧
      e' '' strip w' ⊆ U ∧ ∀ x y, |x| < δ → |y| < δ → e' (x, y) = e (y, x) := by
  obtain ⟨e₀, he₀, hc₀⟩ := exists_annularBand o a
  set g : ℝ × ℝ → F := fun q => e (q.2, q.1) with hg
  have hgs : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g :=
    hes.comp (contDiff_snd.prodMk contDiff_fst).contMDiff
  obtain ⟨L, hL, hL0, hLev⟩ := (he₀.isBandOn (w := 1) one_pos).exists_lift (z := (0 : ℝ × ℝ))
    (mk_zero_mem_strip one_pos 0) hgs (by
      rw [hc₀]
      exact (hb.fibre 0 (by simpa using hb.band.pos)).symm)
  -- on the axis the lift is the identity
  have haxis : ∀ᶠ x : ℝ in 𝓝 0, L (x, 0) = (x, 0) := by
    have hx : Tendsto (fun x : ℝ => ((x, 0) : ℝ × ℝ)) (𝓝 0) (𝓝 0) :=
      (continuous_id.prodMk continuous_const).tendsto' _ _ rfl
    have hnear : ∀ᶠ x : ℝ in 𝓝 0, L (x, 0) ∈ strip (1 : ℝ) ∩ {q : ℝ × ℝ | |q.1 - 0| < 1 / 2} :=
      hx.eventually (hL.continuousAt.eventually (((isOpen_strip 1).inter
        (isOpen_lt ((continuous_fst.sub continuous_const).abs) continuous_const)).mem_nhds
          ⟨by rw [hL0]; exact mk_zero_mem_strip one_pos 0, by simp [hL0]⟩))
    filter_upwards [hx.eventually hLev, hnear, Metric.ball_mem_nhds (0 : ℝ) hb.band.pos,
      Metric.ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < 1 / 2 by norm_num)] with x hx₁ hx₂ hx₃ hx₄
    refine (he₀.isBandOn one_pos).injOn_window 0 hx₂
      ⟨mk_zero_mem_strip one_pos x, by simpa [Real.dist_eq] using hx₄⟩ ?_
    rw [hx₁.2, hc₀]
    exact hb.fibre x (by simpa [Real.dist_eq] using hx₃)
  set D := fderiv ℝ L 0
  set c := (D (0, 1)).2
  have hD : HasFDerivAt L D 0 := (hL.differentiableAt (by simp)).hasFDerivAt
  have hD1 : D (1, 0) = (1, 0) := by
    have h₁ : HasDerivAt (fun x : ℝ => L (x, 0)) (D (1, 0)) 0 :=
      hD.comp_hasDerivAt (0 : ℝ) (f := fun x : ℝ => ((x, 0) : ℝ × ℝ))
        ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const _ _))
    have h₂ : HasDerivAt (fun x : ℝ => L (x, 0)) (1, 0) 0 :=
      ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const _ _)).congr_of_eventuallyEq
        haxis
    exact h₁.unique h₂
  have hc : c ≠ 0 := by
    have hinj : Injective D := by
      have hgb : Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g 0) := by
        have hd : HasFDerivAt (fun q : ℝ × ℝ => ((q.2, q.1) : ℝ × ℝ))
            ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)) (0 : ℝ × ℝ) :=
          hasFDerivAt_snd.prodMk hasFDerivAt_fst
        rw [hg, show (fun q : ℝ × ℝ => e (q.2, q.1)) = e ∘ fun q : ℝ × ℝ => (q.2, q.1) from rfl,
          mfderiv_comp (I' := 𝓘(ℝ, ℝ × ℝ)) (0 : ℝ × ℝ) (hes.mdifferentiableAt (by simp))
            hd.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hd.fderiv]
        exact (hb.band.bijective_mfderiv _ (mk_zero_mem_strip hb.band.pos 0)).comp
          ⟨fun u v h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1,
            fun v => ⟨(v.2, v.1), rfl⟩⟩
      have hev : g =ᶠ[𝓝 0] e₀ ∘ L := hLev.mono fun q hq => hq.2.symm
      rw [hev.mfderiv_eq, mfderiv_comp (I' := 𝓘(ℝ, ℝ × ℝ)) (0 : ℝ × ℝ)
        (he₀.contMDiff.mdifferentiableAt (by simp)) hD.differentiableAt.mdifferentiableAt,
        mfderiv_eq_fderiv, hD.fderiv] at hgb
      exact fun u v h => hgb.1 (congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e₀ (L 0)) h)
    intro hc
    have : D (0, 1) = D ((D (0, 1)).1, 0) := by
      rw [show (((D (0, 1)).1, 0) : ℝ × ℝ) = (D (0, 1)).1 • (1, 0) by simp, map_smul, hD1]
      ext
      · simp
      · simpa using hc
    exact one_ne_zero (α := ℝ) (congrArg Prod.snd (hinj this))
  -- a window about the crossing
  have hslope : ∀ᶠ q : ℝ × ℝ in 𝓝 0, |(fderiv ℝ L q (0, 1)).2 - c| < |c| := by
    have hcont : ContinuousAt (fun q => (fderiv ℝ L q (0, 1)).2) (0 : ℝ × ℝ) :=
      (((hL.fderiv_right (m := ∞) (by simp)).continuousAt).clm_apply continuousAt_const).snd
    exact ((hcont.sub continuousAt_const).abs).eventually (gt_mem_nhds (by simpa [c, D] using hc))
  obtain ⟨δ₁, hδ₁, hδ₁L⟩ := Metric.eventually_nhds_iff.1 (hLev.and hslope)
  obtain ⟨δ₂, hδ₂, hδ₂L⟩ := Metric.eventually_nhds_iff.1 haxis
  obtain ⟨ρ, hρ, hρ₁, hρ₂, hρ₃⟩ : ∃ ρ, 0 < ρ ∧ ρ < δ₁ ∧ ρ < δ₂ ∧ ρ < 1 / 4 := by
    have hmin : 0 < min (min δ₁ δ₂) (1 / 4 : ℝ) := lt_min (lt_min hδ₁ hδ₂) (by norm_num)
    exact ⟨min (min δ₁ δ₂) (1 / 4) / 2, half_pos hmin,
      (half_lt_self hmin).trans_le ((min_le_left _ _).trans (min_le_left _ _)),
      (half_lt_self hmin).trans_le ((min_le_left _ _).trans (min_le_right _ _)),
      (half_lt_self hmin).trans_le (min_le_right _ _)⟩
  have hLat : ∀ x y : ℝ, |x| < δ₁ → |y| < ρ → ContDiffAt ℝ ∞ L (x, y) ∧ e₀ (L (x, y)) = g (x, y) ∧
      |(fderiv ℝ L (x, y) (0, 1)).2 - c| < |c| := fun x y hx hy => by
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hδ₁L (show dist ((x, y) : ℝ × ℝ) 0 < δ₁ by
      simp only [Prod.dist_eq, Real.dist_eq, Prod.fst_zero, Prod.snd_zero, sub_zero]
      exact max_lt hx (hy.trans hρ₁))
    exact ⟨h₁, h₂, h₃⟩
  let χ : ContDiffBump (0 : ℝ) := ⟨ρ / 2, ρ, by positivity, by linarith⟩
  have hχ : ∀ x, ρ ≤ |x| → χ x = 0 := fun x hx =>
    χ.zero_of_le_dist (by simpa [Real.dist_eq] using hx)
  set d : ℝ × ℝ → ℝ × ℝ := fun q => χ q.1 • (L q - (q.1, c * q.2)) with hd
  have hlin : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((q.1, c * q.2) : ℝ × ℝ) :=
    contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)
  have hds : ∀ x y : ℝ, |y| < ρ → ContDiffAt ℝ ∞ d (x, y) := fun x y hy => by
    rcases lt_or_ge |x| δ₁ with hx | hx
    · exact ((χ.contDiff.comp contDiff_fst).contDiffAt).smul
        ((hLat x y hx hy).1.sub hlin.contDiffAt)
    · refine (contDiffAt_const (c := (0 : ℝ × ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(continuous_abs.comp continuous_fst).continuousAt.eventually
        (lt_mem_nhds (show ρ < |((x, y) : ℝ × ℝ).1| by change ρ < |x|; linarith))] with q hq
      simp [hd, hχ q.1 hq.le]
  have hd0 : ∀ x, d (x, 0) = 0 := fun x => by
    rcases lt_or_ge |x| δ₂ with hx | hx
    · simp [hd, hδ₂L (show dist x 0 < δ₂ by simpa [Real.dist_eq] using hx)]
    · simp [hd, hχ x (by linarith)]
  set h : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, c * q.2) + d (q.1 - round q.1, q.2) with hh
  -- near every point the reduction of the first variable is a shift
  have hloc : ∀ x₀ y₀ : ℝ, ∀ᶠ q in 𝓝 ((x₀, y₀) : ℝ × ℝ),
      h q = (q.1, c * q.2) + d (q.1 - round x₀, q.2) := fun x₀ y₀ => by
    filter_upwards [((continuous_fst.sub (continuous_const (y := x₀))).abs.tendsto'
      ((x₀, y₀) : ℝ × ℝ) 0 (by simp)).eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))]
        with q hq
    rcases eq_or_ne (round q.1) (round x₀) with heq | hne
    · simp [hh, heq]
    have hq' : |q.1 - x₀| < 1 / 4 := hq
    obtain ⟨a₁, a₂⟩ := abs_lt.1 hq'
    obtain ⟨b₁, b₂⟩ := abs_le.1 (abs_sub_round x₀)
    obtain ⟨c₁, c₂⟩ := abs_le.1 (abs_sub_round q.1)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : (round q.1 : ℝ) + 1 ≤ round x₀ := by exact_mod_cast Int.add_one_le_iff.2 hlt
      rw [hh]
      simp [hd, hχ _ (show ρ ≤ |q.1 - round q.1| by rw [abs_of_nonneg (by linarith)]; linarith),
        hχ _ (show ρ ≤ |q.1 - round x₀| by rw [abs_of_nonpos (by linarith)]; linarith)]
    · have : (round x₀ : ℝ) + 1 ≤ round q.1 := by exact_mod_cast Int.add_one_le_iff.2 hlt
      rw [hh]
      simp [hd, hχ _ (show ρ ≤ |q.1 - round q.1| by rw [abs_of_nonpos (by linarith)]; linarith),
        hχ _ (show ρ ≤ |q.1 - round x₀| by rw [abs_of_nonneg (by linarith)]; linarith)]
  set e' := e₀ ∘ h with he'
  have hhcore : ∀ x : ℝ, h (x, 0) = (x, 0) := fun x => by simp [hh, hd0]
  have hcore' : ∀ x, e' (x, 0) = a x := fun x => by simp [he', hhcore, hc₀]
  have hhd : ∀ x y : ℝ, |y| < ρ → ContDiffAt ℝ ∞ h (x, y) := fun x y hy => by
    refine (hlin.contDiffAt.add ?_).congr_of_eventuallyEq (hloc x y)
    exact (hds (x - round x) y hy).comp ((x, y) : ℝ × ℝ)
      (f := fun q : ℝ × ℝ => ((q.1 - round x, q.2) : ℝ × ℝ))
      ((contDiffAt_fst.sub contDiffAt_const).prodMk contDiffAt_snd)
  have hbij : ∀ x : ℝ, Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e' (x, 0)) := fun x => by
    -- the differential along the core
    have hhd0 := (hhd x 0 (by simpa using hρ)).differentiableAt (by simp)
    set A := fderiv ℝ h (x, 0)
    have hA1 : A (1, 0) = (1, 0) := by
      have h₁ : HasDerivAt (fun u : ℝ => h (u, 0)) (A (1, 0)) x :=
        hhd0.hasFDerivAt.comp_hasDerivAt x (f := fun u : ℝ => ((u, 0) : ℝ × ℝ))
          ((hasDerivAt_id' x).prodMk (hasDerivAt_const _ _))
      have h₂ : HasDerivAt (fun u : ℝ => h (u, 0)) (1, 0) x :=
        ((hasDerivAt_id' x).prodMk (hasDerivAt_const _ _)).congr_of_eventuallyEq
          (.of_forall hhcore)
      exact h₁.unique h₂
    have hA2 : (A (0, 1)).2 ≠ 0 := by
      set m : ℝ := ((round x : ℤ) : ℝ)
      have h₁ : HasDerivAt (fun y : ℝ => h (x, y)) (A (0, 1)) 0 :=
        hhd0.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := fun y : ℝ => ((x, y) : ℝ × ℝ))
          ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' (0 : ℝ)))
      have heq : (fun y : ℝ => h (x, y)) =ᶠ[𝓝 0] fun y => (x, c * y) + d (x - m, y) :=
        ((continuous_const.prodMk continuous_id).tendsto (0 : ℝ)).eventually (hloc x 0)
      have hl : HasDerivAt (fun y : ℝ => ((x, c * y) : ℝ × ℝ)) (0, c) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) x).prodMk ((hasDerivAt_id' (0 : ℝ)).const_mul c)
      rcases lt_or_ge |x - m| δ₁ with hx | hx
      · obtain ⟨hLs, -, hs⟩ := hLat (x - m) 0 hx (by simpa using hρ)
        have hL' : HasDerivAt (fun y : ℝ => L (x - m, y)) (fderiv ℝ L (x - m, 0) (0, 1)) 0 :=
          (hLs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
            (f := fun y : ℝ => ((x - m, y) : ℝ × ℝ))
            ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' (0 : ℝ)))
        have hl' : HasDerivAt (fun y : ℝ => ((x - m, c * y) : ℝ × ℝ)) (0, c) 0 := by
          simpa using (hasDerivAt_const (0 : ℝ) (x - m)).prodMk
            ((hasDerivAt_id' (0 : ℝ)).const_mul c)
        have h₂ : HasDerivAt (fun y : ℝ => h (x, y))
            ((0, c) + χ (x - m) • (fderiv ℝ L (x - m, 0) (0, 1) - (0, c))) 0 :=
          (hl.add ((hL'.sub hl').const_smul (χ (x - m)))).congr_of_eventuallyEq heq
        rw [h₁.unique h₂]
        intro hz
        simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul] at hz
        have h0 := χ.nonneg (x := x - m)
        have h1 := χ.le_one (x := x - m)
        set v := (fderiv ℝ L (x - m, 0) (0, 1)).2 - c with hv
        have : |c| ≤ |v| := by
          rw [show c = -(χ (x - m) * v) by linarith, abs_neg, abs_mul, abs_of_nonneg h0]
          exact mul_le_of_le_one_left (abs_nonneg _) h1
        linarith
      · have h₂ : HasDerivAt (fun y : ℝ => h (x, y)) (0, c) 0 := by
          refine hl.congr_of_eventuallyEq (heq.trans (.of_forall fun y => ?_))
          simp [hd, hχ (x - m) (by linarith)]
        rw [h₁.unique h₂]
        exact hc
    rw [he', mfderiv_comp (I' := 𝓘(ℝ, ℝ × ℝ)) ((x, 0) : ℝ × ℝ)
      (he₀.contMDiff.mdifferentiableAt (by simp)) hhd0.mdifferentiableAt, mfderiv_eq_fderiv]
    refine (he₀.bijective_mfderiv _).comp ?_
    have happ : ∀ v : ℝ × ℝ, A v = (v.1 + v.2 * (A (0, 1)).1, v.2 * (A (0, 1)).2) := fun v => by
      conv_lhs => rw [show v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • (0, 1) by ext <;> simp]
      rw [map_add, map_smul, map_smul, hA1]
      ext <;> simp
    change Bijective A
    refine ⟨fun u v huv => ?_, fun v => ⟨(v.1 - v.2 / (A (0, 1)).2 * (A (0, 1)).1,
      v.2 / (A (0, 1)).2), ?_⟩⟩
    · rw [happ u, happ v, Prod.mk.injEq] at huv
      obtain ⟨e₁, e₂⟩ := huv
      have h₂ := mul_right_cancel₀ hA2 e₂
      rw [h₂] at e₁
      exact Prod.ext (by linarith) h₂
    · rw [happ (_, _)]
      ext <;> simp [div_mul_cancel₀ _ hA2]
  obtain ⟨w₁, hw₁, hw₁ρ, hband⟩ := exists_isBandOn_of_core (e := e') (w₀ := ρ / 2) (by positivity)
    (fun x s => by
      simp only [he', comp_apply, hh, round_add_one]
      push_cast
      rw [show x + 1 - ((round x : ℝ) + 1) = x - round x by ring]
      rw [show ∀ z : ℝ × ℝ, ((x + 1, c * s) : ℝ × ℝ) + z = (x + z.1 + 1, c * s + z.2) from
        fun z => by ext <;> simp; ring, he₀.periodic]
      congr 1)
    (fun q hq => he₀.contMDiff.contMDiffAt.comp q (hhd q.1 q.2 (by
      have : |q.2| < ρ / 2 := hq
      linarith)).contMDiffAt)
    (fun x y hxy => a.injective_mod x y (by rwa [hcore', hcore'] at hxy)) hbij
  have hswap : ∀ x y, |x| < ρ / 2 → |y| < ρ / 2 → e' (x, y) = e (y, x) := fun x y hx hy => by
    have hr : round x = 0 := round_eq_zero_iff.2 ⟨by linarith [(abs_lt.1 hx).1], by
      linarith [(abs_lt.1 hx).2]⟩
    have h1' : χ x = 1 := χ.one_of_mem_closedBall (by simpa [Real.dist_eq] using hx.le)
    simp only [he', comp_apply, hh, hr, Int.cast_zero, sub_zero, hd, h1', one_smul,
      add_sub_cancel]
    exact (hLat x y (by linarith) (by linarith)).2.1
  obtain ⟨w', hw', -, hfib, hsub⟩ := exists_isFibredBand_of_band hband hcore'
    (fun s hs => by
      rw [hswap 0 s (by simpa using half_pos hρ) (hs.trans_le hw₁ρ)]
      exact hcore s) h1 hU haU
  exact ⟨e', w', ρ / 2, half_pos hρ, hfib, hcore', hsub, hswap⟩

end Canon
