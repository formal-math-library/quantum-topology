import Canon.Other.Proofs.Lemmas.Knot.PrimeSummand.Box
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.BandChart
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.RimChart
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.TubeMove
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.AnnulusMotion
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Meridian charts

A circle in the edge of a regular side that bounds a singular disc in the side is the rim of a
meridian disc: there is a chart in whose coordinates the disc is the round disc at height zero and
the side is, near it, the solid cylinder.

## Main results

* `Canon.Chartwise.exists_straightened_chart`: straightening a chart round a disc;
* `Canon.Chartwise.exists_meridianChart`: the meridian chart of a null circle;
* `Canon.Chartwise.exists_meridianChart_of_isCompact_zeros`: the same when only the zero set is
  compact.
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff Real

namespace Canon.Chartwise

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- A function positive inside the unit circle and zero on it without critical points there is
negative just outside. -/
private lemma eventually_neg_outside {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hin : ∀ z, ‖z‖ < 1 → 0 < f z) (h0 : ∀ z, ‖z‖ = 1 → f z = 0)
    (hne : ∀ z, ‖z‖ = 1 → fderiv ℝ f z ≠ 0) {z : ℂ} (hz : ‖z‖ = 1) :
    ∀ᶠ v in 𝓝 z, 1 < ‖v‖ → f v < 0 := by
  have hd := fun x => (hf.differentiable (by simp) x).hasFDerivAt
  have hrad : fderiv ℝ f z z < 0 := by
    have hmin : IsMinOn f (closedBall 0 1) z := isMinOn_iff.2 fun x hx => by
      rw [h0 z hz]
      rcases (mem_closedBall_zero_iff.1 hx).lt_or_eq with h | h
      · exact (hin x h).le
      · exact (h0 x h).ge
    have hle := hmin.localize.hasFDerivWithinAt_nonneg (hd z).hasFDerivWithinAt
      (sub_mem_posTangentConeAt_of_segment_subset ((convex_closedBall (0 : ℂ) 1).segment_subset
        (mem_closedBall_zero_iff.2 hz.le) (mem_closedBall_self zero_le_one)))
    rw [zero_sub, map_neg, le_neg, neg_zero] at hle
    refine hle.lt_of_ne fun hr => hne z hz ?_
    have hperp : fderiv ℝ f z (z * Complex.I) = 0 := by
      have h1 : HasDerivAt (fun s => z * circleMap 0 1 s) (z * Complex.I) 0 := by
        simpa [circleMap] using (hasDerivAt_circleMap (0 : ℂ) 1 0).const_mul z
      have h2 : HasDerivAt (fun s => f (z * circleMap 0 1 s)) (fderiv ℝ f z (z * Complex.I)) 0 :=
        (hd z).comp_hasDerivAt_of_eq 0 h1 (by simp [circleMap])
      have h3 : (fun s => f (z * circleMap 0 1 s)) = fun _ => (0 : ℝ) :=
        funext fun s => h0 _ (by simp [hz])
      rw [h3] at h2
      exact h2.unique (hasDerivAt_const _ _)
    ext v
    have hv : v = (v / z).re • z + (v / z).im • (z * Complex.I) := by
      have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (by rw [hz]; exact one_ne_zero)
      calc v = v / z * z := (div_mul_cancel₀ v hz0).symm
        _ = ((v / z).re + (v / z).im * Complex.I) * z := by rw [Complex.re_add_im]
        _ = _ := by simp only [Complex.real_smul]; ring
    rw [hv, map_add, map_smul, map_smul, hr, hperp, smul_zero, smul_zero, add_zero,
      _root_.zero_apply]
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (((hf.continuous_fderiv (by simp)).clm_apply continuous_id).tendsto z |>.eventually_lt_const
      hrad)
  have hproj : ∀ᶠ v in 𝓝 z, ‖v‖⁻¹ • v ∈ ball z η := by
    refine ((continuous_norm.continuousAt.inv₀ (by simp [hz])).smul continuousAt_id).eventually_mem
      (isOpen_ball.mem_nhds ?_)
    simp [hz, hη]
  filter_upwards [hproj, ball_mem_nhds z hη] with v hu hv h1v
  set u := ‖v‖⁻¹ • v
  have hv0 : 0 < ‖v‖ := zero_lt_one.trans h1v
  have hu1 : ‖u‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv0.ne']
  have hray : ∀ s ∈ Icc 1 ‖v‖, s • u ∈ ball z η := fun s hs => by
    refine (convex_ball z η).segment_subset hu hv
      ⟨(‖v‖ - s) / (‖v‖ - 1), (s - 1) / (‖v‖ - 1), ?_, ?_, ?_, ?_⟩
    · exact div_nonneg (by linarith [hs.2]) (by linarith)
    · exact div_nonneg (by linarith [hs.1]) (by linarith)
    · rw [← add_div, div_eq_one_iff_eq (by linarith)]; ring
    · have hvu : ((s - 1) / (‖v‖ - 1)) • v = ((s - 1) / (‖v‖ - 1) * ‖v‖) • u := by
        rw [mul_smul, show ‖v‖ • u = v from smul_inv_smul₀ hv0.ne' v]
      rw [hvu, ← add_smul]
      congr 1
      rw [div_mul_eq_mul_div, ← add_div, div_eq_iff (by linarith)]
      ring
  have hanti : StrictAntiOn (fun s : ℝ => f (s • u)) (Icc 1 ‖v‖) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (hf.continuous.comp (continuous_id.smul continuous_const)).continuousOn fun s hs => ?_
    rw [interior_Icc] at hs
    have hs0 : 0 < s := zero_lt_one.trans hs.1
    have h2 : HasDerivAt (fun s : ℝ => f (s • u)) (fderiv ℝ f (s • u) u) s := by
      have h := (hd _).comp_hasDerivAt s ((hasDerivAt_id' s).smul_const u)
      rw [one_smul] at h
      exact h
    rw [h2.deriv]
    have h3 := hball _ (hray s (Ioo_subset_Icc_self hs))
    rw [id_eq, map_smul, smul_eq_mul] at h3
    exact (pos_iff_neg_of_mul_neg h3).1 hs0
  have := hanti (left_mem_Icc.2 h1v.le) (right_mem_Icc.2 h1v.le) h1v
  simp only [one_smul] at this
  rwa [h0 u hu1, show ‖v‖ • u = v from smul_inv_smul₀ hv0.ne' v] at this

/-- A continuous function without zeros on a preconnected set is positive on it if somewhere. -/
private lemma pos_of_isPreconnected {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsPreconnected s) {f : X → ℝ} (hf : ContinuousOn f s) (h0 : ∀ x ∈ s, f x ≠ 0) {x y : X}
    (hx : x ∈ s) (hy : y ∈ s) (hxp : 0 < f x) : 0 < f y := by
  by_contra hle
  obtain ⟨w, hw, hw0⟩ := hs.intermediate_value hy hx hf ⟨not_lt.1 hle, hxp.le⟩
  exact h0 w hw hw0

/-- A continuous function on a box that vanishes exactly on the vertical cylinder, is positive at
the centre and negative just outside the rim is positive exactly inside the cylinder. -/
private lemma pos_iff_norm_lt_one {κ : ℝ} (hκ : 0 < κ) {g : ℂ × ℝ → ℝ}
    (hg : ContinuousOn g (ball 0 (1 + κ) ×ˢ Ioo (-5) 5))
    (hg0 : ∀ p ∈ ball (0 : ℂ) (1 + κ) ×ˢ Ioo (-5 : ℝ) 5, (g p = 0 ↔ ‖p.1‖ = 1))
    (hpos : 0 < g (0, 0)) (hneg : ∀ u : ℂ, ‖u‖ = 1 → ∀ᶠ a in 𝓝[>] (1 : ℝ), g (a • u, 0) < 0) :
    ∀ p ∈ ball (0 : ℂ) (1 + κ) ×ˢ Ioo (-5 : ℝ) 5, (0 < g p ↔ ‖p.1‖ < 1) := by
  rintro ⟨w, t⟩ ⟨hw, ht⟩
  rw [mem_ball_zero_iff] at hw
  rcases lt_trichotomy ‖w‖ 1 with hlt | heq | hgt
  · have hs : ball (0 : ℂ) 1 ×ˢ Ioo (-5 : ℝ) 5 ⊆ ball 0 (1 + κ) ×ˢ Ioo (-5) 5 :=
      prod_mono (ball_subset_ball (by linarith)) subset_rfl
    refine iff_of_true (pos_of_isPreconnected
      ((convex_ball (0 : ℂ) 1).prod (convex_Ioo (-5 : ℝ) 5)).isPreconnected (hg.mono hs)
      (fun q hq h0 => ((hg0 q (hs hq)).1 h0).not_lt (mem_ball_zero_iff.1 hq.1))
      (x := (0, 0)) ⟨mem_ball_self one_pos, by norm_num⟩ ⟨mem_ball_zero_iff.2 hlt, ht⟩ hpos) hlt
  · exact iff_of_false ((hg0 _ ⟨mem_ball_zero_iff.2 hw, ht⟩).2 heq).not_gt heq.not_lt
  · refine iff_of_false (fun hp => ?_) hgt.not_gt
    set u : ℂ := ‖w‖⁻¹ • w
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith)]
    set s : Set (ℂ × ℝ) :=
      (fun q : ℝ × ℝ => (q.1 • u, q.2)) '' (Ioo 1 (1 + κ) ×ˢ Ioo (-5) 5)
    have hmem : ∀ q ∈ s, q ∈ ball (0 : ℂ) (1 + κ) ×ˢ Ioo (-5 : ℝ) 5 ∧ 1 < ‖q.1‖ := by
      rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      have hna : ‖a • u‖ = a := by
        rw [norm_smul, hu, mul_one, Real.norm_of_nonneg (by linarith [ha.1])]
      exact ⟨⟨mem_ball_zero_iff.2 (hna.symm ▸ ha.2), hb⟩, hna.symm ▸ ha.1⟩
    have hs : IsPreconnected s :=
      (((convex_Ioo _ _).prod (convex_Ioo _ _)).isPreconnected).image _ (by fun_prop)
    have hps : (w, t) ∈ s := ⟨(‖w‖, t), ⟨⟨hgt, hw⟩, ht⟩,
      Prod.ext (smul_inv_smul₀ (by linarith : ‖w‖ ≠ 0) w) rfl⟩
    obtain ⟨a, han, ha⟩ :=
      ((hneg u hu).and (Ioo_mem_nhdsGT (show (1 : ℝ) < 1 + κ by linarith))).exists
    exact han.not_gt (pos_of_isPreconnected hs (hg.mono fun q hq => (hmem q hq).1)
      (fun q hq h0 => (hmem q hq).2.ne' ((hg0 q (hmem q hq).1).1 h0)) hps
      ⟨(a, 0), ⟨ha, by norm_num⟩, rfl⟩ hp)

/-- A chart about a round disc in which a function is positive on the open disc and zero, with
non-zero differential along the plane, on its rim can be straightened so that the function is
positive exactly inside the vertical cylinder, the disc and its rim staying in place. -/
theorem exists_straightened_chart {h : N → ℝ} (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    {e : OpenPartialHomeomorph (ℂ × ℝ) N} (he : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e e.source)
    (he' : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ e.symm e.target)
    (hsrc : closedBall 0 1 ×ˢ {0} ⊆ e.source) (hin : ∀ z, ‖z‖ < 1 → 0 < h (e (z, 0)))
    (h0 : ∀ z, ‖z‖ = 1 → h (e (z, 0)) = 0)
    (hne : ∀ z, ‖z‖ = 1 → fderiv ℝ (fun w => h (e (w, 0))) z ≠ 0) :
    ∃ e' : OpenPartialHomeomorph (ℂ × ℝ) N,
      ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e' e'.source ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ e'.symm e'.target ∧
      closedBall 0 1 ×ˢ {0} ⊆ e'.source ∧
      (∀ p ∈ e'.source, (0 < h (e' p) ↔ ‖p.1‖ < 1) ∧ (h (e' p) = 0 ↔ ‖p.1‖ = 1)) ∧
      (∀ p ∈ e'.source, e' p ∈ e.target ∧ ((e.symm (e' p)).2 = 0 ↔ p.2 = 0)) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, ∃ w ∈ closedBall (0 : ℂ) 1, e' (z, 0) = e (w, 0)) ∧
      (fun z => e' (z, 0)) '' sphere 0 1 = (fun z => e (z, 0)) '' sphere 0 1 := by
  -- a global function agreeing with `h ∘ e` near the disc
  obtain ⟨χ, hχ, hχ1, -, hχs⟩ := exists_contDiff_bump
    ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_singleton (x := (0 : ℝ)))) e.open_source hsrc
  let F : ℂ × ℝ → ℝ := fun p => χ p * h (e p)
  have hF : ContDiff ℝ ∞ F := contDiff_iff_contDiffAt.2 fun p => by
    by_cases hp : p ∈ tsupport χ
    · exact hχ.contDiffAt.mul (contMDiffAt_iff_contDiffAt.1 (hh.contMDiffAt.comp p
        (he.contMDiffAt (e.open_source.mem_nhds (hχs hp)))))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hp] with q hq
      simp [F, image_eq_zero_of_notMem_tsupport hq]
  set U : Set (ℂ × ℝ) := interior {p | χ p = 1} ∩ e.source
  have hUeq : ∀ p ∈ U, F p = h (e p) := fun p hp => by
    simp [F, (interior_subset hp.1 : p ∈ {q | χ q = 1}).out]
  have hDU : Alexander.planeDisc 1 ⊆ U := fun p hp =>
    ⟨mem_interior_iff_mem_nhds.2 (hχ1.filter_mono (nhds_le_nhdsSet hp)), hsrc hp⟩
  have hU : IsOpen U := isOpen_interior.inter e.open_source
  have hdisc : ∀ z : ℂ, ‖z‖ ≤ 1 → ((z, (0 : ℝ)) : ℂ × ℝ) ∈ U := fun z hz =>
    hDU ⟨mem_closedBall_zero_iff.2 hz, rfl⟩
  let f : ℂ → ℝ := fun z => F (z, 0)
  have hf : ContDiff ℝ ∞ f := hF.comp (contDiff_id.prodMk contDiff_const)
  have hfin : ∀ z, ‖z‖ < 1 → 0 < f z := fun z hz =>
    (hin z hz).trans_eq (hUeq _ (hdisc z hz.le)).symm
  have hf0 : ∀ z, ‖z‖ = 1 → f z = 0 := fun z hz => (hUeq _ (hdisc z hz.le)).trans (h0 z hz)
  have hfne : ∀ z, ‖z‖ = 1 → fderiv ℝ f z ≠ 0 := fun z hz => by
    have h1 : f =ᶠ[𝓝 z] fun w => h (e (w, 0)) := by
      filter_upwards [((continuous_id.prodMk continuous_const).tendsto z).eventually_mem
        (hU.mem_nhds (hdisc z hz.le))] with w hw
      exact hUeq _ hw
    rw [h1.fderiv_eq]
    exact hne z hz
  let k : ℝ → ℂ × ℝ := fun t => ((3 : ℝ) • circleMap 0 1 (2 * π * t), 0)
  obtain ⟨S, κ, hκ, hS1, hbox, -⟩ := Alexander.exists_diffeomorph_box hU hDU hF hf0
    (fun z hz => (hfin z hz).ne')
    (fun z hz => by
      obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ f z v ≠ 0 := by
        by_contra! hall
        exact hfne z hz (ContinuousLinearMap.ext hall)
      refine ⟨v, ?_⟩
      have h1 : HasFDerivAt f _ z := (hF.differentiable (by simp) _).hasFDerivAt.comp z
        ((hasFDerivAt_id z).prodMk (hasFDerivAt_const (0 : ℝ) z))
      rw [h1.fderiv] at hv
      exact hv)
    (k := k) ((PlaneCurves.isLoop_circle.contDiff.const_smul (3 : ℝ)).prodMk contDiff_const)
    (fun t => Prod.ext (congrArg ((3 : ℝ) • ·) (PlaneCurves.isLoop_circle.periodic t)) rfl)
    (fun s t hst => PlaneCurves.isLoop_circle.inj s t
      (smul_right_injective ℂ (three_ne_zero (α := ℝ)) (congrArg Prod.fst hst)))
    (fun t ht => absurd (congrArg (fun p => ‖p.1‖) ht) (by simp [k]))
    (by
      rintro _ ⟨⟨t, rfl⟩, h1, -⟩
      have := mem_closedBall_zero_iff.1 h1
      simp [k] at this)
  set B : Set (ℂ × ℝ) := ball 0 (1 + κ) ×ˢ Ioo (-5) 5
  have hB : IsOpen B := isOpen_ball.prod isOpen_Ioo
  have hBsub : B ⊆ Alexander.cutBox κ := prod_mono ball_subset_closedBall Ioo_subset_Icc_self
  have hflat : ∀ z : ℂ, ‖z‖ < 1 + κ → ((z, (0 : ℝ)) : ℂ × ℝ) ∈ B := fun z hz =>
    ⟨mem_ball_zero_iff.2 hz, by norm_num⟩
  have hplane : ∀ z : ℂ, ‖z‖ < 1 + κ → S (z, 0) = ((S (z, 0)).1, 0) := fun z hz =>
    Prod.ext rfl ((hbox _ (hBsub (hflat z hz))).2.1.2 rfl)
  have hdiscS : ∀ z : ℂ, ‖z‖ < 1 + κ → (‖(S (z, 0)).1‖ ≤ 1 ↔ ‖z‖ ≤ 1) := fun z hz => by
    have h1 : S (z, 0) ∈ Alexander.planeDisc 1 ↔ ((z, (0 : ℝ)) : ℂ × ℝ) ∈ Alexander.planeDisc 1 :=
      ⟨fun h => by
        obtain ⟨p, hp, hpz⟩ := hS1.superset h
        exact S.injective hpz ▸ hp, fun h => hS1.subset (mem_image_of_mem S h)⟩
    rw [hplane z hz] at h1
    simpa [Alexander.planeDisc] using h1
  have hzero : ∀ z : ℂ, ‖z‖ < 1 + κ → (f (S (z, 0)).1 = 0 ↔ ‖z‖ = 1) := fun z hz => by
    change F _ = 0 ↔ _
    rw [← hplane z hz]
    exact (hbox _ (hBsub (hflat z hz))).2.2.2.1
  have hcirc : ∀ z : ℂ, ‖z‖ = 1 → ‖(S (z, 0)).1‖ = 1 := fun z hz => by
    have hlt : ‖z‖ < 1 + κ := by linarith
    refine ((hdiscS z hlt).2 hz.le).lt_or_eq.resolve_left fun h => ?_
    exact (hfin _ h).ne' ((hzero z hlt).2 hz)
  set g : ℂ × ℝ → ℝ := fun p => h (e (S p))
  have hg : ContinuousOn g B := hh.continuous.comp_continuousOn
    (e.continuousOn.comp S.continuous.continuousOn fun p hp => (hbox p (hBsub hp)).1.2)
  have hg0 : ∀ p ∈ B, (g p = 0 ↔ ‖p.1‖ = 1) := fun p hp => by
    change h (e (S p)) = 0 ↔ _
    rw [← hUeq _ (hbox p (hBsub hp)).1]
    exact (hbox p (hBsub hp)).2.2.2.1
  have hgf : ∀ z : ℂ, ‖z‖ < 1 + κ → g (z, 0) = f (S (z, 0)).1 := fun z hz => by
    change h (e (S (z, 0))) = F _
    rw [← hplane z hz, hUeq _ (hbox _ (hBsub (hflat z hz))).1]
  have hsign : ∀ p ∈ B, (0 < g p ↔ ‖p.1‖ < 1) := by
    refine pos_iff_norm_lt_one hκ hg hg0 ?_ fun u hu => ?_
    · have hc : ‖(0 : ℂ)‖ < 1 + κ := by rw [norm_zero]; linarith
      rw [hgf 0 hc]
      refine hfin _ (((hdiscS 0 hc).2 (by simp)).lt_of_ne fun h => ?_)
      exact absurd ((hzero 0 hc).1 (hf0 _ h)) (by simp)
    · have hlim : Tendsto (fun a : ℝ => (S (a • u, 0)).1) (𝓝[>] 1) (𝓝 (S (u, 0)).1) := by
        have hc : Continuous fun a : ℝ => (S (a • u, 0)).1 :=
          continuous_fst.comp (S.continuous.comp
            ((continuous_id.smul continuous_const).prodMk continuous_const))
        have h1 := (hc.continuousWithinAt (s := Ioi 1) (x := 1)).tendsto
        simp only [one_smul] at h1
        exact h1
      filter_upwards [hlim.eventually (eventually_neg_outside hf hfin hf0 hfne (hcirc u hu)),
        Ioo_mem_nhdsGT (show (1 : ℝ) < 1 + κ by linarith)] with a hneg ha
      have hna : ‖a • u‖ = a := by
        rw [norm_smul, hu, mul_one, Real.norm_of_nonneg (by linarith [ha.1])]
      have hlt : ‖a • u‖ < 1 + κ := hna.symm ▸ ha.2
      rw [hgf _ hlt]
      refine hneg (not_le.1 fun h => ?_)
      exact not_le.2 ha.1 (hna ▸ (hdiscS _ hlt).1 h)
  let e' := ((S.toHomeomorph.toOpenPartialHomeomorph).trans e).restrOpen B hB
  have hmem : ∀ p ∈ B, p ∈ e'.source := fun p hp =>
    ⟨⟨mem_univ _, (hbox p (hBsub hp)).1.2⟩, hp⟩
  refine ⟨e', ?_, ?_, ?_, fun p hp => ⟨hsign p hp.2, hg0 p hp.2⟩, fun p hp => ?_,
    fun z hz => ?_, ?_⟩
  · exact (he.comp S.contMDiff.contMDiffOn fun p hp => hp.1.2).congr fun p hp => rfl
  · exact (S.symm.contMDiff.comp_contMDiffOn (he'.mono fun y hy => hy.1.1)).congr fun y hy => rfl
  · rintro ⟨z, t⟩ ⟨hz, rfl : t = 0⟩
    exact hmem _ (hflat z (by linarith [mem_closedBall_zero_iff.1 hz]))
  · have hS := hbox p (hBsub hp.2)
    refine ⟨e.map_source hS.1.2, ?_⟩
    rw [show e' p = e (S p) from rfl, e.left_inv hS.1.2]
    exact hS.2.1
  · have hlt : ‖z‖ < 1 + κ := by linarith [mem_closedBall_zero_iff.1 hz]
    exact ⟨_, mem_closedBall_zero_iff.2 ((hdiscS z hlt).2 (mem_closedBall_zero_iff.1 hz)),
      congrArg e (hplane z hlt)⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      have hz1 := mem_sphere_zero_iff_norm.1 hz
      exact ⟨_, mem_sphere_zero_iff_norm.2 (hcirc z hz1),
        congrArg e (hplane z (by linarith)).symm⟩
    · rintro _ ⟨w, hw, rfl⟩
      have hw1 := mem_sphere_zero_iff_norm.1 hw
      obtain ⟨⟨z, t⟩, ⟨hz, rfl : t = 0⟩, hzw⟩ :=
        hS1.superset (show ((w, (0 : ℝ)) : ℂ × ℝ) ∈ Alexander.planeDisc 1 from
          ⟨mem_closedBall_zero_iff.2 hw1.le, rfl⟩)
      have hlt : ‖z‖ < 1 + κ := by linarith [mem_closedBall_zero_iff.1 hz]
      refine ⟨z, mem_sphere_zero_iff_norm.2 ((hzero z hlt).1 ?_), congrArg e hzw⟩
      rw [hzw]
      exact hf0 w hw1

/-- A circle embedded in the compact regular zero set of a function that bounds a
singular disc where the function is nonnegative is the rim of a meridian chart: in it that part
is the solid cylinder and the circle the rim of the round
disc at height zero. -/
theorem exists_meridianChart_of_isCompact_zeros [T2Space N] [IsManifold (𝓡 3) ∞ N] {h : N → ℝ}
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0)
    (hS : IsCompact {x | h x = 0})
    {a : ℂ → N} {r R : ℝ} (hr : 0 < r) (hr1 : r < 1) (hR : 1 < R)
    (ha : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ a {z | ‖z‖ ∈ Ioo r R})
    (hinj : InjOn a {z | ‖z‖ ∈ Ioo r R})
    (hleft : ∀ z : ℂ, ‖z‖ ∈ Ioo r R → ∃ P : N → ℂ,
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ P (a z) ∧ ∀ᶠ v in 𝓝 z, P (a v) = v)
    (ha0 : ∀ z : ℂ, ‖z‖ ∈ Ioo r R → h (a z) = 0) {F : ℂ → N}
    (hF : ContinuousOn F (closedBall 0 1)) (hF0 : ∀ z ∈ closedBall 0 1, 0 ≤ h (F z))
    (hF1 : ∀ z, ‖z‖ = 1 → F z = a z) :
    ∃ e : OpenPartialHomeomorph (ℂ × ℝ) N, ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e e.source ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ e.symm e.target ∧ closedBall 0 1 ×ˢ {0} ⊆ e.source ∧
      (∀ p ∈ e.source, (0 < h (e p) ↔ ‖p.1‖ < 1) ∧ (h (e p) = 0 ↔ ‖p.1‖ = 1)) ∧
      (fun z => e (z, 0)) '' sphere 0 1 = a '' sphere 0 1 := by
  obtain ⟨δ, hδ, β, hβsrc, hβa, hβh, hβ, hβ'⟩ := exists_bandChart hh hreg
    (r' := (1 + r) / 2) (R' := (1 + R) / 2) (by linarith) (by linarith) ha hinj hleft ha0
  have hband : ∀ z : ℂ, ‖z‖ = 1 → ‖z‖ ∈ Ioo ((1 + r) / 2) ((1 + R) / 2) := fun z hz =>
    hz ▸ ⟨by linarith, by linarith⟩
  obtain ⟨F', hF', hF'0, hF'1⟩ := exists_pushed_disc hh hreg hS hF hF0
  obtain ⟨ε₀, hε₀, hrim⟩ := exists_rimChart hh hreg (by linarith) hβsrc hβh hβ hβ'
    hF' hF'0 fun z hz => ⟨hβsrc.superset ⟨hband z hz, by simpa using hδ⟩,
      by rw [hF'1 z hz, hF1 z hz, hβa z (hband z hz)]⟩
  obtain ⟨ε₁, hε₁, hmove⟩ := exists_tubeMove hδ
  set ε := min ε₀ ε₁ / 2
  have hε : 0 < ε := half_pos (lt_min hε₀ hε₁)
  obtain ⟨e₀, c, he, he', hesrc, hcl, hcband, hess, hhigh, hce, hcd⟩ :=
    hrim ε hε ((half_lt_self (lt_min hε₀ hε₁)).trans_le (min_le_left _ _))
  obtain ⟨T, ⟨K, hK, hKband, hfix⟩, hT⟩ :=
    hcl.exists_motion_annulus (by linarith) (by linarith) (by linarith) hcband hess
  obtain ⟨g, C, hC, hCband, hgfix, hgc, hgflat, hgpos⟩ :=
    hmove ε hε ((half_lt_self (lt_min hε₀ hε₁)).trans_le (min_le_right _ _)) T hK hKband
      (hcl.periodic.compact_of_continuous one_ne_zero hcl.contDiff.continuous)
      (range_subset_iff.2 hcband) hfix
  have hCsrc : C ⊆ β.source := hCband.trans hβsrc.superset
  obtain ⟨G, hG, hGfix⟩ := exists_diffeomorph_supported β hβ hβ' g hC hCsrc hgfix
  have hgsrc : ∀ p ∈ β.source, g p ∈ β.source := fun p hp => by
    by_cases h : g p ∈ C
    · exact hCsrc h
    · rwa [show g p = p from g.injective (hgfix _ h)]
  have hGh : ∀ y ∈ β.target, h (G y) = (g (β.symm y)).2 ∧ (β.symm y).2 = h y := fun y hy => by
    have h1 := β.map_target hy
    have h2 : G y = β (g (β.symm y)) := by
      conv_lhs => rw [← β.right_inv hy]
      exact hG _ h1
    refine ⟨by rw [h2, hβh _ (hgsrc _ h1)], ?_⟩
    rw [← hβh _ h1, β.right_inv hy]
  let e₁ := e₀.transHomeomorph G.toHomeomorph
  have he₁ : ∀ p, e₁ p = G (e₀ p) := fun p => rfl
  have hcirc : ∀ z : ℂ, ‖z‖ = 1 → ∃ t, circleMap 0 1 (2 * π * t) = z := fun z hz => by
    obtain ⟨θ, hθ⟩ := (range_circleMap 0 1).superset
      (mem_sphere_zero_iff_norm.2 (hz.trans abs_one.symm) : z ∈ sphere (0 : ℂ) |(1 : ℝ)|)
    exact ⟨θ / (2 * π), by rw [← hθ]; congr 1; field_simp⟩
  have hrimval : ∀ t, G (e₀ (circleMap 0 1 (2 * π * t), 0)) = β (T.invFun 1 (c t), 0) := fun t => by
    rw [(hce t).2, hG _ (hce t).1, hgc _ (mem_range_self t)]
  have hs₁ : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e₁ e₁.source := by
    exact (G.contMDiff.comp_contMDiffOn he).congr fun p hp => rfl
  have hs₁' : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ e₁.symm e₁.target := by
    exact (he'.comp G.symm.contMDiff.contMDiffOn fun y hy => hy).congr fun y hy => rfl
  have hin₁ : ∀ z, ‖z‖ < 1 → 0 < h (e₁ (z, 0)) := fun z hz => by
    rw [he₁]
    by_cases hy : e₀ (z, 0) ∈ β.target
    · obtain ⟨h1, h2⟩ := hGh _ hy
      rw [h1]
      exact hgpos _ (h2 ▸ hhigh z hz)
    · rw [hGfix _ fun ⟨p, hp, hpy⟩ => hy (hpy ▸ β.map_source (hCsrc hp))]
      exact hε.trans (hhigh z hz)
  have h0₁ : ∀ z, ‖z‖ = 1 → h (e₁ (z, 0)) = 0 := fun z hz => by
    obtain ⟨t, rfl⟩ := hcirc z hz
    have hmem : (T.invFun 1 (c t), (0 : ℝ)) ∈ β.source := by
      rw [← hgc _ (mem_range_self t)]
      exact hgsrc _ (hce t).1
    rw [he₁, hrimval, hβh _ hmem]
  have hne₁ : ∀ z, ‖z‖ = 1 → fderiv ℝ (fun w => h (e₁ (w, 0))) z ≠ 0 := fun z hz => by
    obtain ⟨t, rfl⟩ := hcirc z hz
    have h1 : (fun w => h (e₁ (w, 0))) =ᶠ[𝓝 (circleMap 0 1 (2 * π * t))]
        fun w => h (e₀ (w, 0)) - ε := by
      have hmem : e₀ (circleMap 0 1 (2 * π * t), 0) ∈ β.target :=
        (hce t).2 ▸ β.map_source (hce t).1
      have hcont : ContinuousAt (fun w => e₀ (w, 0)) (circleMap 0 1 (2 * π * t)) :=
        ContinuousAt.comp (g := e₀) (e₀.continuousAt (hesrc ⟨by simp, rfl⟩))
          (continuousAt_id.prodMk continuousAt_const)
      have hβc : Tendsto (fun w => β.symm (e₀ (w, 0))) (𝓝 (circleMap 0 1 (2 * π * t)))
          (𝓝 (c t, ε)) := by
        have h2 := (ContinuousAt.comp (g := β.symm) (f := fun w => e₀ (w, (0 : ℝ)))
            (β.symm.continuousAt hmem) hcont).tendsto
        rwa [Function.comp_apply, (hce t).2, β.left_inv (hce t).1] at h2
      filter_upwards [hcont.eventually_mem (β.open_target.mem_nhds hmem),
        hβc.eventually (hgflat _ (mem_range_self t))] with w hw hw'
      obtain ⟨h2, h3⟩ := hGh _ hw
      rw [he₁, h2, hw', h3]
    rw [h1.fderiv_eq, fderiv_sub_const]
    exact hcd _ hz
  obtain ⟨e, hes, hes', hsrc, hsides, -, -, hrimeq⟩ :=
    exists_straightened_chart hh hs₁ hs₁' hesrc hin₁ h0₁ hne₁
  refine ⟨e, hes, hes', hsrc, hsides, hrimeq.trans (Subset.antisymm ?_ ?_)⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨t, rfl⟩ := hcirc z (mem_sphere_zero_iff_norm.1 hz)
    obtain ⟨w, hw, hwt⟩ := hT.superset (mem_range_self t)
    refine ⟨w, hw, ?_⟩
    change a w = e₁ _
    rw [he₁, hrimval, ← hwt, T.left_inv, hβa w (hband w (mem_sphere_zero_iff_norm.1 hw))]
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨t, ht⟩ := hT.subset (mem_image_of_mem _ hw)
    refine ⟨circleMap 0 1 (2 * π * t), by simp, ?_⟩
    change e₁ _ = _
    rw [he₁, hrimval, ht, T.left_inv, hβa w (hband w (mem_sphere_zero_iff_norm.1 hw))]

/-- A circle embedded in the edge of a regular side that bounds a singular disc in the side is the
rim of a meridian chart: in it the side is the solid cylinder and the circle the rim of the round
disc at height zero. -/
theorem exists_meridianChart [T2Space N] [IsManifold (𝓡 3) ∞ N] {h : N → ℝ} (hh : IsRegularSide h)
    {a : ℂ → N} {r R : ℝ} (hr : 0 < r) (hr1 : r < 1) (hR : 1 < R)
    (ha : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ a {z | ‖z‖ ∈ Ioo r R})
    (hinj : InjOn a {z | ‖z‖ ∈ Ioo r R})
    (hleft : ∀ z : ℂ, ‖z‖ ∈ Ioo r R → ∃ P : N → ℂ,
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ P (a z) ∧ ∀ᶠ v in 𝓝 z, P (a v) = v)
    (ha0 : ∀ z : ℂ, ‖z‖ ∈ Ioo r R → h (a z) = 0) {F : ℂ → N}
    (hF : ContinuousOn F (closedBall 0 1)) (hF0 : ∀ z ∈ closedBall 0 1, 0 ≤ h (F z))
    (hF1 : ∀ z, ‖z‖ = 1 → F z = a z) :
    ∃ e : OpenPartialHomeomorph (ℂ × ℝ) N, ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e e.source ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ e.symm e.target ∧ closedBall 0 1 ×ˢ {0} ⊆ e.source ∧
      (∀ p ∈ e.source, (0 < h (e p) ↔ ‖p.1‖ < 1) ∧ (h (e p) = 0 ↔ ‖p.1‖ = 1)) ∧
      (fun z => e (z, 0)) '' sphere 0 1 = a '' sphere 0 1 :=
  exists_meridianChart_of_isCompact_zeros hh.contMDiff hh.regular
    (hh.isCompact.of_isClosed_subset (isClosed_singleton.preimage hh.contMDiff.continuous)
      fun _ hx => hx.ge) hr hr1 hR ha hinj hleft ha0 hF hF0 hF1

end Canon.Chartwise
