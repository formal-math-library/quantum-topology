/-
The logarithm at the end of a single lifted arc.
-/
import Canon.Lemmas.Skein.RogerYang.Classical.ArcEnds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The logarithm at the end of an arc

A smooth curve that leaves a puncture with nonzero velocity has, in the coordinate of a model of
the end, a logarithm `w` that is differentiable at positive times: its real part runs to `-∞`, its
imaginary part to the angle `θ` of the velocity, and its velocity points, in the limit, straight to
the right.  A lift of the curve follows one translate of the lift of the exponential disc along
`w`, and the end vector is the vector of this translate times the sign of the frame.

## Main statements

* `Skein.RogerYang.Classical.hasDerivAt_of_exp_eq`: continuous logarithms of differentiable
  functions are differentiable.
* `Skein.RogerYang.Classical.EndModel.exists_logEnd`: the logarithm at the end of an arc.
-/

open scoped Manifold ContDiff MatrixGroups
open UpperHalfPlane Set Topology Filter Teichmuller FundamentalGroup Skein.FrameSign

noncomputable section

namespace Skein.RogerYang.Classical

/-- A continuous logarithm of a differentiable function is differentiable. -/
theorem hasDerivAt_of_exp_eq {z w : ℝ → ℂ} {t : ℝ} {z' : ℂ} (hw : ContinuousAt w t)
    (he : ∀ᶠ s in 𝓝 t, Complex.exp (w s) = z s) (hz : HasDerivAt z z' t) :
    HasDerivAt w (z' / z t) t := by
  have ht : Complex.exp (w t) = z t := he.self_of_nhds
  have hd : HasDerivAt (fun s => z s / z t) (z' / z t) t := hz.div_const _
  have h1 : z t / z t = 1 := div_self (ht ▸ Complex.exp_ne_zero _)
  have hlog := hd.clog_real (by rw [h1]; exact Complex.one_mem_slitPlane)
  rw [h1, div_one] at hlog
  refine (hlog.add_const (w t)).congr_of_eventuallyEq ?_
  filter_upwards [he, hw.eventually (Metric.ball_mem_nhds _ Real.pi_pos)] with s hs hb
  have habs := Complex.abs_im_le_norm (w s - w t)
  rw [← dist_eq_norm] at habs
  obtain ⟨h2, h3⟩ := abs_lt.1 (habs.trans_lt hb)
  rw [← hs, ← ht, ← Complex.exp_sub, Complex.log_exp h2 h3.le, sub_add_cancel]

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] {S : Type*} [TopologicalSpace S] {ι : S → Sbar}
  {j N : Sbar → EuclideanSpace ℝ (Fin 3)} {p : ℍ → S} {Γ : Subgroup SL(2, ℝ)} {v : Puncture ι}
  {h : ℝ}

/-- **The logarithm at the end of an arc.**  A lift of a smooth curve leaving the puncture of a
model follows one translate of the lift of the disc along a differentiable logarithm `w` of the
coordinate: `Re w` runs to `-∞`, `Im w` to the angle `θ` of the velocity and the angle of `w'` to
`0`.  The end vectors are the vector of the translate times the signs of the frames. -/
theorem EndModel.exists_logEnd (E : EndModel ι j N p Γ v h) (hΓ : IsSpinGroup ι j N p Γ)
    (hι : Function.Injective ι) {k : ℝ → Sbar}
    (hk : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ k (Icc (0 : ℝ) 1)) (h0 : k 0 = v.1)
    (hne : derivWithin (fun t => chartAt (EuclideanSpace ℝ (Fin 2)) v.1 (k t)) (Icc 0 1) 0 ≠ 0)
    {α : ℝ → ℍ} {b : ℝ} (hb : 0 < b) (hα : ContinuousOn α (Ioc (0 : ℝ) b))
    (hp : ∀ t ∈ Ioc (0 : ℝ) b, ι (p (α t)) = k t) :
    ∃ (δ θ : ℝ) (w w' : ℝ → ℂ) (M : SL(2, ℝ)), 0 < δ ∧ δ < b ∧ δ ≤ 1 / 2 ∧ M ∈ Γ ∧
      ContinuousOn w' (Ioc 0 δ) ∧
      (∀ t ∈ Ioc (0 : ℝ) δ, HasDerivAt w (w' t) t ∧ 0 < (w' t).re ∧
        (w t).re < Real.log E.radius ∧ k t = chartPoint v.1 E.coord (Complex.exp (w t)) ∧
        α t = M • E.lift (w t)) ∧
      Tendsto (fun t => (w t).re) (𝓝[>] 0) atBot ∧
      Tendsto (fun t => (w t).im) (𝓝[>] 0) (𝓝 θ) ∧
      Tendsto (fun t => Complex.arg (w' t)) (𝓝[>] 0) (𝓝 0) ∧
      (∃ s : ℝ, 0 < s ∧
        derivWithin (fun t => chartAt (EuclideanSpace ℝ (Fin 2)) v.1 (k t)) (Icc 0 1) 0 =
          s • planeDir E.coord θ) ∧
      ∀ φ a, E.HasEndVec α φ a
        (((punctureSign j N v.1 E.coord (θ + φ) a : ℤˣ) : ℤ) • mobVec M E.vec) := by
  set e := chartAt (EuclideanSpace ℝ (Fin 2)) v.1
  obtain ⟨δ₀, hδ₀, L, hL, hL0, hLk⟩ := exists_log_chart v.1 E.coord (Real.log E.radius)
    (k := fun q : ℝ × ℝ => k q.2) (hk.comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2)
    (fun _ _ => h0) (fun _ _ => hne)
  set l : ℝ → ℂ := fun t => L (0, t)
  have hl : ContinuousOn l (Icc 0 δ₀) := hL.comp (by fun_prop)
    fun t ht => ⟨left_mem_Icc.2 zero_le_one, ht⟩
  set w : ℝ → ℂ := fun t => (Real.log t : ℂ) + l t
  have hwk : ∀ t ∈ Ioc 0 δ₀, (w t).re < Real.log E.radius ∧
      k t = chartPoint v.1 E.coord (Complex.exp (w t)) :=
    hLk 0 (left_mem_Icc.2 zero_le_one)
  -- the coordinate along the curve
  set z : ℝ → ℂ := fun t => E.coord.symm (e (k t) - e v.1)
  have hze : ∀ t ∈ Ioc 0 δ₀, k t ∈ e.source ∧ Complex.exp (w t) = z t := fun t ht => by
    obtain ⟨hre, hkt⟩ := hwk t ht
    have hm : e v.1 + E.coord (Complex.exp (w t)) ∈ e.target := E.ball_subset_target <| by
      rw [mem_ball_iff_norm, add_sub_cancel_left, LinearIsometryEquiv.norm_map, Complex.norm_exp,
        ← Real.exp_log E.radius_pos]
      exact Real.exp_lt_exp.2 hre
    rw [chartPoint] at hkt
    refine ⟨hkt ▸ e.map_target hm, ?_⟩
    have hek' : e (k t) = e v.1 + E.coord (Complex.exp (w t)) :=
      (congrArg e hkt).trans (e.right_inv hm)
    simp only [z, hek', add_sub_cancel_left, LinearIsometryEquiv.symm_apply_apply]
  have hsrc : ∀ t ∈ Icc 0 δ₀, k t ∈ e.source := fun t ht => by
    rcases ht.1.eq_or_lt with e0 | e0
    · rw [← e0, h0]
      exact mem_chart_source _ v.1
    · exact (hze t ⟨e0, ht.2⟩).1
  have hek : ContDiffOn ℝ ∞ (fun t => e (k t)) (Icc 0 δ₀) := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact (contMDiffOn_chart (I := 𝓡 2) (x := v.1)).comp
      (hk.mono (Icc_subset_Icc_right hδ₀.2)) hsrc
  have hz : ContDiffOn ℝ ∞ z (Icc 0 δ₀) :=
    (E.coord.symm : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ).toContinuousLinearEquiv.contDiff
      |>.comp_contDiffOn (hek.sub contDiffOn_const)
  set z' : ℝ → ℂ := derivWithin z (Icc 0 δ₀)
  have hz'c : ContinuousOn z' (Icc 0 δ₀) :=
    hz.continuousOn_derivWithin (uniqueDiffOn_Icc hδ₀.1) (by simp)
  have hzd : ∀ t ∈ Ioo 0 δ₀, HasDerivAt z (z' t) t := fun t ht =>
    ((hz.differentiableOn (by simp) t (Ioo_subset_Icc_self ht)).hasDerivWithinAt).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
  -- the velocity at the puncture
  have hv0 : derivWithin (fun t => e (k t)) (Icc 0 1) 0 = E.coord (Complex.exp (l 0)) :=
    (hL0 0 (left_mem_Icc.2 zero_le_one)).symm
  have hz'0 : z' 0 = Complex.exp (l 0) := by
    have h00 : (0 : ℝ) ∈ Icc 0 δ₀ := left_mem_Icc.2 hδ₀.1.le
    have hd := ((hek.differentiableOn (by simp) 0 h00).hasDerivWithinAt.sub_const (e v.1))
    have hd' := (E.coord.symm : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ).toContinuousLinearEquiv
      |>.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt 0 hd
    have hI : Icc (0 : ℝ) δ₀ = Icc 0 1 ∩ Iic δ₀ := by
      rw [← Ici_inter_Iic, ← Ici_inter_Iic, inter_assoc, Iic_inter_Iic, min_eq_right hδ₀.2]
    refine (hd'.derivWithin (uniqueDiffOn_Icc hδ₀.1 _ h00)).trans ?_
    rw [hI, derivWithin_inter (Iic_mem_nhds hδ₀.1), hv0]
    exact E.coord.symm_apply_apply _
  -- the velocity of the logarithm
  set w' : ℝ → ℂ := fun t => z' t / z t
  have hlim : ∀ {f : ℝ → ℂ}, ContinuousOn f (Icc 0 δ₀) → Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
    fun hf => (hf 0 (left_mem_Icc.2 hδ₀.1.le)).mono_left
      ((nhdsWithin_Ioo_eq_nhdsGT hδ₀.1).symm.trans_le (nhdsWithin_mono _ Ioo_subset_Icc_self))
  have hratio : Tendsto (fun t : ℝ => (t : ℂ) * w' t) (𝓝[>] 0) (𝓝 1) := by
    have h2 : Tendsto (fun t => z' t / Complex.exp (l t)) (𝓝[>] 0) (𝓝 1) := by
      have h := (hlim hz'c).div ((Complex.continuous_exp.tendsto _).comp (hlim hl))
        (Complex.exp_ne_zero _)
      simpa [hz'0, Pi.div_def, Function.comp_def] using h
    refine h2.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT hδ₀.1] with t ht
    show z' t / Complex.exp (l t) = (t : ℂ) * (z' t / z t)
    rw [← (hze t ht).2, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log ht.1]
    have : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.1.ne'
    field_simp
  have harg : Tendsto (fun t => Complex.arg (w' t)) (𝓝[>] 0) (𝓝 0) := by
    have h := (Complex.continuousAt_arg Complex.one_mem_slitPlane).tendsto.comp hratio
    rw [Complex.arg_one] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact Complex.arg_real_mul (w' t) ht
  have hpos : ∀ᶠ t in 𝓝[>] 0, 0 < (w' t).re := by
    filter_upwards [((Complex.continuous_re.tendsto _).comp hratio).eventually
      (lt_mem_nhds (show (0 : ℝ) < (1 : ℂ).re by simp)), self_mem_nhdsWithin] with t h1 ht
    simp only [Function.comp_apply, Complex.re_ofReal_mul] at h1
    exact (mul_pos_iff_of_pos_left ht).1 h1
  -- a time after which nothing happens
  obtain ⟨c, hc, hcs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hpos
  replace hc : 0 < c := hc
  set δ := min (min c (δ₀ / 2)) (min (b / 2) (1 / 2))
  have hδ : 0 < δ := lt_min (lt_min hc (half_pos hδ₀.1)) (lt_min (half_pos hb) one_half_pos)
  have hδc : δ ≤ c := (min_le_left _ _).trans (min_le_left _ _)
  have hδδ₀ : δ < δ₀ :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ₀.1)
  have hδb : δ < b := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hb)
  have hsub : Ioc 0 δ ⊆ Ioo 0 δ₀ := fun t ht => ⟨ht.1, ht.2.trans_lt hδδ₀⟩
  have hwc : ContinuousOn w (Ioo 0 δ₀) := (Complex.continuous_ofReal.comp_continuousOn
    (continuousOn_id.log fun t ht => ht.1.ne')).add (hl.mono Ioo_subset_Icc_self)
  have hwd : ∀ t ∈ Ioc 0 δ, HasDerivAt w (w' t) t := fun t ht =>
    hasDerivAt_of_exp_eq (hwc.continuousAt (isOpen_Ioo.mem_nhds (hsub ht)))
      (eventually_of_mem (isOpen_Ioo.mem_nhds (hsub ht))
        fun s hs => (hze s ⟨hs.1, hs.2.le⟩).2) (hzd t (hsub ht))
  have hw'c : ContinuousOn w' (Ioc 0 δ) :=
    (hz'c.mono (hsub.trans Ioo_subset_Icc_self)).div
      (hz.continuousOn.mono (hsub.trans Ioo_subset_Icc_self))
      fun t ht => (hze t ⟨ht.1, (hsub ht).2.le⟩).2 ▸ Complex.exp_ne_zero _
  -- the translate
  have hU := hΓ.isUniformization
  have hpe : ∀ t ∈ Ioc 0 δ, p (E.lift (w t)) = p (α t) := fun t ht => hι <| by
    obtain ⟨hre, hkt⟩ := hwk t ⟨ht.1, (hsub ht).2.le⟩
    rw [E.proj_lift _ hre, hp t ⟨ht.1, ht.2.trans hδb.le⟩, hkt]
  obtain ⟨M, hM, hM0⟩ := (hU.2.2.2 _ _).1 (hpe δ (right_mem_Ioc.2 hδ))
  have heq : ∀ t ∈ Ioc 0 δ, α t = M • E.lift (w t) :=
    (isCoveringMap_of_orbits Γ p hU.2.1 hU.2.2.1 hU.2.2.2).eqOn_of_comp_eqOn isPreconnected_Ioc
      (hα.mono (Ioc_subset_Ioc_right hδb.le))
      ((continuous_const_smul M).comp_continuousOn (E.continuous_lift.comp_continuousOn
        (hwc.mono hsub)))
      (fun t ht => by simp only [Function.comp_apply]; rw [hU.apply_smul hM, hpe t ht])
      (right_mem_Ioc.2 hδ) hM0.symm
  have him : Tendsto (fun t => (w t).im) (𝓝[>] 0) (𝓝 (l 0).im) :=
    ((Complex.continuous_im.tendsto _).comp (hlim hl)).congr fun t => by simp [w]
  refine ⟨δ, (l 0).im, w, w', M, hδ, hδb, (min_le_right _ _).trans (min_le_right _ _), hM, hw'c,
    fun t ht => ⟨hwd t ht, hcs ⟨ht.1, ht.2.trans hδc⟩,
      (hwk t ⟨ht.1, (hsub ht).2.le⟩).1, (hwk t ⟨ht.1, (hsub ht).2.le⟩).2, heq t ht⟩,
    ?_, him, harg, ⟨Real.exp (l 0).re, Real.exp_pos _, ?_⟩, fun φ a =>
      ⟨δ, (l 0).im, w, M, hδ, hM, hwc.mono hsub, him,
        fun t ht => ⟨(hwk t ⟨ht.1, (hsub ht).2.le⟩).1, heq t ht⟩, rfl⟩⟩
  · refine (Real.tendsto_log_nhdsGT_zero.atBot_add
      ((Complex.continuous_re.tendsto _).comp (hlim hl))).congr fun t => ?_
    simp [w]
  · rw [hv0, planeDir, ← map_smul, Complex.real_smul, Circle.coe_exp, Complex.ofReal_exp,
      ← Complex.exp_add, Complex.re_add_im]

end Skein.RogerYang.Classical

end
