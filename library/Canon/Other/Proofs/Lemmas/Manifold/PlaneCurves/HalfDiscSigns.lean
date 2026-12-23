import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.BigonChart

/-!
# Signs of two functions round the half disc

Two functions that are regular at their zeros vanish on the axis and on the upper semicircle and,
near the half disc, the first nowhere else, the second nowhere else in the closed half plane.
Then near the half disc the first has the sign of the imaginary part and, in the half plane, the
second that of the distance from the origin less one.

## Main results

* `Canon.PlaneCurves.exists_thickening_signs`
-/

noncomputable section

open Complex Set Filter Function Metric
open scoped Topology ContDiff Real

namespace Canon.PlaneCurves

/-- A function that vanishes on the axis near a point of it, regularly at the point, has near it no
other zeros. -/
theorem eventually_im_eq_zero {f : ℂ → ℝ} {x : ℂ} (hf : ContDiffAt ℝ ∞ f x) (hx : x.im = 0)
    (haxis : ∀ᶠ z in 𝓝 x, z.im = 0 → f z = 0) (hd : fderiv ℝ f x ≠ 0) :
    ∀ᶠ z in 𝓝 x, f z = 0 → z.im = 0 := by
  set A := fderiv ℝ f x with hA
  have hfd : HasStrictFDerivAt f A x := hf.hasStrictFDerivAt (by simp)
  have hone : A 1 = 0 := by
    have hline : HasDerivAt (fun s : ℝ => x + (s : ℂ)) 1 0 := by
      simpa using (ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add x
    have h1 : HasDerivAt (fun s : ℝ => f (x + (s : ℂ))) (A 1) 0 :=
      HasFDerivAt.comp_hasDerivAt (l := f) 0 (by simpa using hfd.hasFDerivAt) hline
    refine h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
    have ht : Tendsto (fun s : ℝ => x + (s : ℂ)) (𝓝 0) (𝓝 x) :=
      (by fun_prop : Continuous fun s : ℝ => x + (s : ℂ)).tendsto' _ _ (by simp)
    filter_upwards [ht.eventually haxis] with s hs
    exact hs (by simp [hx])
  have hdec : ∀ v : ℂ, A v = v.im * A I := fun v => by
    have hv : v = v.re • (1 : ℂ) + v.im • I := by simp [real_smul]
    rw [congrArg A hv, map_add, map_smul, map_smul, hone, smul_zero, zero_add, smul_eq_mul]
  have hI : A I ≠ 0 := fun h => hd (ContinuousLinearMap.ext fun v => by rw [hdec v, h]; simp)
  set L : ℂ →L[ℝ] ℝ × ℝ := reCLM.prod A
  have hL : Injective L := (injective_iff_map_eq_zero L).2 fun v hv => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hv
    exact Complex.ext h1 ((mul_eq_zero.1 ((hdec v).symm.trans h2)).resolve_right hI)
  let Le : ℂ ≃L[ℝ] ℝ × ℝ := (LinearEquiv.ofBijective L.toLinearMap
    ⟨hL, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) (by simp [Complex.finrank_real_complex])).1 hL⟩).toContinuousLinearEquiv
  have hG : HasStrictFDerivAt (fun z => (z.re, f z)) (Le : ℂ →L[ℝ] ℝ × ℝ) x :=
    reCLM.hasStrictFDerivAt.prodMk hfd
  set Φ := hG.toOpenPartialHomeomorph (fun z => (z.re, f z))
  have hΦ : (Φ : ℂ → ℝ × ℝ) = fun z => (z.re, f z) := hG.toOpenPartialHomeomorph_coe
  have hxΦ : x ∈ Φ.source := hG.mem_toOpenPartialHomeomorph_source
  have hproj : Tendsto (fun z : ℂ => (z.re : ℂ)) (𝓝 x) (𝓝 x) :=
    (continuous_ofReal.comp continuous_re).tendsto' _ _ (Complex.ext (by simp) (by simp [hx]))
  filter_upwards [Φ.open_source.mem_nhds hxΦ, hproj.eventually (Φ.open_source.mem_nhds hxΦ),
    hproj.eventually haxis] with z hz hzr hz0 hfz
  have h : Φ z = Φ (z.re : ℂ) := by
    rw [hΦ]
    exact Prod.ext (by simp) (hfz.trans (hz0 (ofReal_im _)).symm)
  rw [Φ.injOn hz hzr h]
  exact ofReal_im _

/-- A function without zeros on a preconnected set that is positive at one point of it is positive
on it. -/
private theorem pos_of_isPreconnected {f : ℂ → ℝ} {R : Set ℂ} (hR : IsPreconnected R)
    (hf : ContinuousOn f R) (h0 : ∀ z ∈ R, f z ≠ 0) {p : ℂ} (hp : p ∈ R) (hfp : 0 < f p) :
    ∀ z ∈ R, 0 < f z := fun z hz => by
  by_contra! hle
  obtain ⟨v, hv, hv0⟩ := hR.intermediate_value hz hp hf ⟨hle, hfp.le⟩
  exact h0 v hv hv0

variable {S : Set ℂ} {H C : ℂ → ℝ}

/-- **Signs round the half disc.** -/
theorem exists_thickening_signs (hS : IsOpen S) (hKS : upperHalfBall ⊆ S)
    (hH : ContDiffOn ℝ ∞ H S) (hC : ContDiffOn ℝ ∞ C S)
    (hHd : ∀ z ∈ unitSegment, fderiv ℝ H z ≠ 0) (hCd : fderiv ℝ C I ≠ 0)
    (hK : ∀ z ∈ upperHalfBall, 0 ≤ H z ∧ C z ≤ 0 ∧ (H z = 0 → z.im = 0) ∧ (C z = 0 → ‖z‖ = 1))
    (hsemi : ∀ z ∈ upperSemicircle, C z = 0) (haxis : ∀ z ∈ S, z.im = 0 → H z = 0)
    (habove : ∀ z ∈ S, C z = 0 → 0 ≤ z.im → z ∈ upperHalfBall) :
    ∃ δ > 0, thickening δ upperHalfBall ⊆ S ∧ ∀ z ∈ thickening δ upperHalfBall,
      ((0 < H z ↔ 0 < z.im) ∧ (H z = 0 ↔ z.im = 0)) ∧
      (0 ≤ z.im → (0 < C z ↔ 1 < ‖z‖) ∧ (C z = 0 ↔ ‖z‖ = 1)) := by
  have hmemK : ∀ {z : ℂ}, z ∈ upperHalfBall ↔ ‖z‖ ≤ 1 ∧ 0 ≤ z.im := fun {z} => by
    simp [upperHalfBall]
  have hev : ∀ x ∈ upperHalfBall, ∀ᶠ z in 𝓝 x, z ∈ S ∧ (H z = 0 → z.im = 0) := fun x hx => by
    have hxS := hS.mem_nhds (hKS hx)
    refine (eventually_mem_set.2 hxS).and ?_
    by_cases h0 : H x = 0
    · have hi := (hK x hx).2.2.1 h0
      refine eventually_im_eq_zero (hH.contDiffAt hxS) hi
        (eventually_of_mem hxS haxis) (hHd x (mem_unitSegment.2 ⟨hi, ?_⟩))
      exact abs_le.1 ((abs_re_le_norm x).trans (hmemK.1 hx).1)
    · exact ((hH.continuousOn.continuousAt hxS).eventually_ne h0).mono fun z hz h => absurd h hz
  have hKc : IsCompact upperHalfBall :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_im)
  obtain ⟨δ, hδ, hδS⟩ := hKc.exists_thickening_subset_open
    (isOpen_interior (s := {z | z ∈ S ∧ (H z = 0 → z.im = 0)}))
    fun x hx => mem_interior_iff_mem_nhds.2 (hev x hx)
  set V := thickening δ upperHalfBall
  have hVS : V ⊆ S := fun z hz => (interior_subset (hδS hz)).1
  have hzero : ∀ z ∈ V, H z = 0 → z.im = 0 := fun z hz => (interior_subset (hδS hz)).2
  have hKV : upperHalfBall ⊆ V := self_subset_thickening hδ _
  have hV : IsOpen V := isOpen_thickening
  have hVc : Convex ℝ V :=
    ((convex_closedBall (0 : ℂ) 1).inter (convex_halfSpace_im_ge 0)).thickening δ
  have hI2 : I / 2 ∈ upperHalfBall := hmemK.2 ⟨by norm_num, by simp⟩
  have hup : ∀ z ∈ V, 0 < z.im → 0 < H z := by
    intro z hz hi
    refine pos_of_isPreconnected (hVc.inter (convex_halfSpace_im_gt 0)).isPreconnected
      (hH.continuousOn.mono (inter_subset_left.trans hVS))
      (fun y hy h => hy.2.ne' (hzero y hy.1 h)) (p := I / 2) ⟨hKV hI2, by simp⟩ ?_ z ⟨hz, hi⟩
    exact (hK _ hI2).1.lt_of_ne' fun h => by simpa using (hK _ hI2).2.2.1 h
  have hax : ∀ z ∈ V, z.im = 0 → H z = 0 := fun z hz => haxis z (hVS hz)
  have hdown : ∀ z ∈ V, z.im < 0 → H z < 0 := by
    intro z hz hi
    have h0K : (0 : ℂ) ∈ upperHalfBall := hmemK.2 ⟨by simp, by simp⟩
    have hnot : ¬ IsLocalMin H 0 := fun h =>
      hHd 0 (mem_unitSegment.2 ⟨rfl, by simp⟩) h.fderiv_eq_zero
    obtain ⟨y, hyH, hyV⟩ : ∃ y, H y < H 0 ∧ y ∈ V := by
      by_contra! h
      refine hnot ?_
      filter_upwards [hV.mem_nhds (hKV h0K)] with y hy
      exact not_lt.1 fun hlt => h y hlt hy
    rw [hax 0 (hKV h0K) rfl] at hyH
    have hyi : y.im < 0 := by
      by_contra! hyi
      rcases hyi.eq_or_lt with h | h
      · exact hyH.ne (hax y hyV h.symm)
      · exact hyH.not_gt (hup y hyV h)
    refine neg_pos.1 (pos_of_isPreconnected (f := fun z => -H z)
      (hVc.inter (convex_halfSpace_im_lt 0)).isPreconnected
      (hH.continuousOn.mono (inter_subset_left.trans hVS)).neg
      (fun v hv h => hv.2.ne (hzero v hv.1 (neg_eq_zero.1 h))) ⟨hyV, hyi⟩ (neg_pos.2 hyH) z
      ⟨hz, hi⟩)
  have hout : ∀ z ∈ V, 0 ≤ z.im → 1 < ‖z‖ → 0 < C z := by
    intro z hz hi hn
    set R := (fun q : ℝ × ℝ => (q.1 : ℂ) * exp (q.2 * Complex.I)) '' (Ioo 1 (1 + δ) ×ˢ Icc 0 π)
    have hRc : IsPreconnected R :=
      ((convex_Ioo _ _).prod (convex_Icc _ _)).isPreconnected.image _ (by fun_prop)
    have hR : ∀ y ∈ R, y ∈ V ∧ 0 ≤ y.im ∧ 1 < ‖y‖ := by
      rintro _ ⟨⟨r, θ⟩, ⟨hr, hθ⟩, rfl⟩
      have hu : exp (θ * Complex.I) ∈ upperHalfBall := hmemK.2
        ⟨(norm_exp_ofReal_mul_I θ).le, by
          rw [exp_ofReal_mul_I_im]; exact Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2⟩
      have hr0 : (0 : ℝ) < r := one_pos.trans hr.1
      refine ⟨mem_thickening_iff.2 ⟨_, hu, ?_⟩, ?_, ?_⟩
      · rw [dist_eq_norm, show (r : ℂ) * exp (θ * Complex.I) - exp (θ * Complex.I) =
          ((r - 1 : ℝ) : ℂ) * exp (θ * Complex.I) by push_cast; ring, norm_mul,
          norm_exp_ofReal_mul_I, norm_real, mul_one, Real.norm_eq_abs, abs_of_pos (sub_pos.2 hr.1)]
        linarith [hr.2]
      · simpa using mul_nonneg hr0.le (hmemK.1 hu).2
      · simpa [abs_of_pos hr0] using hr.1
    have hne : ∀ y ∈ R, C y ≠ 0 := fun y hy h => by
      obtain ⟨hyV, hyi, hy1⟩ := hR y hy
      exact (hmemK.1 (habove y (hVS hyV) h hyi)).1.not_gt hy1
    have hmem : ∀ y ∈ V, 0 ≤ y.im → 1 < ‖y‖ → y ∈ R := fun y hy hyi hy1 => by
      obtain ⟨x, hx, hxy⟩ := mem_thickening_iff.1 hy
      refine ⟨(‖y‖, arg y), ⟨⟨hy1, ?_⟩, arg_nonneg_iff.2 hyi, arg_le_pi y⟩,
        norm_mul_exp_arg_mul_I y⟩
      calc ‖y‖ ≤ ‖x‖ + ‖y - x‖ := norm_le_norm_add_norm_sub' y x
        _ < 1 + δ := by rw [← dist_eq_norm]; exact add_lt_add_of_le_of_lt (hmemK.1 hx).1 hxy
    have hIu : I ∈ upperSemicircle := ⟨norm_I, by simp⟩
    have hIK : I ∈ upperHalfBall := hmemK.2 ⟨norm_I.le, by simp⟩
    obtain ⟨y, hyC, hyV, hyi⟩ : ∃ y, 0 < C y ∧ y ∈ V ∧ 0 < y.im := by
      by_contra! h
      refine hCd (IsLocalMax.fderiv_eq_zero ?_)
      filter_upwards [hV.mem_nhds (hKV hIK), (isOpen_lt continuous_const continuous_im).mem_nhds
        (show (0 : ℝ) < I.im by simp)] with y hy hyi
      rw [hsemi I hIu]
      exact not_lt.1 fun hlt => (h y hlt hy).not_gt hyi
    have hy1 : 1 < ‖y‖ := not_le.1 fun h =>
      ((hK y (hmemK.2 ⟨h, hyi.le⟩)).2.1).not_gt hyC
    exact pos_of_isPreconnected hRc (hC.continuousOn.mono fun v hv => hVS (hR v hv).1) hne
      (hmem y hyV hyi.le hy1) hyC z (hmem z hz hi hn)
  refine ⟨δ, hδ, hVS, fun z hz => ⟨⟨⟨fun h => ?_, hup z hz⟩, hzero z hz, hax z hz⟩, fun hi => ?_⟩⟩
  · by_contra! hle
    rcases hle.eq_or_lt with e | e
    · exact h.ne' (hax z hz e)
    · exact h.not_gt (hdown z hz e)
  · rcases le_or_gt ‖z‖ 1 with h | h
    · have hz' := hK z (hmemK.2 ⟨h, hi⟩)
      exact ⟨iff_of_false hz'.2.1.not_gt h.not_gt,
        hz'.2.2.2, fun h1 => hsemi z ⟨h1, hi⟩⟩
    · exact ⟨iff_of_true (hout z hz hi h) h, iff_of_false (hout z hz hi h).ne' h.ne'⟩

end Canon.PlaneCurves

end
