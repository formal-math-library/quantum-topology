/-
The longitude of a frame with an angle as a gate.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.UnitsPair
import Canon.Lemmas.FloerAnalysis.BP.GenericShear
import Canon.Lemmas.Sutured.CountedSpinc.Bands
import Canon.Lemmas.FloerAnalysis.IND.RegionDefining
import Canon.Lemmas.FloerAnalysis.BP.CircleCollar
import Canon.Lemmas.FloerAnalysis.SURG.TriangleCrossing
import Canon.Lemmas.RefinedNotions.OpenBookClass.KeptTuples
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.FrameAngle

/-!
# The longitude of a frame as a gate

The angle of a frame cuts its surface along the longitude and a lower circle.  The other lower
circles pass from one part to the other only through the longitude, and not where it crosses the
band of the meridian.

## Main result

* `RefinedNotions.exists_isGate_long`: the rest of the longitude is a gate.
-/

open Set Filter Topology Function HeegaardFloer FloerAnalysis Manifold3 FloerAnalysis.Surgery
open FloerAnalysis.Isotopy (IsBand)
open FurtherProofs.ContactClass (IsFrameAngle)
open scoped Manifold ContDiff Real

namespace RefinedNotions

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]

/-- A curve that crosses the real axis of a disc from below is below it before and above it
afterwards. -/
theorem eventually_im_of_isDisc {ψ : ℂ → S} {O : Set ℂ} (h : BP.IsDisc ψ O) {z₀ : ℂ} (hz₀ : z₀ ∈ O)
    {f : ℝ → S} {s₀ : ℝ} (hf : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 f s₀) (h0 : f s₀ = ψ z₀)
    (hpos : 0 < signedArea (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z₀ (1 : ℂ)) (curveVelocity f s₀)) :
    ∀ᶠ s in 𝓝[≠] s₀, ∃ z ∈ O, ψ z = f s ∧ 0 < (z.im - z₀.im) * (s - s₀) := by
  have hloc := h.isLocalDiffeomorphAt hz₀
  set q : ℝ → ℂ := fun s => hloc.localInverse (f s) with hq
  have hsrc : f s₀ ∈ hloc.localInverse.source := h0 ▸ hloc.localInverse_mem_source
  have hqs : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 q s₀ :=
    ((hloc.contmdiffOn_localInverse.contMDiffAt
      (hloc.localInverse_open_source.mem_nhds hsrc)).of_le (by simp)).comp s₀ hf
  have hq0 : q s₀ = z₀ := by
    rw [hq]
    simp only
    rw [h0]
    exact hloc.localInverse_eqOn_left hloc.localInverse_mem_target
  have hqd : HasDerivAt q (deriv q s₀) s₀ :=
    ((contMDiffAt_iff_contDiffAt.1 hqs).differentiableAt (by simp)).hasDerivAt
  have hnear : f =ᶠ[𝓝 s₀] ψ ∘ q := by
    filter_upwards [hf.continuousAt.preimage_mem_nhds
      (hloc.localInverse_open_source.mem_nhds hsrc)] with s hs
    exact (hloc.localInverse_right_inv hs).symm
  let L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z₀
  have hv : curveVelocity f s₀ = L (deriv q s₀) := by
    have h1 := BP.curveVelocity_comp (Φ := ψ) (by
      rw [hq0]; exact h.mdifferentiableAt hz₀) hqd
    rw [hq0] at h1
    exact (BP.curveVelocity_congr hnear).trans h1
  have him : 0 < (deriv q s₀).im := by
    have h1 : 0 < signedArea (L 1) (L (deriv q s₀)) := hv ▸ hpos
    rw [BP.signedArea_map_eq] at h1
    simpa [signedArea] using pos_of_mul_pos_right h1 (h.det_pos z₀ hz₀).le
  have hd : HasDerivAt (fun s => (q s).im) (deriv q s₀).im s₀ :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt s₀ hqd
  have hslope := (hasDerivAt_iff_tendsto_slope.1 hd).eventually (lt_mem_nhds him)
  filter_upwards [hslope, hnear.filter_mono nhdsWithin_le_nhds,
    (hqs.continuousAt.preimage_mem_nhds (hq0.symm ▸ h.isOpen.mem_nhds hz₀) :
      q ⁻¹' O ∈ 𝓝 s₀) |> mem_nhdsWithin_of_mem_nhds, self_mem_nhdsWithin] with s h1 h2 h3 h4
  refine ⟨q s, h3, h2.symm, ?_⟩
  rw [slope_def_field, hq0] at h1
  have h5 : s - s₀ ≠ 0 := sub_ne_zero.2 h4
  rw [show ((q s).im - z₀.im) * (s - s₀) = ((q s).im - z₀.im) / (s - s₀) * (s - s₀) ^ 2 by
    field_simp]
  positivity

/-- The level of a point of the circle lies between two numbers if the point has an angle there. -/
theorem coreLevel_mem_Ioo_iff {s₀ a b : ℝ} (ha : s₀ - 2 * π ≤ a) (hb : b ≤ s₀) {u : Circle} :
    coreLevel s₀ u ∈ Ioo a b ↔ u ∈ Circle.exp '' Ioo a b := by
  refine ⟨fun h => ⟨_, h, exp_coreLevel s₀ u⟩, ?_⟩
  rintro ⟨q, hq, rfl⟩
  rwa [coreLevel_exp ⟨ha.trans hq.1.le, hq.2.trans_le hb⟩]

omit [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- A lower circle of a frame meets the longitude off the band of the meridian. -/
theorem exists_mem_Icc_of_long_mem {d : ℕ} {F : WindingFrame S d} {t : ℝ} (ht : 0 < t) (ht1 : t < 1)
    {u : Circle} (hu : F.long u ∈ circleSet F.lower) :
    ∃ θ ∈ Icc t (2 * π - t), Circle.exp θ = u := by
  have h := coreLevel_mem (2 * π) u
  have he := exp_coreLevel (2 * π) u
  refine ⟨_, ⟨?_, ?_⟩, he⟩ <;> by_contra! h1
  · have h2 : |coreLevel (2 * π) u| < 1 := abs_lt.2 ⟨by linarith [h.1], by linarith⟩
    rw [← he, F.isRadius.apply_exp _ h2] at hu
    exact F.notMem_lower h2 hu
  · have h2 : |coreLevel (2 * π) u - 2 * π| < 1 := abs_lt.2 ⟨by linarith, by linarith [h.2]⟩
    rw [← he, ← div_one (Circle.exp _), ← Circle.exp_two_pi, ← Circle.exp_sub,
      F.isRadius.apply_exp _ h2] at hu
    exact F.notMem_lower h2 hu

variable [RiemannSurface S]

/-- **The longitude is a gate.**  Let the angle of a frame be that of the longitude on the longitude
only.  Then the part of the longitude off the meridian is a gate of the set of the points with an
angle between this one and that of the lower circle `i₀`. -/
theorem exists_isGate_long {d : ℕ} {F : WindingFrame S d} {i₀ : Fin d} {A : C(S, Circle)}
    (hA : IsFrameAngle F i₀ A) (hlong : ∀ x, A x = Circle.exp F.s₀ ↔ x ∈ range F.long) {t : ℝ}
    (ht : 0 < t) (ht1 : t < 1) :
    ∃ (ψ : ℂ → S) (O : Set ℂ) (p q : ℝ),
      IsGate F.lower i₀ {x | coreLevel F.s₀ (A x) ∈ Ioo (F.s₀ - 2 * π) 0} ψ O p q ∧
      ψ p = F.band F.μ (F.s₀, -t) ∧ ψ q = F.band F.μ (F.s₀, t) ∧
      ψ '' segment ℝ (p : ℂ) q = (fun θ : ℝ => F.long (Circle.exp θ)) '' Icc t (2 * π - t) := by
  have : CompactSpace S := F.isOfType.compactSpace
  have hπ := Real.pi_gt_three
  have hL := F.isRadius
  have hfam : CurveFamily.IsCurveFamily fun _ : Fin 1 => F.long :=
    Diag.isCurveFamily_of_isSmoothEmbedding (fun _ => hL.isSmoothEmbedding)
      fun i j h => absurd (Subsingleton.elim i j) h
  have hlowc : IsClosed (range (F.lower i₀)) :=
    (isCompact_range (F.lower_isSmoothEmbedding i₀).contMDiff.continuous).isClosed
  obtain ⟨G, hG, hG0, hGpos, hGU, -⟩ := Sutured.CountedSpinc.exists_positive_bands hfam
    (fun _ => hL.isSmoothEmbedding.contMDiff) (fun k s => by
      rw [RegionIndex.curveVelocity_comp_exp (hfam.contMDiff k)]
      exact hfam.velocity_ne_zero k _) hlowc.isOpen_compl fun _ => by
        rintro _ ⟨u, rfl⟩
        exact hA.long_notMem u
  -- the band along the reversed longitude, as a disc
  set H := Isotopy.reverseBand (G 0) with hH
  have hHb : IsBand H := (hG 0).reverseBand
  have hHpos := (hG 0).isPositive_reverseBand.2 (hGpos 0)
  have hH0 : ∀ s, H (s, 0) = F.long (Circle.exp (-s)) := fun s => by
    rw [hH, Isotopy.reverseBand, Prod.neg_mk, neg_zero, hG0]
  set ψ : ℂ → S := fun z => H (z.re, 1 * z.im) with hψ
  set U : Set ℂ := Ioo (-(t / 2)) (2 * π - t / 2) ×ℂ Ioo (-1) 1 with hU
  have hdisc : BP.IsDisc ψ U :=
    FloerTheory.BorderedUniqueness.Lower.isDisc_band hHb hHpos one_pos
      (isOpen_Ioo.reProdIm isOpen_Ioo) (fun z hz => by
        rw [one_mul]
        exact abs_lt.2 hz.2) fun z hz z' hz' => abs_lt.2 ⟨by
          have := hz.1.1; have := hz'.1.2; linarith, by
          have := hz.1.2; have := hz'.1.1; linarith⟩
  have hψr : ∀ x : ℝ, ψ x = F.long (Circle.exp (-x)) := fun x => by
    simp only [hψ, Complex.ofReal_re, Complex.ofReal_im, mul_zero, hH0]
  have hmem : ∀ x ∈ Icc t (2 * π - t), (x : ℂ) ∈ U := fun x hx => by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show -(t / 2) < x
      linarith [hx.1]
    · show x < 2 * π - t / 2
      linarith [hx.2]
    · simp
  have hp : ψ t = F.band F.μ (F.s₀, -t) := by
    rw [hψr, hL.apply_exp _ (by rw [abs_neg, abs_of_pos ht]; exact ht1)]
  have hq : ψ ((2 * π - t : ℝ) : ℂ) = F.band F.μ (F.s₀, t) := by
    rw [hψr, show -(2 * π - t) = t - 2 * π by ring, Circle.exp_sub, Circle.exp_two_pi, div_one,
      hL.apply_exp _ (by rw [abs_of_pos ht]; exact ht1)]
  have hs₀ := hA.s₀_mem
  have hopen : ∀ a b : ℝ, IsOpen (Circle.exp '' Ioo a b) := fun a b =>
    Circle.isCoveringMap_exp.isOpenMap _ isOpen_Ioo
  have hdis : Disjoint (Circle.exp '' Ioo (F.s₀ - 2 * π) 0) (Circle.exp '' Ioo 0 F.s₀) :=
    disjoint_left.2 fun u h1 h2 => by
      rw [← coreLevel_mem_Ioo_iff le_rfl hs₀.1.le] at h1
      rw [← coreLevel_mem_Ioo_iff (by linarith [hs₀.2]) le_rfl] at h2
      exact lt_asymm h1.2 h2.1
  have hT : ∀ u : Circle, coreLevel F.s₀ u ∈ Ioo (F.s₀ - 2 * π) 0 ↔
      u ∈ Circle.exp '' Ioo (F.s₀ - 2 * π) 0 := fun u => coreLevel_mem_Ioo_iff le_rfl hs₀.1.le
  have h1T : ∀ u, A (F.lower i₀ u) ∉ Circle.exp '' Ioo (F.s₀ - 2 * π) 0 := fun u h => by
    rw [(hA.eq_one_iff _).2 (mem_range_self u), ← hT, ← Circle.exp_zero,
      coreLevel_exp ⟨by linarith [hs₀.2], hs₀.1⟩] at h
    exact h.2.false
  have hψv : ∀ x : ℝ, (x : ℂ) ∈ U → curveVelocity (fun y : ℝ => F.long (Circle.exp (-y))) x =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ x (1 : ℂ) := fun x hx => by
    rw [show (fun y : ℝ => F.long (Circle.exp (-y))) = ψ ∘ fun y : ℝ => (y : ℂ) from
      funext fun y => (hψr y).symm]
    exact BP.curveVelocity_comp (hdisc.mdifferentiableAt hx) Complex.ofRealCLM.hasDerivAt
  refine ⟨ψ, U, t, 2 * π - t, ⟨hdisc, by linarith, hmem, ?_, ?_, ?_, ?_, ?_, ?_⟩, hp, hq, ?_⟩
  · rw [hp]
    exact F.notMem_lower (by rw [abs_neg, abs_of_pos ht]; exact ht1)
  · rw [hq]
    exact F.notMem_lower (by rw [abs_of_pos ht]; exact ht1)
  · intro k θ x hx h
    have h1 : curveVelocity (fun y : ℝ => F.long (Circle.exp (-y))) x =
        -velocity F.long (Circle.exp (-x)) := by
      refine (curveVelocity_comp_real (γ := fun y => F.long (Circle.exp y)) (σ := fun y => -y)
        ((hfam.contMDiff 0).mdifferentiableAt one_ne_zero)
        differentiable_neg.differentiableAt).trans ?_
      rw [RegionIndex.curveVelocity_comp_exp (hfam.contMDiff 0), deriv_neg, neg_one_smul]
    rw [hψr] at h
    have h3 := F.long_transverse k _ _ h
    rw [← hψv x (hmem x hx), h1]
    intro h4
    apply h3
    simp [signedArea] at h4 ⊢
    linarith
  · -- the two sides of the longitude
    have hoff : ∀ z ∈ U, z.im ≠ 0 →
        A (ψ z) ∈ Circle.exp '' Ioo (F.s₀ - 2 * π) 0 ∪ Circle.exp '' Ioo 0 F.s₀ := by
      intro z hz h0
      have hl := coreLevel_mem F.s₀ (A (ψ z))
      have he := exp_coreLevel F.s₀ (A (ψ z))
      have him : |1 * z.im| < 1 := by
        rw [one_mul]
        exact abs_lt.2 hz.2
      have h1 : coreLevel F.s₀ (A (ψ z)) ≠ F.s₀ - 2 * π := fun e => by
        rw [e, Circle.exp_sub, Circle.exp_two_pi, div_one] at he
        obtain ⟨u, hu⟩ := (hlong _).1 he.symm
        obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
        rw [← neg_neg θ, ← hH0] at hu
        have := (hHb.injective (-θ, 0) (z.re, 1 * z.im) (by simp) him hu).1
        exact h0 (by simpa using this.symm)
      have h2 : coreLevel F.s₀ (A (ψ z)) ≠ 0 := fun e => by
        rw [e, Circle.exp_zero] at he
        exact hGU 0 (-(z.re, 1 * z.im)) (by simpa using him) ((hA.eq_one_iff _).1 he.symm)
      rcases h2.lt_or_gt with h | h
      · exact Or.inl ⟨_, ⟨lt_of_le_of_ne hl.1 h1.symm, h⟩, he⟩
      · exact Or.inr ⟨_, ⟨h, hl.2⟩, he⟩
    have hcont : Continuous fun z => A (ψ z) :=
      A.continuous.comp (hHb.contMDiff.continuous.comp (by fun_prop))
    have hcross : ∀ᶠ s in 𝓝[≠] F.s₀, ∃ z ∈ U, ψ z = F.band F.μ (s, 0) ∧
        0 < (z.im - (0 : ℂ).im) * (s - F.s₀) := by
      have h0 : ((0 : ℝ) : ℂ) ∈ U :=
        ⟨⟨by simpa using ht, by show (0 : ℝ) < 2 * π - t / 2; linarith⟩, by simp⟩
      have hμ := (F.isBand F.μ).contMDiff
      rw [Complex.ofReal_zero] at h0
      refine eventually_im_of_isDisc hdisc h0 ?_ ?_ ?_
      · exact ((hμ.comp (contMDiff_id.prodMk_space contMDiff_const)).of_le (by simp)) _
      · rw [← Complex.ofReal_zero, hψr, hL.apply_exp _ (by simp), neg_zero]
      · have h1 := hψv 0 (by rwa [Complex.ofReal_zero])
        rw [Complex.ofReal_zero] at h1
        rw [← h1]
        let D : ℝ × ℝ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (F.band F.μ) (F.s₀, 0)
        have hD := (hμ (F.s₀, 0)).mdifferentiableAt (by simp)
        have e1 : curveVelocity (fun y : ℝ => F.long (Circle.exp (-y))) 0 = D (0, -1) := by
          have h2 := curveVelocity_comp (G := F.band F.μ) (q := fun y => (F.s₀, -y)) (v := (0, -1))
            (c := fun y : ℝ => F.long (Circle.exp (-y))) (θ := 0) (by simpa using hD)
            ((hasDerivAt_const _ _).prodMk (hasDerivAt_neg 0)) (by
              filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by simp) one_pos] with y hy
              exact hL.apply_exp _ (by rw [abs_neg]; exact abs_lt.2 hy))
          rw [neg_zero] at h2
          exact h2
        have e2 : curveVelocity (fun s : ℝ => F.band F.μ (s, 0)) F.s₀ = D (1, 0) :=
          curveVelocity_comp (q := fun s => (s, 0)) hD
            ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _)) (Eventually.of_forall fun _ => rfl)
        have h3 : 0 < signedArea (D (1, 0)) (D (0, 1)) := F.band_pos F.μ (F.s₀, 0) (by simp)
        rw [e1, e2, show ((0 : ℝ), (-1 : ℝ)) = -((0 : ℝ), (1 : ℝ)) by simp, map_neg]
        refine h3.trans_eq ?_
        simp only [signedArea, Complex.neg_re, Complex.neg_im]
        ring
    have hband : ∀ s, A (F.band F.μ (s, 0)) = Circle.exp s := fun s => by
      rw [← F.core_exp, hA.core_self]
    have hhalf : ∀ a b : ℝ, IsPreconnected (Ioo (-(t / 2)) (2 * π - t / 2) ×ℂ Ioo a b) :=
      fun a b => (((convex_Ioo _ _).linear_preimage Complex.reLm).inter
        ((convex_Ioo _ _).linear_preimage Complex.imLm)).isPreconnected
    have hup : ∀ z ∈ Ioo (-(t / 2)) (2 * π - t / 2) ×ℂ Ioo (0 : ℝ) 1,
        A (ψ z) ∈ Circle.exp '' Ioo (F.s₀ - 2 * π) 0 := by
      obtain ⟨s, ⟨z, hz, hzs, him⟩, hs⟩ := ((hcross.filter_mono (nhdsGT_le_nhdsNE _)).and
        (Ioo_mem_nhdsGT hs₀.2)).exists
      have hz0 : 0 < z.im := by
        simpa using pos_of_mul_pos_left him (sub_pos.2 hs.1).le
      have h1 := (hhalf 0 1).image _ hcont.continuousOn |>.subset_left_of_subset_union
        (hopen _ _) (hopen _ _) hdis ?_ ?_
      · exact fun z hz => h1 (mem_image_of_mem _ hz)
      · rintro _ ⟨z, hz, rfl⟩
        exact hoff z ⟨hz.1, ⟨by linarith [hz.2.1], hz.2.2⟩⟩ hz.2.1.ne'
      · refine ⟨_, mem_image_of_mem _ ⟨hz.1, hz0, hz.2.2⟩, s - 2 * π, ⟨by linarith [hs.1],
          by linarith [hs.2]⟩, ?_⟩
        rw [hzs, hband, Circle.exp_sub, Circle.exp_two_pi, div_one]
    have hdown : ∀ z ∈ Ioo (-(t / 2)) (2 * π - t / 2) ×ℂ Ioo (-1 : ℝ) 0,
        A (ψ z) ∈ Circle.exp '' Ioo 0 F.s₀ := by
      obtain ⟨s, ⟨z, hz, hzs, him⟩, hs⟩ := ((hcross.filter_mono (nhdsLT_le_nhdsNE _)).and
        (Ioo_mem_nhdsLT hs₀.1)).exists
      have hz0 : z.im < 0 := by
        have := neg_of_mul_pos_left him (sub_neg.2 hs.2).le
        simpa using this
      have h1 := (hhalf (-1) 0).image _ hcont.continuousOn |>.subset_right_of_subset_union
        (hopen _ _) (hopen _ _) hdis ?_ ?_
      · exact fun z hz => h1 (mem_image_of_mem _ hz)
      · rintro _ ⟨z, hz, rfl⟩
        exact hoff z ⟨hz.1, ⟨hz.2.1, by linarith [hz.2.2]⟩⟩ hz.2.2.ne
      · exact ⟨_, mem_image_of_mem _ ⟨hz.1, hz.2.1, hz0⟩, s, hs, by rw [hzs, hband]⟩
    intro z hz
    refine (hT _).trans ?_
    rcases lt_trichotomy z.im 0 with h | h | h
    · exact iff_of_false (disjoint_right.1 hdis (hdown z ⟨hz.1, hz.2.1, h⟩)) h.not_gt
    · refine iff_of_false (fun h1 => ?_) h.not_gt
      have h2 : A (ψ z) = Circle.exp (F.s₀ - 2 * π) := by
        rw [Circle.exp_sub, Circle.exp_two_pi, div_one, hlong]
        exact ⟨Circle.exp (-z.re), by simp only [hψ, h, mul_zero, hH0]⟩
      rw [← hT, h2, coreLevel_exp ⟨le_rfl, by linarith⟩] at h1
      exact h1.1.false
    · exact iff_of_true (hup z ⟨hz.1, h, hz.2.2⟩) h
  · refine disjoint_left.2 ?_
    rintro _ hx ⟨u, rfl⟩
    exact h1T u ((hT _).1 hx)
  · intro k θ hθ
    have hcont : Continuous fun θ => A (F.lower k (Circle.exp θ)) := A.continuous.comp
      ((F.lower_isSmoothEmbedding k).contMDiff.continuous.comp Circle.exp.continuous)
    have hl := coreLevel_mem F.s₀ (A (F.lower k (Circle.exp θ)))
    have he := exp_coreLevel F.s₀ (A (F.lower k (Circle.exp θ)))
    have h1 : coreLevel F.s₀ (A (F.lower k (Circle.exp θ))) ≠ F.s₀ - 2 * π := fun e => by
      -- a lower circle meets the longitude off the meridian
      rw [e, Circle.exp_sub, Circle.exp_two_pi, div_one] at he
      obtain ⟨u, hu⟩ := (hlong _).1 he.symm
      obtain ⟨y, hy, rfl⟩ := exists_mem_Icc_of_long_mem ht ht1 (mem_iUnion.2 ⟨k, _, hu.symm⟩)
      exact hθ (2 * π - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩ (by
        rw [hψr, neg_sub, Circle.exp_sub, Circle.exp_two_pi, div_one, hu])
    rcases lt_trichotomy (coreLevel F.s₀ (A (F.lower k (Circle.exp θ)))) 0 with h | h | h
    · have h2 : A (F.lower k (Circle.exp θ)) ∈ Circle.exp '' Ioo (F.s₀ - 2 * π) 0 :=
        (hT _).1 ⟨lt_of_le_of_ne hl.1 h1.symm, h⟩
      filter_upwards [hcont.continuousAt.preimage_mem_nhds ((hopen _ _).mem_nhds h2)] with θ' h3
      exact iff_of_true ((hT _).2 h3) ((hT _).2 h2)
    · rw [h, Circle.exp_zero] at he
      obtain ⟨u, hu⟩ := (hA.eq_one_iff _).1 he.symm
      obtain rfl : k = i₀ := by
        by_contra hk
        exact disjoint_left.1 (F.lower_disjoint hk) (mem_range_self _) ⟨u, hu⟩
      exact Eventually.of_forall fun θ' => iff_of_false (fun h' => h1T _ ((hT _).1 h'))
        fun h' => h1T _ ((hT _).1 h')
    · have h2 : A (F.lower k (Circle.exp θ)) ∈ Circle.exp '' Ioo 0 F.s₀ := ⟨_, ⟨h, hl.2⟩, he⟩
      filter_upwards [hcont.continuousAt.preimage_mem_nhds ((hopen _ _).mem_nhds h2)] with θ' h3
      exact iff_of_false (fun h' => disjoint_left.1 hdis ((hT _).1 h') h3)
        fun h' => disjoint_left.1 hdis ((hT _).1 h') h2
  · have hseg : segment ℝ ((t : ℝ) : ℂ) ((2 * π - t : ℝ) : ℂ) =
        (fun x : ℝ => (x : ℂ)) '' Icc t (2 * π - t) := by
      rw [← segment_eq_Icc (by linarith)]
      exact (image_segment ℝ Complex.ofRealCLM.toLinearMap.toAffineMap _ _).symm
    rw [hseg, image_image]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨2 * π - x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, ?_⟩
      simp only [hψr, Circle.exp_sub, Circle.exp_two_pi, Circle.exp_neg, one_div]
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨2 * π - x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, ?_⟩
      simp only [hψr, neg_sub, Circle.exp_sub, Circle.exp_two_pi, div_one]

end RefinedNotions
