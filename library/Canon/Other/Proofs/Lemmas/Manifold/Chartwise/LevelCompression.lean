import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.EndSlab
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LoopBridge.LevelDisc
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.SmoothDiscChart

/-!
# Compressing a regular level inside an open set

An essential loop of a regular level in an open set of a smooth 3-manifold which bounds a disc in
the upper side gives a compressing disc there, and the function can be changed on a compact part
of the open set so that its zeros become the compressed level.

## Main results

* `Canon.IsCompressionChart.exists_compressed_function`: the compressed level of a given chart;
* `Canon.exists_compressed_level`: the compression.
-/

noncomputable section

open Set Filter Metric Topology
open scoped Manifold ContDiff

namespace Canon

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- Where a function is non-negative in a compression chart exactly over the disc, it can be
changed on a compact part of the chart, between its values and those of the reversed compression
function, so that its zeros are regular and are the compressed level. -/
theorem IsCompressionChart.exists_compressed_function {W : Set N} (hW : IsOpen W) {H : N → ℝ}
    (hH : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ H W)
    (hreg : ∀ x ∈ W, H x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H x ≠ 0)
    {c : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × ℝ) N} {f : N → ℝ}
    (hc : letI := spaceHalfCharts N; IsCompressionChart {x | x ∈ W ∧ H x = 0} c)
    (hf : letI := spaceHalfCharts N; IsCompressionFunction c f) (hcW : c.target ⊆ W)
    (hcH : ∀ p ∈ c.source, 0 ≤ H (c p) ↔ ‖p.1‖ ≤ 1) :
    ∃ (H' : N → ℝ) (K : Set N), IsCompact K ∧ K ⊆ c.target ∧ EqOn H' H Kᶜ ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ H' W ∧
      (∀ x ∈ W, H' x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H' x ≠ 0) ∧
      {x | x ∈ W ∧ H' x = 0} = compressed {x | x ∈ W ∧ H x = 0} c ∧
      ∀ x, H' x ∈ uIcc (H x) (-f x) := by
  classical
  let := spaceHalfCharts N
  have := isManifold_spaceHalfCharts N
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  have hbd : (𝓡∂ 3).boundary N = ∅ := boundary_halfSpaceChartedSpace (𝓡 3) _
  -- the changed function
  set D : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := ball 0 (3 / 2) ×ˢ Ioo (-(7 / 8)) (7 / 8)
  set K₀ : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := closedBall 0 1 ×ˢ Icc (-(13 / 16)) (13 / 16)
  set K₁ : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    closedBall 0 (3 / 2) ×ˢ Icc (-(7 / 8)) (7 / 8)
  have hK₁ : K₁ ⊆ c.source := fun p hp => hc.mem_source
    (lt_of_le_of_lt (mem_closedBall_zero_iff.1 hp.1) (by norm_num))
    (lt_of_le_of_lt (abs_le.2 hp.2) (by norm_num))
  have hDK : D ⊆ K₁ := prod_mono ball_subset_closedBall Ioo_subset_Icc_self
  have hK₀D : K₀ ⊆ D := fun p hp => ⟨mem_ball_zero_iff.2
    (lt_of_le_of_lt (mem_closedBall_zero_iff.1 hp.1) (by norm_num)),
    abs_lt.1 (lt_of_le_of_lt (abs_le.2 hp.2) (by norm_num))⟩
  have hK₁c : IsCompact (c '' K₁) :=
    ((isCompact_closedBall _ _).prod isCompact_Icc).image_of_continuousOn (c.continuousOn.mono hK₁)
  have hK₀c : IsCompact (c '' K₀) := ((isCompact_closedBall _ _).prod isCompact_Icc
    ).image_of_continuousOn (c.continuousOn.mono ((hK₀D.trans hDK).trans hK₁))
  have hDo : IsOpen (c '' D) :=
    c.isOpen_image_of_subset_source (isOpen_ball.prod isOpen_Ioo) (hDK.trans hK₁)
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) (𝓡 3)
    hDo.isClosed_compl hK₀c.isClosed
    (disjoint_left.2 fun x hx hx' => hx (image_mono hK₀D hx'))
  have hfs : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ f c.target :=
    hf.smooth.comp (contMDiff_id_to_halfSpace _ _).contMDiffOn fun _ h => h
  -- outside the middle the two functions have the same sign
  have hsign : ∀ p ∈ c.source, p ∉ K₀ →
      (0 < H (c p) ↔ f (c p) < 0) ∧ (H (c p) = 0 ↔ f (c p) = 0) := by
    intro p hp hpK
    have h0 : H (c p) = 0 ↔ ‖p.1‖ = 1 :=
      ⟨fun h0 => (hc.mem_iff p hp).1 ⟨hcW (c.map_source hp), h0⟩,
        fun h1 => ((hc.mem_iff p hp).2 h1).2⟩
    have hle := compressionProfile.le_one p.2
    have hn := norm_nonneg p.1
    by_cases h1 : ‖p.1‖ ≤ 1
    · have ht : 13 / 16 < |p.2| :=
        not_le.1 fun ht => hpK ⟨mem_closedBall_zero_iff.2 h1, abs_le.1 ht⟩
      have he1 : compressionProfile p.2 = 1 := compressionProfile.eq_one (by linarith)
      have hge := (hcH p hp).2 h1
      rw [hf.eq_zero_iff p hp, he1, pow_eq_one_iff_of_nonneg hn two_ne_zero]
      refine ⟨⟨fun hpos => ?_, fun hneg => lt_of_le_of_ne hge fun heq => ?_⟩, h0⟩
      · have hlt : ‖p.1‖ < 1 := lt_of_le_of_ne h1 fun h => hpos.ne' (h0.2 h)
        refine lt_of_le_of_ne (not_lt.1 fun hf0 => ?_) fun hf0 => ?_
        · rw [hf.pos_iff p hp, he1] at hf0
          nlinarith
        · rw [hf.eq_zero_iff p hp, he1, pow_eq_one_iff_of_nonneg hn two_ne_zero] at hf0
          exact hlt.ne hf0
      · refine hneg.ne ((hf.eq_zero_iff p hp).2 ?_)
        rw [he1, h0.1 heq.symm, one_pow]
    · have hneg : H (c p) < 0 := not_le.1 fun h => h1 ((hcH p hp).1 h)
      have hfp : 0 < f (c p) := (hf.pos_iff p hp).2 (by nlinarith [not_le.1 h1])
      exact ⟨iff_of_false hneg.le.not_gt hfp.le.not_gt, iff_of_false hneg.ne hfp.ne'⟩
  let H' : N → ℝ := fun x => (1 - χ x) * H x + χ x * (-f x)
  have hoff : ∀ x ∉ c '' D, H' =ᶠ[𝓝 x] H := fun x hx => by
    filter_upwards [mem_nhdsSet_iff_forall.1 hχ0 x hx] with y hy
    simp [H', show χ y = 0 from hy]
  have hon : ∀ x ∈ c '' K₀, H' =ᶠ[𝓝 x] fun y => -f y := fun x hx => by
    filter_upwards [mem_nhdsSet_iff_forall.1 hχ1 x hx] with y hy
    simp [H', show χ y = 1 from hy]
  have hDt : c '' D ⊆ c.target := by
    rintro _ ⟨p, hp, rfl⟩
    exact c.map_source (hK₁ (hDK hp))
  have hzero : {x | x ∈ W ∧ H' x = 0} = compressed {x | x ∈ W ∧ H x = 0} c := by
    ext x
    by_cases hxt : x ∈ c.target
    · obtain ⟨p, hp, rfl⟩ : ∃ p ∈ c.source, c p = x :=
        ⟨c.symm x, c.map_target hxt, c.right_inv hxt⟩
      rw [IsCompressionChart.mem_compressed_iff hp, ← hf.eq_zero_iff p hp]
      refine ⟨fun h0 => ?_, fun h0 => ⟨hcW hxt, ?_⟩⟩
      · have h0' : (1 - χ (c p)) * H (c p) + χ (c p) * (-f (c p)) = 0 := h0.2
        by_cases hpK : p ∈ K₀
        · exact neg_eq_zero.1 ((hon _ ⟨p, hpK, rfl⟩).eq_of_nhds.symm.trans h0.2)
        · obtain ⟨hp1, hp2⟩ := hsign p hp hpK
          obtain ⟨hl, hr⟩ := hχ (c p)
          by_contra hf0
          have hH0 : H (c p) ≠ 0 := fun h => hf0 (hp2.1 h)
          rcases hH0.lt_or_gt with h | h
          · have hf' : 0 < f (c p) := lt_of_le_of_ne (not_lt.1 fun hn => (hp1.2 hn).not_gt h)
              (Ne.symm hf0)
            nlinarith [mul_nonneg hl hf'.le, mul_nonneg (sub_nonneg.2 hr) (neg_nonneg.2 h.le)]
          · have hf' := hp1.1 h
            nlinarith [mul_nonneg hl (neg_nonneg.2 hf'.le), mul_nonneg (sub_nonneg.2 hr) h.le]
      · by_cases hpK : p ∈ K₀
        · exact (hon _ ⟨p, hpK, rfl⟩).eq_of_nhds.trans (by simp [h0])
        · simp [H', h0, (hsign p hp hpK).2.2 h0]
    · rw [IsCompressionChart.mem_compressed_iff_of_notMem hxt]
      change x ∈ W ∧ H' x = 0 ↔ x ∈ W ∧ H x = 0
      rw [(hoff x fun hd => hxt (hDt hd)).eq_of_nhds]
  refine ⟨H', c '' K₁, hK₁c, fun x ⟨p, hp, hx⟩ => hx ▸ c.map_source (hK₁ hp),
    fun x hx => (hoff x fun hd => hx (image_mono hDK hd)).eq_of_nhds,
    fun x hx => ContMDiffAt.contMDiffWithinAt ?_, ?_, hzero, fun x => ?_⟩
  · by_cases hxD : x ∈ c '' D
    · exact ((contMDiffAt_const.sub χ.contMDiff.contMDiffAt).mul
        (hH.contMDiffAt (hW.mem_nhds hx))).add (χ.contMDiff.contMDiffAt.mul
          (contDiff_neg.contMDiff.contMDiffAt.comp x
            (hfs.contMDiffAt (c.open_target.mem_nhds (hDt hxD)))))
    · exact (hH.contMDiffAt (hW.mem_nhds hx)).congr_of_eventuallyEq (hoff x hxD)
  · intro x hx h0 hd
    by_cases hxD : x ∈ c '' D
    swap
    · rw [(hoff x hxD).mfderiv_eq] at hd
      rw [(hoff x hxD).eq_of_nhds] at h0
      exact hreg x hx h0 hd
    have hxt := hDt hxD
    have hzf : f x = 0 := by
      have hm : x ∈ {x | x ∈ W ∧ H' x = 0} := ⟨hx, h0⟩
      rw [hzero, ← c.right_inv hxt, IsCompressionChart.mem_compressed_iff (c.map_target hxt),
        ← hf.eq_zero_iff _ (c.map_target hxt), c.right_inv hxt] at hm
      exact hm
    obtain ⟨w, hw⟩ := hf.regular x hxt hzf
    obtain ⟨w₀, rfl⟩ := ((isLocalDiffeomorph_id_spaceHalfCharts N).mfderivToContinuousLinearEquiv
      (by simp) x).surjective w
    have hfd : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x w₀ ≠ (0 : ℝ) := fun h1 =>
      hw ((mfderiv_spaceHalfCharts_apply c.open_target hfs hxt w₀).symm.trans h1)
    have hfm : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x :=
      (hfs.contMDiffAt (c.open_target.mem_nhds hxt)).mdifferentiableAt (by simp)
    by_cases hxK : x ∈ c '' K₀
    · rw [(hon x hxK).mfderiv_eq, show (fun y => -f y) = -f from rfl, mfderiv_neg] at hd
      exact hfd (neg_eq_zero.1 (DFunLike.congr_fun hd w₀))
    -- near the point the functions have the same sign
    have hsg : ∀ᶠ y in 𝓝 x, 0 < H y → 0 < -f y := by
      filter_upwards [c.open_target.mem_nhds hxt, hK₀c.isClosed.isOpen_compl.mem_nhds hxK]
        with y hy hy' hpos
      rw [← c.right_inv hy] at hpos ⊢
      exact neg_pos.2 ((hsign _ (c.map_target hy) fun hm => hy' ⟨_, hm, c.right_inv hy⟩).1.1 hpos)
    have hzH : H x = 0 := by
      rw [← c.right_inv hxt] at hzf ⊢
      exact (hsign _ (c.map_target hxt) fun hm => hxK ⟨_, hm, c.right_inv hxt⟩).2.2 hzf
    have hHm : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) H x :=
      (hH.contMDiffAt (hW.mem_nhds hx)).mdifferentiableAt (by simp)
    have hlin : ∀ {u : N → ℝ}, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) u x →
        ∃ L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ, HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) u x L ∧
          ∀ v, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x v = L v := fun hu => ⟨_, hu.hasMFDerivAt, fun _ => rfl⟩
    obtain ⟨LH, hLH, hLH'⟩ := hlin hHm
    obtain ⟨Lf, hLf, hLf'⟩ := hlin hfm
    obtain ⟨Lχ, hLχ, -⟩ := hlin (χ.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
    have hD' : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) H' x ((1 - χ x) • LH - χ x • Lf) := by
      refine ((((hasMFDerivAt_const (1 : ℝ) x).sub hLχ).mul hLH).add
        (hLχ.mul hLf.neg)).congr_mfderiv ?_
      ext v
      change ((1 - χ x) * LH v + H x * (0 - Lχ v)) + (χ x * (-Lf v) + -f x * Lχ v) =
        (1 - χ x) * LH v - χ x * Lf v
      rw [hzH, hzf]
      ring
    have hzero' : ∀ v, (1 - χ x) * LH v - χ x * Lf v = 0 := fun v =>
      (DFunLike.congr_fun hD'.mfderiv v).symm.trans (DFunLike.congr_fun hd v)
    obtain ⟨hl, hr⟩ := hχ x
    rcases hr.eq_or_lt with h1 | h1
    · have h2 : Lf w₀ = 0 := by
        have := hzero' w₀
        rw [h1] at this
        linarith
      exact hfd ((hLf' w₀).trans h2)
    obtain ⟨v, hv⟩ : ∃ v, 0 < LH v := by
      by_contra! hall
      refine hreg x hx hzH (ContinuousLinearMap.ext fun (v : EuclideanSpace ℝ (Fin 3)) => ?_)
      have h1 := hall (-v)
      rw [map_neg] at h1
      have h2 : LH v = 0 := le_antisymm (hall v) (by linarith)
      exact (hLH' v).trans h2
    have hnn : Lf v ≤ 0 := by
      have h2 := mfderiv_nonneg_of_sign (f := H) (g := fun y => -f y) (x := x)
        (((contMDiffOn_spaceHalfCharts hH).contMDiffAt (hW.mem_nhds hx)).mdifferentiableAt
          (by simp))
        (((contMDiffOn_spaceHalfCharts hfs).contMDiffAt
          (c.open_target.mem_nhds hxt)).mdifferentiableAt (by simp)).neg hzH (by simp [hzf]) hsg
        (v :=
          (isLocalDiffeomorph_id_spaceHalfCharts N).mfderivToContinuousLinearEquiv (by simp) x v)
        (fun hb => absurd hb (by simp [hbd]))
        (lt_of_lt_of_eq hv ((hLH' v).symm.trans
          (mfderiv_spaceHalfCharts_apply hW hH hx v)))
      have h3 := mfderiv_spaceHalfCharts_apply c.open_target
        (f := fun y => -f y) (contDiff_neg.contMDiff.comp_contMDiffOn hfs) hxt v
      have h4 : (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => -f y) x v : ℝ) = -Lf v :=
        DFunLike.congr_fun hLf.neg.mfderiv v
      exact neg_nonneg.1 (show (0 : ℝ) ≤ -Lf v from le_of_le_of_eq h2 (h3.symm.trans h4))
    nlinarith [hzero' v, mul_pos (sub_pos.2 h1) hv, mul_nonneg hl (neg_nonneg.2 hnn)]
  · obtain ⟨hl, hr⟩ := hχ x
    rw [← segment_eq_uIcc]
    exact ⟨1 - χ x, χ x, sub_nonneg.2 hr, hl, sub_add_cancel _ _, rfl⟩

/-- A loop of a regular level in an open set, null-homotopic in the upper side and not in the
level, gives a compression chart in the open set, whose rim is such a loop, and a function with
regular zeros there, equal to the given one off a compact part of the chart, whose zeros are the
compressed level. -/
theorem exists_compressed_level {W : Set N} (hW : IsOpen W) {H : N → ℝ}
    (hH : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ H W)
    (hreg : ∀ x ∈ W, H x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H x ≠ 0)
    {F : EuclideanSpace ℝ (Fin 2) → N} (hF : ContinuousOn F (closedBall 0 1))
    (hFW : MapsTo F (closedBall 0 1) {x | x ∈ W ∧ 0 ≤ H x})
    (γ : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, {x // x ∈ W ∧ H x = 0}))
    (hγ : ∀ p, (γ p : N) = F p) (hnull : ¬ γ.Nullhomotopic) :
    letI := spaceHalfCharts N
    ∃ (c : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × ℝ) N) (f H' : N → ℝ) (K : Set N)
      (δ : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, {x // x ∈ W ∧ H x = 0})),
      IsCompressionChart {x | x ∈ W ∧ H x = 0} c ∧ IsCompressionFunction c f ∧ c.target ⊆ W ∧
      IsCompact K ∧ K ⊆ c.target ∧ EqOn H' H Kᶜ ∧ ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ H' W ∧
      (∀ x ∈ W, H' x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H' x ≠ 0) ∧
      {x | x ∈ W ∧ H' x = 0} = compressed {x | x ∈ W ∧ H x = 0} c ∧
      (∀ z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (δ z : N) = c ((z : EuclideanSpace ℝ (Fin 2)), 0)) ∧
      ¬ δ.Nullhomotopic := by
  classical
  let := spaceHalfCharts N
  have := isManifold_spaceHalfCharts N
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  have hbd : (𝓡∂ 3).boundary N = ∅ := boundary_halfSpaceChartedSpace (𝓡 3) _
  have hint : (𝓡∂ 3).interior N = univ := by
    rw [← (𝓡∂ 3).compl_boundary, hbd, compl_empty]
  obtain ⟨O, G, φ, δ, hO, hOW, hG, hφ, hφi, hrange, hrim, hdG, hind, hδφ, hδ⟩ :=
    exists_smooth_levelDisc hW hH hreg hF hFW γ hγ hnull
  have hHO : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ H O := hH.mono hOW
  have hφO : ∀ y ∈ range φ, y ∈ O := fun y hy => (hrange.le hy).1
  have hdH : ∀ x ∈ W, H x = 0 → ∃ v : EuclideanSpace ℝ (Fin 3),
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) H x v ≠ (0 : ℝ) := fun x hx h0 => by
    obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin 3),
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H x v ≠ (0 : ℝ) := by
      by_contra! hall
      exact hreg x hx h0 (ContinuousLinearMap.ext hall)
    exact ⟨_, fun h0 => hv ((mfderiv_spaceHalfCharts_apply hW hH hx v).trans h0)⟩
  obtain ⟨c, f, hc, hf, hcφ, hcH, hcO⟩ :=
    exists_compressionChart_of_levelDisc (S := {x | x ∈ W ∧ H x = 0}) hO (hint ▸ subset_univ _)
      (contMDiffOn_spaceHalfCharts hG) (contMDiffOn_spaceHalfCharts hHO)
      (fun x hx => ⟨fun hs => hs.2, fun h0 => ⟨hOW hx, h0⟩⟩) hφ hφi hrange hrim
      (fun y hy => by
        obtain ⟨v, hv⟩ := hdG y hy
        exact ⟨_, fun h0 => hv ((mfderiv_spaceHalfCharts_apply hO hG (hφO y hy) v).trans h0)⟩)
      (fun y hy h0 => hdH y (hOW (hφO y hy)) h0)
      (fun y hy h0 => by
        obtain ⟨v, hv0, hv⟩ := hind y hy h0
        exact ⟨_, (mfderiv_spaceHalfCharts_apply hO hHO (hφO y hy) v).symm.trans hv0,
          fun h1 => hv ((mfderiv_spaceHalfCharts_apply hO hG (hφO y hy) v).trans h1)⟩)
  obtain ⟨H', K, hK, hKc, hKH, hH', hreg', hzero, -⟩ :=
    hc.exists_compressed_function hW hH hreg hf (hcO.trans hOW) hcH
  exact ⟨c, f, H', K, δ, hc, hf, hcO.trans hOW, hK, hKc, hKH, hH', hreg', hzero,
    fun z => (hδφ z).trans (hcφ ⟨z, sphere_subset_closedBall z.2⟩).symm, hδ⟩

end Canon
