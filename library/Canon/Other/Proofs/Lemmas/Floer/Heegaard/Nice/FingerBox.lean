import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.AxisChart
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.EdgeMap
import Canon.Other.Proofs.Lemmas.Manifold.Circle.Classification
import Canon.Other.Proofs.Lemmas.Manifold.InverseWithin

/-!
# A box about a point of an edge

About a point of a circle off the crossings there is a positive chart in which the circle is the
first axis, the other curves are absent and a given side is the upper one.

## Main results

* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.exists_boxChart`.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon.Floer.Heegaard.CurveSystem.CurveFrame

open Nice

open Examples (E2)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {m k : ℕ} {H : CurveSystem S m k}
  {o : ManifoldOrientation (𝓡 2) S} (F : H.CurveFrame o)

/-- A chart about a point of an edge in which the circle is the first axis, with the side of a
given region upward: it is the band, turned by a half turn if the side is the lower one. -/
theorem exists_boxChart {a : Bool} {i : Fin m} {u : ℝ} (hu : u ∉ F.times a i) {v : Bool}
    {R : H.Region} (hR : F.SideMem a i u v R) {U : Set S} (hU : IsOpen U)
    (huU : F.core a i u ∈ U) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ε : ℝ) (c : OpenPartialHomeomorph S E2), 0 < ε ∧ ε ≤ δ ∧ IsPositiveChart o c ∧
      c.target = {w | |w 0| < ε ∧ |w 1| < ε} ∧ c.source ⊆ U ∧
      (∀ z ∈ c.source, (z ∈ H.circleUnion a ↔ c z 1 = 0) ∧ z ∉ H.circleUnion !a) ∧
      (∀ w ∈ c.target, c.symm w = F.band a i (u + sgn v * w 0, sgn v * w 1)) ∧
      ∀ z ∈ c.source, 0 < c z 1 → z ∈ H.regionSet R := by
  obtain ⟨ε₀, hε₀, hbox⟩ := F.exists_box hu hU huU
  set ε := min (min ε₀ δ) (1 / 4)
  have hε : 0 < ε := lt_min (lt_min hε₀ hδ) (by norm_num)
  have hεb : ε ≤ ε₀ := (min_le_left _ _).trans (min_le_left _ _)
  set L : E2 → ℝ × ℝ := fun w => (u + sgn v * w 0, sgn v * w 1)
  have habs : ∀ x, |sgn v * x| = |x| := fun x => by cases v <;> simp
  have hL : ContDiff ℝ ∞ L :=
    ((contDiff_const.add
        (contDiff_const.mul (contDiff_piLp_apply (p := 2) (i := (0 : Fin 2))))).prodMk
      (contDiff_const.mul (contDiff_piLp_apply (p := 2) (i := (1 : Fin 2)))))
  set G : E2 → S := F.band a i ∘ L with hG
  have hGs : ContMDiff (𝓡 2) (𝓡 2) ∞ G :=
    (F.isOrientedBand a i).1.contMDiff.comp hL.contMDiff
  set A : E2 →L[ℝ] ℝ × ℝ := sgn v • (pairEquiv : E2 →L[ℝ] ℝ × ℝ) with hA
  have hLd : ∀ w, HasFDerivAt L A w := fun w => by
    have h := (A.hasFDerivAt (x := w)).const_add ((u, 0) : ℝ × ℝ)
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    simp [L, A]
  have hcomp : ∀ w, mfderiv (𝓡 2) (𝓡 2) G w =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (F.band a i) (L w)).comp A := fun w => by
    rw [hG, mfderiv_comp w ((F.isOrientedBand a i).1.contMDiff.mdifferentiableAt (by simp))
      (hL.contMDiff.mdifferentiableAt (n := ∞) (by simp)), mfderiv_eq_fderiv, (hLd w).fderiv]
    rfl
  have hAb : Bijective A :=
    (Homeomorph.smulOfNeZero (sgn v) (by cases v <;> simp)).bijective.comp pairEquiv.bijective
  have hGb : ∀ w, Bijective (mfderiv (𝓡 2) (𝓡 2) G w) := fun w => by
    rw [hcomp]
    exact ((F.isOrientedBand a i).1.bijective_mfderiv (L w)).comp hAb
  set B : Set E2 := {w | |w 0| < ε ∧ |w 1| < ε} with hBdef
  have hBo : IsOpen B :=
    (isOpen_lt (continuous_abs.comp (PiLp.continuous_apply 2 _ 0)) continuous_const).inter
      (isOpen_lt (continuous_abs.comp (PiLp.continuous_apply 2 _ 1)) continuous_const)
  have hinj : InjOn G B := fun w hw w' hw' h => by
    obtain ⟨h1, n, hn⟩ := F.eq_of_band_eq h
    have hq : ε ≤ 1 / 4 := min_le_right _ _
    have ha := abs_lt.1 ((habs (w 0)).symm ▸ hw.1)
    have hb := abs_lt.1 ((habs (w' 0)).symm ▸ hw'.1)
    obtain rfl : n = 0 := by
      have h₁ : (n : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
      have h₂ : (((-1 : ℤ)) : ℝ) < n := by push_cast; linarith
      rw [Int.cast_lt] at h₁ h₂
      omega
    have hs : sgn v ≠ 0 := by cases v <;> simp
    ext l; fin_cases l
    · exact (mul_left_cancel₀ hs (by simpa using hn)).symm
    · exact mul_left_cancel₀ hs (by simpa using h1)
  have hopen : IsOpenMap G := (isLocalDiffeomorph_of_bijective_mfderiv hGs hGb).isOpenMap
  let P : OpenPartialHomeomorph E2 S :=
    OpenPartialHomeomorph.ofContinuousOpen (hinj.toPartialEquiv G B)
      hGs.continuous.continuousOn hopen hBo
  have hPt : P.target = G '' B := rfl
  have hbox' : ∀ w ∈ B, G w ∈ U ∩ F.avoid a i := fun w ⟨h0, h1⟩ =>
    hbox _ _ (by rw [add_sub_cancel_left, habs]; exact h0.trans_le hεb)
      (by rw [habs]; exact h1.trans_le hεb)
  have hcirc : ∀ w ∈ B, (G w ∈ H.circleUnion a ↔ w 1 = 0) ∧ G w ∉ H.circleUnion !a := by
    intro w hw
    refine ⟨⟨fun h => by_contra fun h1 => ?_, fun h => ?_⟩,
      fun h => (hbox' w hw).2 (Or.inl h)⟩
    · exact ((mem_complement_iff a).1 (F.band_mem_complement
        (mul_ne_zero (by cases v <;> simp) h1) (hbox' w hw).2)).1 h
    · show F.band a i (u + sgn v * w 0, sgn v * w 1) ∈ _
      rw [h, mul_zero]
      exact F.core_mem_circleUnion a i _
  have hchart : P.symm ∈ IsManifold.maximalAtlas (𝓡 2) ∞ S := by
    refine P.symm.mem_maximalAtlas_of_contMDiffOn ?_ hGs.contMDiffOn
    exact contMDiffOn_of_rightInvOn hBo P.open_target hGs.contMDiffOn P.continuousOn_symm
      (fun z hz => P.map_target hz) (fun z hz => P.right_inv hz) fun z _ => hGb _
  have hpos : IsPositiveChart o P.symm := by
    refine ⟨hchart, fun z hz => ?_⟩
    have hw : P.symm z ∈ B := P.map_target hz
    have hGw : G (P.symm z) = z := P.right_inv hz
    have hAo : PreservesOrientation A.toLinearMap (euclideanOrientation 2) pairOrientation := by
      have hs : PreservesOrientation (sgn v • ContinuousLinearMap.id ℝ E2).toLinearMap
          (euclideanOrientation 2) (euclideanOrientation 2) := by
        rw [preservesOrientation_self_iff_det_pos]
        rw [show (sgn v • ContinuousLinearMap.id ℝ E2).toLinearMap =
          sgn v • (LinearMap.id : E2 →ₗ[ℝ] E2) from rfl]
        rw [LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin, mul_one]
        cases v <;> simp
      have := hs.comp (preservesOrientation_push pairEquiv.toLinearEquiv (euclideanOrientation 2))
      convert this using 1
      · refine LinearMap.ext fun w => ?_
        simp [hA]
      · rfl
    have hG' : PreservesOrientation (differential (𝓡 2) (𝓡 2) G (P.symm z)).toLinearMap
        (euclideanOrientation 2) (o.orient z) := by
      have h2 := hAo.comp ((F.isOrientedBand a i).2 (L (P.symm z)))
      show PreservesOrientation (mfderiv (𝓡 2) (𝓡 2) G (P.symm z)).toLinearMap _ _
      rw [hcomp]
      have e : o.orient z = o.orient (F.band a i (L (P.symm z))) := congrArg o.orient hGw.symm
      rw [e]
      exact h2
    refine hG'.of_comp_right ?_
    have hid : (differential (𝓡 2) (𝓡 2) P.symm z).comp
        (differential (𝓡 2) (𝓡 2) G (P.symm z)) = ContinuousLinearMap.id ℝ E2 := by
      have hd : MDifferentiableAt (𝓡 2) (𝓡 2) P.symm (G (P.symm z)) := by
        rw [hGw]
        exact (contMDiffAt_of_mem_maximalAtlas hchart hz).mdifferentiableAt (by simp)
      have h := mfderiv_comp (P.symm z) hd (hGs.mdifferentiableAt (by simp))
      have he : P.symm ∘ G =ᶠ[𝓝 (P.symm z)] id := by
        filter_upwards [hBo.mem_nhds hw] with x hx
        exact P.left_inv hx
      rw [he.mfderiv_eq, mfderiv_id, hGw] at h
      exact h.symm
    rw [← ContinuousLinearMap.toLinearMap_comp, hid]
    exact (preservesOrientation_self_iff_det_pos _ (euclideanOrientation 2)).2 (by simp)
  refine ⟨ε, P.symm, hε, (min_le_left _ _).trans (min_le_right _ _), hpos, rfl, ?_,
    fun z hz => ?_, fun w _ => rfl, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact (hbox' w hw).1
  · have hw : P.symm z ∈ B := P.map_target hz
    have h := hcirc _ hw
    rwa [show G (P.symm z) = z from P.right_inv hz] at h
  · intro z hz hz1
    have hw : P.symm z ∈ B := P.map_target hz
    set T := G '' {w | |w 0| < ε ∧ 0 < w 1 ∧ w 1 < ε}
    have hT : IsPreconnected T := by
      refine IsPreconnected.image ?_ _ hGs.continuous.continuousOn
      have : {w : E2 | |w 0| < ε ∧ 0 < w 1 ∧ w 1 < ε} =
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 0).toLinearMap ⁻¹' Ioo (-ε) ε ∩
            (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 1).toLinearMap ⁻¹' Ioo 0 ε := by
        ext w; simp [abs_lt]
      rw [this]
      exact (((convex_Ioo (-ε) ε).linear_preimage _).inter
        ((convex_Ioo (0 : ℝ) ε).linear_preimage _)).isPreconnected
    have hsub : T ⊆ H.complement := by
      rintro _ ⟨w, ⟨h0, h1, h2⟩, rfl⟩
      exact F.band_mem_complement (mul_ne_zero (by cases v <;> simp) h1.ne')
        (hbox' w ⟨h0, by rwa [abs_of_pos h1]⟩).2
    obtain ⟨w, hwR, hw0, hwε⟩ := (hR.and (Ioo_mem_nhdsGT hε)).exists
    have hmem : F.band a i (u, sgn v * w) ∈ T :=
      ⟨!₂[0, w], ⟨by simpa using hε, by simpa using hw0, by simpa using hwε⟩, by simp [hG, L]⟩
    exact subset_regionSet_of_isPreconnected hT hsub hmem hwR
      ⟨P.symm z, ⟨hw.1, hz1, (abs_lt.1 hw.2).2⟩, P.right_inv hz⟩

end Canon.Floer.Heegaard.CurveSystem.CurveFrame

end
