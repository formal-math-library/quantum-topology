/-
Fields on linear tubes and integrals over linear tubes.
-/
import Canon.Lemmas.Manifold.CoordinateMapIntegral
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.SeibergWitten.VortexLine.TubeFrame
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Fields on linear tubes

Periodic functions on the product of a line and the plane that vanish off a linear tube extend to
the manifold. Integrals over a tube are those over a period of the orbit and a disc.

## Main results

* `SeibergWitten.VortexLine.LinearTube.contMDiff_extend`: the extension is smooth.
* `SeibergWitten.VortexLine.LinearTube.integral_image`: the integrals.
-/

open Complex Manifold MeasureTheory
open scoped ContDiff Manifold Topology

noncomputable section

namespace SeibergWitten.VortexLine.LinearTube

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} (T : LinearTube e) {W : Type*}
  {d : ℝ} {p : ℝ × ℂ}

section Extend

variable [Zero W] {f : ℝ × ℂ → W}

/-- The extension of a periodic function has its values. -/
theorem extend_apply (hf : ∀ t z, f (t + T.period, z) = f (t, z)) (hp : ‖p.2‖ < T.radius) :
    T.extend f (T p) = f p := by
  have h : ∃ p' : ℝ × ℂ, ‖p'.2‖ < T.radius ∧ T p' = T p := ⟨p, hp, rfl⟩
  obtain ⟨h1, k, h2⟩ := (T.eq_iff _ _ h.choose_spec.1 hp).1 h.choose_spec.2
  have h3 : Function.Periodic (fun t => f (t, p.2)) T.period := fun t => hf t p.2
  rw [extend, dif_pos h]
  rw [show h.choose = (h.choose.1, p.2) from Prod.ext rfl h1]
  exact (h3.int_mul k h.choose.1).symm.trans (congrArg f (Prod.ext h2.symm rfl))

/-- The extension vanishes off the tube. -/
theorem extend_eq_zero {y : Y} (hy : y ∉ T.image T.radius) : T.extend f y = 0 :=
  dif_neg fun ⟨p, hp, h⟩ => hy ⟨p, hp, h⟩

end Extend

/-- The points of the tube at distance at most `d` from the orbit form a compact set. -/
theorem exists_isCompact (hd : d < T.radius) : ∃ K : Set Y, IsCompact K ∧ K ⊆ T.image T.radius ∧
    ∀ p : ℝ × ℂ, ‖p.2‖ ≤ d → T p ∈ K := by
  refine ⟨T '' Set.Icc 0 T.period ×ˢ Metric.closedBall 0 d, ?_, ?_, fun p hp => ?_⟩
  · refine (isCompact_Icc.prod (isCompact_closedBall 0 d)).image_of_continuousOn
      (T.contMDiffOn.continuousOn.mono fun p hp => ?_)
    exact (mem_closedBall_zero_iff.1 hp.2).trans_lt hd
  · exact Set.image_mono fun p hp => (mem_closedBall_zero_iff.1 hp.2).trans_lt hd
  · obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico T.period_pos p.1 0
    refine ⟨(p.1 + k • T.period, p.2), ⟨⟨hk.1, by simpa using hk.2.le⟩, by simpa using hp⟩, ?_⟩
    refine (T.eq_iff (p.1 + k • T.period, p.2) p (hp.trans_lt hd) (hp.trans_lt hd)).2
      ⟨rfl, -k, ?_⟩
    simp

variable [IsManifold (𝓡 3) ∞ Y]
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
include he

variable {T} in
/-- The coordinates of a tube are a local diffeomorphism. -/
theorem isLocalDiffeomorphAt (hp : ‖p.2‖ < T.radius) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ T p := by
  refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    (BoundarylessManifold.isInteriorPoint) ?_ ?_
  · filter_upwards [eventually_lt hp] with p' hp' using contMDiffAt hp'
  · exact (isInvertible_mfderiv (he := he) hp).bijective

/-- Tubes are open. -/
theorem isOpen_image (hd : d ≤ T.radius) : IsOpen (T.image d) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨p, hp : ‖p.2‖ < d, rfl⟩
  obtain ⟨Φ, h1, h2⟩ := isLocalDiffeomorphAt he (hp.trans_le hd)
  rw [h2 h1]
  refine Filter.mem_of_superset (Φ.toOpenPartialHomeomorph.image_mem_nhds h1
    (Filter.inter_mem (Φ.open_source.mem_nhds h1)
      ((isOpen_lt continuous_snd.norm continuous_const).mem_nhds hp))) ?_
  rintro _ ⟨p', h3, rfl⟩
  exact ⟨p', h3.2, h2 h3.1⟩

variable {T} in
/-- A function is smooth at a point of a tube if it is smooth in the coordinates. -/
theorem contMDiffAt_of_comp [NormedAddCommGroup W] [NormedSpace ℝ W] {f : Y → W}
    (hp : ‖p.2‖ < T.radius) (h : ContDiffAt ℝ ∞ (f ∘ T) p) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, W) ∞ f (T p) := by
  obtain ⟨Φ, h1, h2⟩ := isLocalDiffeomorphAt he hp
  have h3 : T p ∈ Φ.target := h2 h1 ▸ Φ.map_source h1
  have h4 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ Φ.invFun (T p) :=
    Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds h3)
  have h5 : Φ.invFun (T p) = p := by
    rw [h2 h1]
    exact Φ.left_inv h1
  refine (h.contMDiffAt.comp_of_eq h4 h5).congr_of_eventuallyEq ?_
  filter_upwards [Φ.open_target.mem_nhds h3] with y hy
  exact congrArg f ((h2 (Φ.map_target hy)).trans (Φ.right_inv hy)).symm

/-- **The extension of a function that vanishes near the boundary of the tube is smooth.** -/
theorem contMDiff_extend [T2Space Y] [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℝ × ℂ → W}
    (hf : ContDiff ℝ ∞ f) (hl : ∀ t z, f (t + T.period, z) = f (t, z)) (hd : d < T.radius)
    (h0 : ∀ p : ℝ × ℂ, d ≤ ‖p.2‖ → f p = 0) : ContMDiff (𝓡 3) 𝓘(ℝ, W) ∞ (T.extend f) := by
  intro y
  by_cases hy : y ∈ T.image T.radius
  · obtain ⟨p, hp, rfl⟩ := hy
    refine contMDiffAt_of_comp he hp (hf.contDiffAt.congr_of_eventuallyEq ?_)
    filter_upwards [eventually_lt hp] with p' hp' using T.extend_apply hl hp'
  · obtain ⟨K, h1, h2, h3⟩ := T.exists_isCompact hd
    have h4 : T.extend f =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [h1.isClosed.isOpen_compl.mem_nhds fun h => hy (h2 h)] with y' hy'
      by_cases h5 : y' ∈ T.image T.radius
      · obtain ⟨p, hp, rfl⟩ := h5
        rw [T.extend_apply hl hp]
        exact h0 p (le_of_not_ge fun h => hy' (h3 p h))
      · exact T.extend_eq_zero h5
    exact contMDiffAt_const.congr_of_eventuallyEq h4

variable {T} in
omit [IsManifold (𝓡 3) ∞ Y] he in
/-- The coordinate fields of the tube are the frame up to a shear. -/
theorem exists_shear : ∃ A : Y → Matrix (Fin 3) (Fin 3) ℝ, (∀ y, |(A y).det| = 1) ∧
    ∀ p : ℝ × ℂ, ‖p.2‖ < T.radius → ∀ i, mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T p
      (![(1, 0), (0, 1), (0, I)] i : ℝ × ℂ) = ∑ j, A (T p) i j • e j (T p) := by
  set N : ℝ × ℂ → Matrix (Fin 3) (Fin 3) ℝ := fun p =>
    !![0, -(flow (T.rotation p.1) (T.shear p.1) p.2).re,
        -(flow (T.rotation p.1) (T.shear p.1) p.2).im; 0, 0, 0; 0, 0, 0] with hN
  have hl (t : ℝ) (z : ℂ) : N (t + T.period, z) = N (t, z) := by
    simp only [hN, T.rotation_add, T.shear_add]
  refine ⟨1 + T.extend N, fun y => ?_, fun p hp i => ?_⟩
  · rw [Pi.add_apply]
    by_cases h : y ∈ T.image T.radius
    · obtain ⟨p, hp, rfl⟩ := h
      rw [T.extend_apply hl hp]
      simp [hN, Matrix.det_fin_three]
    · rw [T.extend_eq_zero h]
      simp
  · rw [Pi.add_apply, T.extend_apply hl hp]
    simp only [← mfderiv_field hp]
    set L : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T p
    change L _ = ∑ j, (1 + N p) i j • L _
    simp only [← map_smul, ← map_sum]
    congr 1
    fin_cases i <;> simp [Fin.sum_univ_three, hN, field, Matrix.one_apply]
    linear_combination re_add_im (flow (T.rotation p.1) (T.shear p.1) p.2)

/-- **Integrals over the tube.** -/
theorem integral_image [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] {f : Y → ℝ}
    (hf : Continuous f) (hd : d ≤ T.radius) : ∫ y in T.image d, f y ∂frameVolume e =
      ∫ t in 0..T.period, ∫ z in Metric.ball 0 d, f (T (t, z)) := by
  obtain ⟨A, hA, hA'⟩ := exists_shear (T := T)
  set L : (Fin 3 → ℝ) →L[ℝ] ℝ × ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun v => (v 0, v 1 + v 2 * I)
      map_add' := fun v w => Prod.ext rfl (by simp; ring)
      map_smul' := fun c v => Prod.ext rfl (by simp; exact mul_assoc _ _ _) }
  have hL (v : Fin 3 → ℝ) : L v = (v 0, v 1 + v 2 * I) := rfl
  set Q : Set (ℝ × ℂ) := Set.Ioc 0 T.period ×ˢ Metric.ball 0 d with hQ
  have hQm : MeasurableSet Q := measurableSet_Ioc.prod measurableSet_ball
  have hQd (p) (hp : p ∈ Q) : ‖p.2‖ < T.radius := (mem_ball_zero_iff.1 hp.2).trans_le hd
  set E : (Fin 3 → ℝ) ≃ᵐ ℝ × ℂ := (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr measurableEquivPi.symm) with hE
  have hLE : ⇑L = ⇑E := funext fun v => Prod.ext rfl (by simp [hL, hE]; rfl)
  have hEm : MeasurePreserving E volume volume :=
    ((MeasurePreserving.id volume).prod volume_preserving_equiv_pi.symm).comp
      (volume_preserving_piFinSuccAbove (fun _ => ℝ) 0)
  have hi : (fun v => T (L v)) '' (L ⁻¹' Q) = T.image d := by
    rw [← Set.image_image T, hLE, Set.image_preimage_eq _ E.surjective]
    refine Set.Subset.antisymm (Set.image_mono fun p hp => mem_ball_zero_iff.1 hp.2) ?_
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ioc T.period_pos p.1 0
    refine ⟨(p.1 + k • T.period, p.2), ⟨by simpa using hk, by simpa using hp⟩, ?_⟩
    refine (T.eq_iff (p.1 + k • T.period, p.2) p (hp.trans_le hd) (hp.trans_le hd)).2
      ⟨rfl, -k, ?_⟩
    simp
  have hc : ContinuousOn (fun p => f (T p)) Q :=
    hf.comp_continuousOn (T.contMDiffOn.continuousOn.mono hQd)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hint : IntegrableOn (fun p => f (T p)) Q := by
    refine .of_bound ?_ (hc.aestronglyMeasurable hQm) C
      (Filter.Eventually.of_forall fun p => hC _ (Set.mem_univ _))
    rw [hQ, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_ball_lt_top
  have h1 := setIntegral_image_of_coordinateMap (Φ := fun v => T (L v)) (S := L ⁻¹' Q)
    (O := L ⁻¹' {p | ‖p.2‖ < T.radius}) (A := A) (g := f) he
    ((isOpen_lt continuous_snd.norm continuous_const).preimage L.continuous)
    (fun v hv => ((contMDiffAt hv).mdifferentiableAt (by simp)).comp v L.mdifferentiableAt) hA ?_
    (L.continuous.measurable hQm) (fun v hv => hQd _ hv) ?_ hf.aestronglyMeasurable
  · rw [← hi, h1, hLE, hEm.setIntegral_preimage_emb E.measurableEmbedding (fun p => f (T p)), hQ,
      Measure.volume_eq_prod, setIntegral_prod _ hint,
      intervalIntegral.integral_of_le T.period_pos.le]
  · intro v hv i
    have h2 := mfderiv_comp v ((contMDiffAt hv).mdifferentiableAt (by simp)) L.mdifferentiableAt
    rw [L.mfderiv_eq] at h2
    rw [← hA' _ hv]
    refine (congrArg (fun M : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) => M (Pi.single i 1))
      h2).trans ?_
    refine congrArg (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T (L v)) ((hL _).trans ?_)
    fin_cases i <;> simp
  · intro v hv w hw h
    obtain ⟨h2, k, h3⟩ := (T.eq_iff _ _ (hQd _ hv) (hQd _ hw)).1 h
    rw [hLE] at h2 h3 hv hw
    refine E.injective (Prod.ext ?_ h2)
    have h4 := existsUnique_add_zsmul_mem_Ioc T.period_pos (E v).1 0
    have h5 := h4.unique (y₁ := 0) (y₂ := k) (by simpa using hv.1) (by simpa [← h3] using hw.1)
    simp [h3, ← h5]

end SeibergWitten.VortexLine.LinearTube
