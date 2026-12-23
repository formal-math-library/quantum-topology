/-
Integrals over a part of a three-manifold with a flat frame.
-/
import Canon.Lemmas.Manifold.CoordinateMapIntegral
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatRegion

/-!
# Integrals over flat regions

The coordinates of a flat region carry the volume of `ℝ × ℂ` to that of the frame.  So the integral
over the cylinder of a function that vanishes off the region is one over the product of two complex
planes: the first has the time and the coordinate along the line.

## Main results

* `SeibergWitten.VortexSurface.IsFlatRegion.map_restrict`: the volume in the coordinates.
* `SeibergWitten.VortexSurface.IsFlatRegion.integral_eq`: integrals over the cylinder.
* `SeibergWitten.VortexSurface.IsFlatRegion.pathMean_sq_eq`: norms in mean square.
-/

open Complex Manifold MeasureTheory Set
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.VortexSurface.IsFlatRegion

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {v m : Fin 3 → ℝ}
  {D : Set (ℝ × ℂ)} {f : ℝ × ℂ → Y} (hf : IsFlatRegion e v m D f) (hi : InjOn f D)
include he hf hi

/-- The coordinates carry the volume of the plane times the line to that of the frame. -/
theorem map_restrict : AEMeasurable f (volume.restrict D) ∧
    (volume.restrict D).map f = (frameVolume e).restrict (f '' D) := by
  set L : (Fin 3 → ℝ) →L[ℝ] ℝ × ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun v => (v 0, v 1 + v 2 * I)
      map_add' := fun v w => Prod.ext rfl (by simp; ring)
      map_smul' := fun c v => Prod.ext rfl (by simp; ring) }
  have hL (v : Fin 3 → ℝ) : L v = (v 0, v 1 + v 2 * I) := rfl
  set E : (Fin 3 → ℝ) ≃ᵐ ℝ × ℂ := (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr measurableEquivPi.symm) with hE
  have hLE : ⇑L = ⇑E := funext fun v => Prod.ext rfl (by simp [hL, hE]; rfl)
  have hEm : MeasurePreserving E volume volume :=
    ((MeasurePreserving.id volume).prod volume_preserving_equiv_pi.symm).comp
      (volume_preserving_piFinSuccAbove (fun _ => ℝ) 0)
  have hDm : MeasurableSet D := hf.isOpen.measurableSet
  have hm : AEMeasurable f (volume.restrict D) := hf.contMDiffOn.continuousOn.aemeasurable hDm
  set A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![v, m, v ⨯₃ m] with hA
  have hAA : A.transpose * A = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, ← hf.sum_mul_eq i j]
    rfl
  have hdet : |A.det| = 1 := by
    have h := congrArg Matrix.det hAA
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    exact (abs_eq zero_le_one).2 (mul_self_eq_one_iff.1 h)
  have hd (w : Fin 3 → ℝ) (hw : w ∈ L ⁻¹' D) (i : Fin 3) :
      mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (fun v => f (L v)) w (Pi.single i 1) =
        ∑ k, A i k • e k (f (L w)) := by
    have h := mfderiv_comp w ((hf.contMDiffAt hw).mdifferentiableAt (by simp)) L.mdifferentiableAt
    rw [L.mfderiv_eq] at h
    refine (congrArg (fun M : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) => M (Pi.single i 1))
      h).trans ((hf.mfderiv_apply _ hw (L (Pi.single i 1))).trans
        (Finset.sum_congr rfl fun k _ => ?_))
    congr 1
    fin_cases i <;> simp [hA, hL]
  obtain ⟨-, h⟩ := map_restrict_eq_frameVolume (Φ := fun v => f (L v)) (S := L ⁻¹' D)
    (O := L ⁻¹' D) (A := fun _ => A) he (hf.isOpen.preimage L.continuous)
    (fun v hv => ((hf.contMDiffAt hv).mdifferentiableAt (by simp)).comp v L.mdifferentiableAt)
    (fun _ => hdet) hd (L.continuous.measurable hDm) Subset.rfl
    fun v hv w hw h => E.injective (hLE ▸ hi hv hw h)
  have h1 : (fun v => f (L v)) '' (L ⁻¹' D) = f '' D := by
    rw [← image_image f, hLE, image_preimage_eq _ E.surjective]
  have h2 := (hEm.restrict_preimage hDm).map_eq
  refine ⟨hm, ?_⟩
  rw [← h1, ← h, ← h2, AEMeasurable.map_map_of_aemeasurable (h2 ▸ hm) E.measurable.aemeasurable,
    hLE]
  rfl

/-- **Integrals over the cylinder** of functions that vanish off the region, in the coordinates. -/
theorem integral_eq [CompactSpace Y] {G : ℝ × Y → ℝ}
    (hG : Integrable G (volume.prod (frameVolume e)))
    (h0 : ∀ q : ℝ × Y, q.2 ∉ f '' D → G q = 0) :
    ∫ q, G q ∂(volume.prod (frameVolume e)) =
      ∫ b : ℂ, ∫ z : ℂ, D.indicator (fun p => G (b.re, f p)) (b.im, z) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  obtain ⟨hm, hmap⟩ := hf.map_restrict he hi
  have hDm : MeasurableSet (univ ×ˢ D : Set (ℝ × ℝ × ℂ)) :=
    MeasurableSet.univ.prod hf.isOpen.measurableSet
  -- the coordinates of the cylinder
  have hp : MeasurePreserving (Prod.map id (hm.mk f))
      ((volume : Measure ℝ).prod (volume.restrict D))
      ((volume : Measure ℝ).prod ((frameVolume e).restrict (f '' D))) :=
    (MeasurePreserving.id volume).prod ⟨hm.measurable_mk, by
      rw [← hmap]
      exact Measure.map_congr hm.ae_eq_mk.symm⟩
  have h1 : (volume : Measure ℝ).prod ((frameVolume e).restrict (f '' D)) =
      (volume.prod (frameVolume e)).restrict (univ ×ˢ (f '' D)) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have h2 : (volume : Measure ℝ).prod ((volume : Measure (ℝ × ℂ)).restrict D) =
      (volume : Measure (ℝ × ℝ × ℂ)).restrict (univ ×ˢ D) := by
    rw [Measure.volume_eq_prod ℝ (ℝ × ℂ), ← Measure.prod_restrict, Measure.restrict_univ]
  have hG' : Integrable G ((volume : Measure ℝ).prod ((frameVolume e).restrict (f '' D))) :=
    h1 ▸ hG.integrableOn
  have h3 : (fun q : ℝ × ℝ × ℂ => G (Prod.map id (hm.mk f) q)) =ᵐ[(volume : Measure ℝ).prod
      (volume.restrict D)] fun q => G (q.1, f q.2) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hm.ae_eq_mk] with q hq
    rw [hq]
    rfl
  have h4 : (univ ×ˢ D : Set (ℝ × ℝ × ℂ)).indicator (fun q => G (q.1, f q.2)) =
      fun q => D.indicator (fun p => G (q.1, f p)) q.2 := by
    funext q
    by_cases h : q.2 ∈ D
    · rw [indicator_of_mem (show q ∈ univ ×ˢ D from ⟨mem_univ _, h⟩), indicator_of_mem h]
    · rw [indicator_of_notMem fun h' => h h'.2, indicator_of_notMem h]
  have h5 : Integrable (fun q : ℝ × ℝ × ℂ => D.indicator (fun p => G (q.1, f p)) q.2) := by
    rw [← h4, integrable_indicator_iff hDm, IntegrableOn, ← h2]
    exact ((hp.integrable_comp hG'.aestronglyMeasurable).2 hG').congr h3
  -- the first plane has the time and the coordinate along the line
  set E : ℂ × ℂ ≃ᵐ ℝ × ℝ × ℂ := (measurableEquivRealProd.prodCongr (MeasurableEquiv.refl ℂ)).trans
    MeasurableEquiv.prodAssoc with hE
  have hEm : MeasurePreserving E volume volume :=
    (measurePreserving_prodAssoc volume volume volume).comp
      (volume_preserving_equiv_real_prod.prod (MeasurePreserving.id volume))
  calc ∫ q, G q ∂(volume.prod (frameVolume e))
      = ∫ q, G q ∂((volume : Measure ℝ).prod ((frameVolume e).restrict (f '' D))) := by
        rw [h1]
        exact (setIntegral_eq_integral_of_forall_compl_eq_zero (s := univ ×ˢ (f '' D))
          fun q hq => h0 q fun h => hq ⟨mem_univ _, h⟩).symm
    _ = ∫ q, G (q.1, f q.2) ∂((volume : Measure ℝ).prod (volume.restrict D)) := by
        rw [← hp.map_eq, integral_map hp.measurable.aemeasurable
          (hp.map_eq ▸ hG'.aestronglyMeasurable), integral_congr_ae h3]
    _ = ∫ q : ℝ × ℝ × ℂ, D.indicator (fun p => G (q.1, f p)) q.2 := by
        rw [h2, ← integral_indicator hDm, h4]
    _ = ∫ q : ℂ × ℂ, D.indicator (fun p => G (q.1.re, f p)) (q.1.im, q.2) :=
        (hEm.integral_comp E.measurableEmbedding _).symm
    _ = _ := integral_prod _ ((hEm.integrable_comp_emb E.measurableEmbedding).2 h5)

/-- **Norms in mean square** of functions that vanish off the region, in the coordinates. The time
runs in one of the two directions. -/
theorem pathMean_sq_eq [CompactSpace Y] {W : Type*} [NormedAddCommGroup W] {F : ℝ → Y → W}
    (hF : Continuous fun q : ℝ × Y => F q.1 q.2)
    (hc : HasCompactSupport fun q : ℝ × Y => F q.1 q.2) (h0 : ∀ t, ∀ y ∉ f '' D, F t y = 0) {s : ℝ}
    (hs : s = 1 ∨ s = -1) : pathMean e F ^ 2 =
      ∫ b : ℂ, ∫ z : ℂ, D.indicator (fun p => ‖F (s * b.re) (f p)‖ ^ 2) (b.im, z) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  have h1 : MeasurePreserving (fun t : ℝ => s * t) := by
    rcases hs with rfl | rfl
    · exact (funext one_mul : (fun t : ℝ => 1 * t) = id) ▸ .id volume
    · simpa only [neg_one_mul] using Measure.measurePreserving_neg volume
  have h2 := h1.prod (MeasurePreserving.id (frameVolume e))
  have h3 : Integrable (fun q : ℝ × Y => ‖F q.1 q.2‖ ^ 2) (volume.prod (frameVolume e)) :=
    (hF.norm.pow 2).integrable_of_hasCompactSupport
      (hc.mono fun q hq hq' => hq (by simp [show F q.1 q.2 = 0 from hq']))
  have h4 := integral_map h2.measurable.aemeasurable (h2.map_eq.symm ▸ h3.aestronglyMeasurable)
  rw [h2.map_eq] at h4
  rw [pathMean_sq, h4]
  exact hf.integral_eq he hi (G := fun q => ‖F (s * q.1) q.2‖ ^ 2)
    ((h2.integrable_comp h3.aestronglyMeasurable).2 h3) fun q hq => by simp [h0 _ _ hq]

end SeibergWitten.VortexSurface.IsFlatRegion

end
