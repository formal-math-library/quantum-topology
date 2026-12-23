/-
The energy of paths of connections and spinors in flat coordinates.
-/
import Canon.Lemmas.Manifold.CoordinateMapIntegral
import Canon.Lemmas.SeibergWitten.MovingField.Basic
import Canon.Lemmas.SeibergWitten.MovingField.Coordinates

/-!
# The energy in flat coordinates

The connection of a path in flat coordinates has no part along the time. So its curvature between
the time and the other directions, and the covariant derivative of the spinor in the time, are the
derivatives of the path in the time. Flat coordinates carry Lebesgue measure to the volume of the
frame, so the integral of their squares is at most the energy of the path.

## Main results

* `SeibergWitten.VortexSurface.IsFlatRegion.setIntegral_image`: integrals over flat regions.
* `SeibergWitten.MovingField.integral_coordinates_le`: the energy.
-/

open Complex EmbeddedContact Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

/-- **Integrals over flat regions** are integrals over the coordinates. -/
theorem IsFlatRegion.setIntegral_image {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {v m : Fin 3 → ℝ}
    {D : Set (ℝ × ℂ)} {f : ℝ × ℂ → Y} (hf : IsFlatRegion e v m D f) {K : Set (ℝ × ℂ)}
    (hK : MeasurableSet K) (hKD : K ⊆ D) (hi : InjOn f K) {g : Y → ℝ} (hg : Continuous g) :
    ∫ y in f '' K, g y ∂frameVolume e = ∫ q in K, g (f q) := by
  let L : (Fin 3 → ℝ) →L[ℝ] ℝ × ℂ := LinearMap.toContinuousLinearMap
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
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![v, m, v ⨯₃ m]
  have hM : |M.det| = 1 := by
    have h1 : M.transpose * M = 1 := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
      exact hf.sum_mul_eq i j
    have h2 := congrArg Matrix.det h1
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h2
    exact (abs_eq zero_le_one).2 (mul_self_eq_one_iff.1 h2)
  have h1 := setIntegral_image_of_coordinateMap (Φ := fun v => f (L v)) (S := L ⁻¹' K)
    (O := L ⁻¹' D) (A := fun _ => M) (g := g) he (hf.isOpen.preimage L.continuous)
    (fun v hv => ((hf.contMDiffAt hv).mdifferentiableAt (by simp)).comp v L.mdifferentiableAt)
    (fun _ => hM) (fun v hv i => ?_) (L.continuous.measurable hK) (fun v hv => hKD hv)
    (fun v hv w hw h => ?_) hg.aestronglyMeasurable
  · rw [hLE, hEm.setIntegral_preimage_emb E.measurableEmbedding (fun p => g (f p))] at h1
    rw [← h1, ← image_image f E, image_preimage_eq K E.surjective]
  · have h2 := mfderiv_comp v ((hf.contMDiffAt hv).mdifferentiableAt (by simp)) L.mdifferentiableAt
    rw [L.mfderiv_eq] at h2
    refine (congrArg (fun M : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) => M (Pi.single i 1))
      h2).trans ((hf.mfderiv_apply (L v) hv (L (Pi.single i 1))).trans ?_)
    rw [hL (Pi.single i 1)]
    refine Finset.sum_congr rfl fun k _ => congrArg (· • _) ?_
    fin_cases i <;> simp [M]
  · rw [hLE] at hv hw h
    exact E.injective (hi hv hw h)

end SeibergWitten.VortexSurface

namespace SeibergWitten.MovingField

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {v m n : Fin 3 → ℝ} {w : ℍ[ℝ]} {f : ℝ × ℂ → Y}

/-- The density of the energy. -/
private theorem density_le {D : Set (ℝ × ℂ)} (hf : IsFlatRegion e v m D f)
    (hw : IsFlatFrame v n 1 (imQ m) w) {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z)
    {κ : ℝ} (hκ : 0 < κ) {p : ℂ × ℂ} (hp : (p.1.im, p.2) ∈ D) :
    ∑ j, curvature (coordinateForm v m f z) 0 j p ^ 2 + κ *
      (‖covariantDeriv (coordinateForm v m f z) (coordinatePart κ n w f z) p (axis 0)‖ ^ 2 +
        ‖covariantDeriv (coordinateForm v m f z) (coordinatePart κ n (-(imQ m * w)) f z) p
          (axis 0)‖ ^ 2) ≤
      ‖extendedSection ((0, timeDeriv 1 z p.1.re) : Extended Y) (f (p.1.im, p.2))‖ ^ 2 := by
  have h0 : axis 0 = (1, 0) := rfl
  set b := timeDeriv 1 z p.1.re with hb
  set y := f (p.1.im, p.2) with hy
  have h1 (j : Fin 4) : curvature (coordinateForm v m f z) 0 j p =
      b.1 y ⬝ᵥ ((axis j).1.im • v + (axis j).2.re • m + (axis j).2.im • (v ⨯₃ m)) / 2 := by
    rw [curvature, connectionCurvature_coordinateForm hf hz hp, h0,
      ← deriv_coordinates (g := fun t => (z t).1) hf hz.1 hp, hb, hy, timeDeriv_one]
    simp
  have h2 (w : ℍ[ℝ]) : covariantDeriv (coordinateForm v m f z) (coordinatePart κ n w f z) p
      (axis 0) = coordinatePart κ n w f (timeDeriv 1 z) p := by
    rw [covariantDeriv_coordinatePart hf hz hp hw.spinorDirection, h0,
      ← deriv_coordinates (g := fun t => (z t).2) hf hz.2 hp, coordinateForm_apply, coordinatePart,
      timeDeriv_one]
    simp
  have h3 : (b.1 y ⬝ᵥ v) ^ 2 + (b.1 y ⬝ᵥ m) ^ 2 + (b.1 y ⬝ᵥ (v ⨯₃ m)) ^ 2 =
      ∑ k, b.1 y k * b.1 y k := by
    trans ∑ i, ∑ j, b.1 y i * b.1 y j * (v i * v j + m i * m j + (v ⨯₃ m) i * (v ⨯₃ m) j)
    · simp only [dotProduct, Fin.sum_univ_three]
      ring
    · simp [hf.sum_mul_eq]
  have h4 : κ * (‖b.2 y‖ ^ 2 / (2 * κ)) = ‖b.2 y‖ ^ 2 / 2 := by
    field_simp
  simp only [h1, h2, norm_sq_coordinatePart_add hw hκ]
  rw [← real_inner_self_eq_norm_sq (extendedSection _ _), inner_extendedSection,
    real_inner_self_eq_norm_sq, ← h3, h4]
  simp only [Fin.sum_univ_four, axis, Matrix.cons_val, one_im, zero_im, zero_re, I_im, one_re, I_re,
    zero_smul, one_smul, add_zero, zero_add, dotProduct_zero, Pi.zero_apply, mul_zero]
  linarith [sq_nonneg ‖b.2 y‖]

/-- **The energy in flat coordinates** is at most that of the path. -/
theorem integral_coordinates_le [T2Space Y] [CompactSpace Y] [IsManifold (𝓡 3) ∞ Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {D : Set (ℝ × ℂ)}
    (hf : IsFlatRegion e v m D f) (hw : IsFlatFrame v n 1 (imQ m) w) (hi : InjOn f D)
    {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) {κ : ℝ} (hκ : 0 < κ) {S E : ℝ}
    (hS : 0 ≤ S)
    (hE : ∫ t in (-S)..S, ∫ y, ‖extendedSection ((0, timeDeriv 1 z t) : Extended Y) y‖ ^ 2
      ∂frameVolume e ≤ E) {Q : Set (ℂ × ℂ)} (hQ : IsCompact Q)
    (hQD : ∀ p ∈ Q, |p.1.re| < S ∧ (p.1.im, p.2) ∈ D) :
    ∫ p in Q, (∑ j, curvature (coordinateForm v m f z) 0 j p ^ 2 + κ *
      (‖covariantDeriv (coordinateForm v m f z) (coordinatePart κ n w f z) p (axis 0)‖ ^ 2 +
        ‖covariantDeriv (coordinateForm v m f z) (coordinatePart κ n (-(imQ m * w)) f z) p
          (axis 0)‖ ^ 2)) ≤ E := by
  have := isLocallyFiniteMeasure_frameVolume he
  let G : ℝ × Y → ℝ := fun q => ‖extendedSection ((0, timeDeriv 1 z q.1) : Extended Y) q.2‖ ^ 2
  have hG0 (q : ℝ × Y) : 0 ≤ G q := sq_nonneg _
  have hG : Continuous G := by
    have h1 := isSmoothFamily_timeDeriv hz 1
    have h2 : G = fun q => 1 / 4 * ∑ k, (timeDeriv 1 z q.1).1 q.2 k ^ 2 +
        ‖(timeDeriv 1 z q.1).2 q.2‖ ^ 2 := by
      funext q
      show ‖extendedSection _ _‖ ^ 2 = _
      rw [← real_inner_self_eq_norm_sq, inner_extendedSection, real_inner_self_eq_norm_sq]
      simp [sq, add_comm]
    rw [h2]
    exact ((continuous_finsetSum _ fun k _ => (h1.form_apply k).continuous.pow 2).const_mul _).add
      (h1.2.continuous.norm.pow 2)
  -- the coordinates in which the integral over the time is the first one
  let Φ : ℂ × ℂ ≃ᵐ ℝ × ℝ × ℂ :=
    (measurableEquivRealProd.prodCongr (.refl ℂ)).trans MeasurableEquiv.prodAssoc
  have hΦ : MeasurePreserving Φ volume volume :=
    volume_preserving_prodAssoc.comp
      (volume_preserving_equiv_real_prod.prod (MeasurePreserving.id volume))
  have hc1 : Continuous fun p : ℂ × ℂ => (p.1.im, p.2) := by fun_prop
  set K : Set (ℝ × ℂ) := (fun p : ℂ × ℂ => (p.1.im, p.2)) '' Q with hK
  have hKc : IsCompact K := hQ.image hc1
  have hKD : K ⊆ D := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hQD p hp).2
  have hcf : ContinuousOn (fun q : ℝ × ℝ × ℂ => G (q.1, f q.2)) (Icc (-S) S ×ˢ K) :=
    hG.comp_continuousOn (continuousOn_fst.prodMk ((hf.contMDiffOn.continuousOn.mono hKD).comp
      continuousOn_snd fun q hq => hq.2))
  have hint : IntegrableOn (fun q : ℝ × ℝ × ℂ => G (q.1, f q.2)) (Icc (-S) S ×ˢ K) :=
    hcf.integrableOn_compact (isCompact_Icc.prod hKc)
  have hint' : IntegrableOn (fun p : ℂ × ℂ => G (p.1.re, f (p.1.im, p.2)))
      (Φ ⁻¹' (Icc (-S) S ×ˢ K)) :=
    (hΦ.integrableOn_comp_preimage Φ.measurableEmbedding).2 hint
  have hQK : Q ⊆ Φ ⁻¹' (Icc (-S) S ×ˢ K) := fun p hp =>
    ⟨abs_le.1 (hQD p hp).1.le, mem_image_of_mem _ hp⟩
  calc _ ≤ ∫ p in Q, G (p.1.re, f (p.1.im, p.2)) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun p => ?_) (hint'.mono_set hQK)
          ((ae_restrict_iff' hQ.measurableSet).2 (ae_of_all _ fun p hp =>
            density_le hf hw hz hκ (hQD p hp).2))
        exact add_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _) (by positivity)
    _ ≤ ∫ p in Φ ⁻¹' (Icc (-S) S ×ˢ K), G (p.1.re, f (p.1.im, p.2)) :=
        setIntegral_mono_set hint' (ae_of_all _ fun p => hG0 _) hQK.eventuallyLE
    _ = ∫ q in Icc (-S) S ×ˢ K, G (q.1, f q.2) :=
        hΦ.setIntegral_preimage_emb Φ.measurableEmbedding
          (fun q : ℝ × ℝ × ℂ => G (q.1, f q.2)) _
    _ = ∫ t in Icc (-S) S, ∫ q in K, G (t, f q) := setIntegral_prod _ hint
    _ ≤ ∫ t in Icc (-S) S, ∫ y, G (t, y) ∂frameVolume e := by
        have h1 : Continuous fun t => ∫ y, G (t, y) ∂frameVolume e := by
          have h2 := continuous_parametric_integral_of_continuous (μ := frameVolume e)
            (f := fun t y => G (t, y)) hG isCompact_univ
          simpa only [Measure.restrict_univ] using h2
        refine integral_mono_of_nonneg (ae_of_all _ fun t => integral_nonneg fun q => hG0 _)
          h1.continuousOn.integrableOn_Icc (ae_of_all _ fun t => ?_)
        have h2 : Continuous fun y => G (t, y) := hG.comp (by fun_prop)
        refine (hf.setIntegral_image he hKc.measurableSet hKD (hi.mono hKD) h2).symm.trans_le ?_
        exact setIntegral_le_integral (h2.integrable_of_hasCompactSupport
          (.of_compactSpace _)) (ae_of_all _ fun y => hG0 _)
    _ ≤ E := by
        rwa [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]

end SeibergWitten.MovingField
