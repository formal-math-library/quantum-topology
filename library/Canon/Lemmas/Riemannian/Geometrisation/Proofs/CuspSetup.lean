/-
The hyperbolic structure of an almost isometrically embedded limit.
-/
import Canon.Bridge.Proofs.Hyperbolic.CuspData
import Canon.Bridge.Proofs.Manifold.Orientable
import Canon.Lemmas.Hyperbolic.CuspModel
import Canon.Lemmas.Hyperbolic.HalfSpaceTopology
import Canon.Lemmas.Manifold.Orientation.EventualPullback
import Canon.Lemmas.Riemannian.Geometrisation.CuspTubeVolume
import Canon.Lemmas.Riemannian.Geometrisation.HoroProjection
import Canon.Lemmas.Riemannian.Geometrisation.ThickLimit

/-!
# The hyperbolic structure of a limit

* `Hyperbolic.IsDevelopingCover.volume_structure_le`: the hyperbolic volume of a structure is at
  most the Riemannian volume of a metric that it develops.
* `Geometrisation.HasAlmostIsometricEmbeddings.isOrientableB`: a limit that embeds in orientable
  manifolds is orientable.
* `Geometrisation.exists_completeStructure_of_limit`: so a hyperbolic limit of finite volume comes
  from a complete structure of finite volume with orientation preserving group.
-/

open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

noncomputable section

namespace Hyperbolic

open Riemannian

/-- An integral over the upper half-space, in horospherical coordinates. -/
theorem lintegral_upperHalf_eq_horo {F : ℂ × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q in {q : ℂ × ℝ | 0 < q.2}, F q =
      ∫⁻ y : E3, ENNReal.ofReal (Real.exp (-(y 0))) *
        F (⟨y 1, y 2⟩, Real.exp (-(y 0))) := by
  obtain ⟨ψ, hψm, hψ⟩ := exists_measurePreserving_radius_plane
  let G : ℝ × ℂ → ℝ≥0∞ := fun q => ENNReal.ofReal (Real.exp (-q.1)) * F (q.2, Real.exp (-q.1))
  have hG : Measurable G := by fun_prop
  have hR : ∫⁻ y : E3, ENNReal.ofReal (Real.exp (-(y 0))) * F (⟨y 1, y 2⟩, Real.exp (-(y 0))) =
      ∫⁻ q, G q := by
    rw [← hψm.lintegral_comp hG]
    exact lintegral_congr fun y => by rw [hψ y]
  have hline : ∀ w : ℂ, ∫⁻ t in Ioi (0 : ℝ), F (w, t) = ∫⁻ r : ℝ, G (r, w) := fun w => by
    have himg : (fun r : ℝ => Real.exp (-r)) '' univ = Ioi 0 := by
      rw [image_univ]
      ext t
      refine ⟨fun ⟨r, hr⟩ => hr ▸ Real.exp_pos _, fun ht => ⟨-Real.log t, ?_⟩⟩
      simp [Real.exp_log (mem_Ioi.1 ht)]
    rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
      (fun r _ => ((hasDerivAt_neg r).exp).hasDerivWithinAt)
      (fun a _ b _ h => neg_injective (Real.exp_injective h)), Measure.restrict_univ]
    refine lintegral_congr fun r => ?_
    simp [G, abs_of_pos (Real.exp_pos _)]
  have hset : {q : ℂ × ℝ | 0 < q.2} = univ ×ˢ Ioi (0 : ℝ) := by
    ext q
    simp
  rw [hR, hset, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
    lintegral_prod _ hF.aemeasurable, Measure.volume_eq_prod,
    lintegral_prod_symm _ hG.aemeasurable]
  exact lintegral_congr hline

/-- The hyperbolic volume in horospherical coordinates. -/
theorem volume_eq_lintegral_gramDensity_horo {B : Set UpperHalfSpace} (hB : MeasurableSet B) :
    MeasureTheory.volume B =
      ∫⁻ y in UpperHalfSpace.horo '' B, gramDensity (warpedMetric Real.exp Real.exp y) := by
  have hC : MeasurableSet (UpperHalfSpace.coords '' B) :=
    UpperHalfSpace.measurableEmbedding_coords.measurableSet_image.2 hB
  have hH : MeasurableSet (UpperHalfSpace.horo '' B) :=
    UpperHalfSpace.horo.toMeasurableEquiv.measurableSet_image.2 hB
  have hsub : UpperHalfSpace.coords '' B ⊆ {q | 0 < q.2} := by
    rintro _ ⟨p, -, rfl⟩
    exact p.t_pos
  rw [UpperHalfSpace.volume_eq_lintegral hB, ← inter_eq_left.2 hsub, ← setLIntegral_indicator hC,
    lintegral_upperHalf_eq_horo ((by fun_prop :
      Measurable fun q : ℂ × ℝ => ENNReal.ofReal (1 / q.2 ^ 3)).indicator hC),
    ← lintegral_indicator hH]
  refine lintegral_congr fun y => ?_
  have hmem : y ∈ UpperHalfSpace.horo '' B ↔
      ((⟨y 1, y 2⟩ : ℂ), Real.exp (-(y 0))) ∈ UpperHalfSpace.coords '' B := by
    rw [← UpperHalfSpace.horo.preimage_symm, mem_preimage,
      ← UpperHalfSpace.measurableEmbedding_coords.injective.mem_set_image]
    rfl
  by_cases hy : y ∈ UpperHalfSpace.horo '' B
  · rw [indicator_of_mem hy, indicator_of_mem (hmem.1 hy), gramDensity_warpedMetric,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    rw [abs_of_pos (by positivity), Real.exp_neg]
    field_simp
  · rw [indicator_of_notMem hy, indicator_of_notMem (fun h => hy (hmem.2 h)), mul_zero]

/-- **The volume of a developed structure.** The hyperbolic volume of a complete structure is at
most the Riemannian volume of a metric which its projection develops. -/
theorem IsDevelopingCover.volume_structure_le {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold (𝓡 3) ∞ M]
    {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : M => TangentSpace (𝓡 3) x)}
    {S : CompleteStructure M}
    (hΦ : IsDevelopingCover isModel_upperHalfSpaceCoord g (S.proj ∘ upperHalfSpacePoint)) :
    S.volume ≤ Riemannian.volume g := by
  refine iSup₂_le fun B hB => ?_
  rw [volume_eq_lintegral_gramDensity_horo hB.1]
  refine lintegral_gramDensity_le_volume isOpen_univ hΦ.proj_horo.1.contMDiffOn
    (fun y _ => hΦ.proj_horo.2 y) (UpperHalfSpace.horo.toMeasurableEquiv.measurableSet_image.2 hB.1)
    (subset_univ _) ?_
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ h
  simp only [Homeomorph.symm_apply_apply] at h
  obtain ⟨γ, hγ, rfl⟩ := S.proj_eq_iff_exists_mem.1 h
  rcases eq_or_ne γ 1 with rfl | h1
  · rfl
  · exact absurd hq (disjoint_left.1 (hB.2 γ hγ h1) (mem_image_of_mem _ hp))

end Hyperbolic

namespace Geometrisation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {H : Type*} [TopologicalSpace H] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) H]
  [IsManifold (𝓡 3) ∞ H]
  {gH : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : H => TangentSpace (𝓡 3) x)}
  {g : ℕ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)} {x : ℕ → M}

/-- **Limits are orientable.** A manifold whose compact parts embed in an orientable manifold is
orientable. -/
theorem HasAlmostIsometricEmbeddings.isOrientableB [T2Space H] [SecondCountableTopology H]
    (h : HasAlmostIsometricEmbeddings gH g x) (hor : Manifold.IsOrientableB (𝓡 3) M) :
    Manifold.IsOrientableB (𝓡 3) H := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) H
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) H
  let C := CompactExhaustion.choice H
  have hex : ∀ m, ∃ Φ : OpenPartialHomeomorph H M, C m ⊆ Φ.source ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ Φ.source ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ.symm Φ.target := by
    intro m
    obtain ⟨F, U, -, hKU, hΦ, -⟩ := h (C m) (C.isCompact m)
    obtain ⟨i, Φ, -, rfl, h1, h2⟩ := hΦ.exists
    exact ⟨Φ, hKU, h1, h2⟩
  choose Φ hsub hsm hsm' using hex
  refine Manifold.IsOrientableB.of_eventually_bijective_mfderiv (M' := fun _ : ℕ => M)
    (l := atTop) (fun _ => hor) (fun m => Φ m) fun y => ⟨interior (C (C.find y + 1)), ?_, ?_⟩
  · exact isOpen_interior.mem_nhds (C.subset_interior_succ _ (C.mem_find y))
  · filter_upwards [eventually_ge_atTop (C.find y + 1)] with m hm z hz
    have hz' : z ∈ (Φ m).source := hsub m (C.subset hm (interior_subset hz))
    exact ⟨((hsm m).contMDiffAt ((Φ m).open_source.mem_nhds hz')).of_le (by simp),
      OpenPartialHomeomorph.MDifferentiable.mfderiv_bijective
        ⟨(hsm m).mdifferentiableOn (by simp), (hsm' m).mdifferentiableOn (by simp)⟩ hz'⟩

/-- **The structure of a limit.** A complete hyperbolic limit of volume at most `V` whose compact
parts embed in an orientable manifold is the quotient of hyperbolic space by an orientation
preserving group of finite covolume. -/
theorem exists_completeStructure_of_limit [T2Space H] [SecondCountableTopology H]
    [ConnectedSpace H] [MeasurableSpace H] [BorelSpace H]
    (hor : Manifold.IsOrientableB (𝓡 3) M)
    (hgH : Riemannian.IsComplete gH) (hK : Riemannian.HasConstantCurvature gH (-1)) {V : ℝ}
    (hV : Riemannian.volumeMeasure gH univ ≤ ENNReal.ofReal V)
    (hemb : HasAlmostIsometricEmbeddings gH g x) :
    ∃ S : Hyperbolic.CompleteStructure H,
      Hyperbolic.IsDevelopingCover Hyperbolic.isModel_upperHalfSpaceCoord gH
        (S.proj ∘ Hyperbolic.upperHalfSpacePoint) ∧
      S.Γ ≤ Hyperbolic.orientationPreserving ∧ S.volume < ⊤ ∧ Riemannian.volume gH < ⊤ := by
  obtain ⟨S, -, hS⟩ :=
    Hyperbolic.CompleteStructure.exists_smooth_of_hasConstantCurvature gH hgH hK
  have hfin : Riemannian.volume gH < ⊤ :=
    Riemannian.volumeMeasure_univ.symm.trans_lt (hV.trans_lt ENNReal.ofReal_lt_top)
  exact ⟨S, hS, S.le_orientationPreserving_of_isOrientableManifold
    (Bridge.isOrientableManifold_of_isOrientableB (hemb.isOrientableB hor)),
    hS.volume_structure_le.trans_lt hfin, hfin⟩

end Geometrisation
