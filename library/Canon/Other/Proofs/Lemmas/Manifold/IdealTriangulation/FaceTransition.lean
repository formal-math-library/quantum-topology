import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.FlipRegion
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

/-!
# Transitions to the faces of a triangulation

A smooth positive parametrisation of a piece of the surface, read in an open face, is differentiable
with positive determinant.

## Main results

* `Canon.IdealTriangulation.exists_hasFDerivAt_face_transition`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Module

namespace Canon.IdealTriangulation

variable {S : MarkedSurface}

/-- The chart expression of a smooth map with a positive frame has a bijective derivative. -/
lemma exists_hasFDerivAt_chart {γ : EuclideanPlane → S.carrier} {p : EuclideanPlane}
    (hd : MDifferentiableAt 𝓘(ℝ, EuclideanPlane) (𝓡∂ 2) γ p)
    (hpos : MarkedSurface.IsPositiveFrame (γ p)
      (mfderiv 𝓘(ℝ, EuclideanPlane) (𝓡∂ 2) γ p (EuclideanSpace.single 0 (1 : ℝ)))
      (mfderiv 𝓘(ℝ, EuclideanPlane) (𝓡∂ 2) γ p (EuclideanSpace.single 1 (1 : ℝ)))) :
    ∃ L : EuclideanPlane ≃L[ℝ] EuclideanPlane,
      HasFDerivAt (fun v => extChartAt (𝓡∂ 2) (γ p) (γ v))
        (L : EuclideanPlane →L[ℝ] EuclideanPlane) p := by
  set A : EuclideanPlane →L[ℝ] EuclideanPlane := mfderiv 𝓘(ℝ, EuclideanPlane) (𝓡∂ 2) γ p
  have hA : Function.Bijective A.toLinearMap := by
    obtain ⟨g, -, -, hg⟩ := hpos
    have hli := LinearIndependent.of_comp (LinearMap.id (R := ℝ) (M := EuclideanPlane))
      (v := fun i => ![A (EuclideanSpace.single 0 (1 : ℝ)),
        A (EuclideanSpace.single 1 (1 : ℝ))] (Fin.cast finrank_euclideanSpace_fin i))
      (by_contra fun h => hg.ne' (g.map_linearDependent _ h))
    have hsurj : Function.Surjective A.toLinearMap := by
      refine LinearMap.range_eq_top.1 (eq_top_iff.2 ((hli.span_eq_top_of_card_eq_finrank'
        (Fintype.card_fin _)).symm.le.trans (Submodule.span_le.2 ?_)))
      rintro _ ⟨i, rfl⟩
      show ![A (EuclideanSpace.single 0 (1 : ℝ)), A (EuclideanSpace.single 1 (1 : ℝ))]
        (Fin.cast finrank_euclideanSpace_fin i) ∈ _
      generalize Fin.cast finrank_euclideanSpace_fin i = j
      fin_cases j <;> exact ⟨_, rfl⟩
    exact ⟨LinearMap.injective_iff_surjective.2 hsurj, hsurj⟩
  refine ⟨(LinearEquiv.ofBijective A.toLinearMap hA).toContinuousLinearEquiv, ?_⟩
  have h := hd.hasMFDerivAt.2
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    PartialEquiv.refl_symm, modelWithCornersSelf_coe, range_id, Function.comp_id, id_eq] at h
  exact hasFDerivWithinAt_univ.1 h

variable (T : IdealTriangulation S)

/-- **Transition to a face**: a smooth positive parametrisation, read in an open face, is
differentiable with positive determinant. -/
theorem exists_hasFDerivAt_face_transition {f : Fin T.numFaces}
    {ψ : EuclideanPlane → S.carrier} {U : Set EuclideanPlane} (hU : IsOpen U)
    (hψc : ContinuousOn ψ U) (hψi : InjOn ψ U) {z₀ y₀ : EuclideanPlane} (hz₀ : z₀ ∈ U)
    (hy₀ : y₀ ∈ stdTriangleInterior) (he : T.face f y₀ = ψ z₀)
    (hψd : MDifferentiableAt 𝓘(ℝ, EuclideanPlane) (𝓡∂ 2) ψ z₀)
    (hψp : MarkedSurface.IsPositiveFrame (ψ z₀)
      (mfderiv 𝓘(ℝ, EuclideanPlane) (𝓡∂ 2) ψ z₀ (EuclideanSpace.single 0 (1 : ℝ)))
      (mfderiv 𝓘(ℝ, EuclideanPlane) (𝓡∂ 2) ψ z₀ (EuclideanSpace.single 1 (1 : ℝ)))) :
    ∃ (h : EuclideanPlane → EuclideanPlane) (L : EuclideanPlane ≃L[ℝ] EuclideanPlane),
      h z₀ = y₀ ∧ HasFDerivAt h (L : EuclideanPlane →L[ℝ] EuclideanPlane) z₀ ∧
      0 < (L : EuclideanPlane →L[ℝ] EuclideanPlane).det ∧
      ∀ᶠ z in 𝓝 z₀, h z ∈ stdTriangleInterior ∧ T.face f (h z) = ψ z := by
  classical
  have hI : IsOpen stdTriangleInterior := interior_stdTriangle ▸ isOpen_interior
  have hFc : ContinuousOn (T.face f) stdTriangleInterior :=
    (T.face_continuousOn f).mono (interior_stdTriangle ▸ interior_subset)
  have hFd : MDifferentiableAt 𝓘(ℝ, EuclideanPlane) (𝓡∂ 2) (T.face f) y₀ :=
    ((T.face_contMDiffOn f).contMDiffAt (hI.mem_nhds hy₀)).mdifferentiableAt (by simp)
  set x := ψ z₀ with hx
  set e := extChartAt (𝓡∂ 2) x with hedef
  -- the inverse of the face near the point
  let inv : S.carrier → EuclideanPlane := Function.invFunOn (T.face f) stdTriangleInterior
  have hinv : ∀ y ∈ T.face f '' stdTriangleInterior,
      inv y ∈ stdTriangleInterior ∧ T.face f (inv y) = y := fun y hy =>
    ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩
  have hinv₀ : inv x = y₀ :=
    T.face_injOn f (hinv x ⟨y₀, hy₀, he⟩).1 hy₀ ((hinv x ⟨y₀, hy₀, he⟩).2.trans he.symm)
  have hopen := isOpen_image_of_plane_injOn hI hFc (T.face_injOn f)
  have hinvc : ∀ v ∈ stdTriangleInterior, ContinuousAt inv (T.face f v) := by
    intro v hv W hW
    rw [T.face_injOn f (hinv _ ⟨v, hv, rfl⟩).1 hv (hinv _ ⟨v, hv, rfl⟩).2] at hW
    obtain ⟨W', hW'W, hW'o, hvW⟩ := mem_nhds_iff.1 (inter_mem hW (hI.mem_nhds hv))
    refine mem_map.2 (mem_of_superset ((isOpen_image_of_plane_injOn hW'o
      (hFc.mono fun u hu => (hW'W hu).2) ((T.face_injOn f).mono fun u hu => (hW'W hu).2)).mem_nhds
        ⟨v, hvW, rfl⟩) ?_)
    rintro _ ⟨u, hu, rfl⟩
    show inv (T.face f u) ∈ W
    rw [T.face_injOn f (hinv _ ⟨u, (hW'W hu).2, rfl⟩).1 (hW'W hu).2
        (hinv _ ⟨u, (hW'W hu).2, rfl⟩).2]
    exact (hW'W hu).1
  have hxe : x ∈ e.source := mem_extChartAt_source x
  have htarget : e.target ∈ 𝓝 (e x) := by
    have hint := isInteriorPoint_of_plane_injOn hU hψc hψi hz₀
    rw [ModelWithCorners.isInteriorPoint_iff] at hint
    exact mem_interior_iff_mem_nhds.1 hint
  have hsymm : ContinuousAt e.symm (e x) := continuousAt_extChartAt_symm x
  have hsx : e.symm (e x) = x := e.left_inv hxe
  obtain ⟨B, hB⟩ := exists_hasFDerivAt_chart hFd (T.face_positive f y₀ hy₀)
  rw [he] at hB
  obtain ⟨A, hA⟩ := exists_hasFDerivAt_chart hψd hψp
  have hg : HasFDerivAt (inv ∘ e.symm) (B.symm : EuclideanPlane →L[ℝ] EuclideanPlane) (e x) := by
    refine HasFDerivAt.of_local_left_inverse (f := fun v => e (T.face f v)) ?_ ?_ ?_
    · exact ContinuousAt.comp (by rw [hsx, ← he]; exact hinvc y₀ hy₀) hsymm
    · rw [Function.comp_apply, hsx, hinv₀]
      exact hB
    · filter_upwards [htarget, hsymm.preimage_mem_nhds
        (by rw [hsx]; exact hopen.mem_nhds ⟨y₀, hy₀, he⟩)] with w hw hw'
      rw [Function.comp_apply, (hinv _ hw').2, e.right_inv hw]
  have hψev : ∀ᶠ z in 𝓝 z₀, ψ z ∈ T.face f '' stdTriangleInterior ∧ ψ z ∈ e.source := by
    filter_upwards [(hψc.continuousAt (hU.mem_nhds hz₀)).preimage_mem_nhds
      (inter_mem (hopen.mem_nhds ⟨y₀, hy₀, he⟩) (extChartAt_source_mem_nhds (I := 𝓡∂ 2) x))]
      with z hz
    exact hz
  have hder : HasFDerivAt (inv ∘ ψ)
      ((A.trans B.symm : EuclideanPlane ≃L[ℝ] EuclideanPlane) :
        EuclideanPlane →L[ℝ] EuclideanPlane) z₀ := by
    refine (hg.comp z₀ hA).congr_of_eventuallyEq ?_
    filter_upwards [hψev] with z hz
    show inv (ψ z) = inv (e.symm (e (ψ z)))
    rw [e.left_inv hz.2]
  refine ⟨inv ∘ ψ, A.trans B.symm, hinv₀, hder, ?_, hψev.mono fun z hz => hinv _ hz.1⟩
  obtain ⟨V, hVsub, hVo, hzV⟩ := mem_nhds_iff.1 (inter_mem (hU.mem_nhds hz₀) hψev)
  have hhc : ContinuousOn (inv ∘ ψ) V := by
    intro z hz
    refine ContinuousAt.continuousWithinAt (ContinuousAt.comp ?_
      (hψc.continuousAt (hU.mem_nhds (hVsub hz).1)))
    obtain ⟨v, hv, hvz⟩ := (hVsub hz).2.1
    exact hvz ▸ hinvc v hv
  have hhi : InjOn (inv ∘ ψ) V := fun z hz z' hz' h => hψi (hVsub hz).1 (hVsub hz').1
    (((hinv _ (hVsub hz).2.1).2.symm.trans (congrArg (T.face f) h)).trans
      (hinv _ (hVsub hz').2.1).2)
  refine (isOrientationPreservingAt_iff_det_pos hder
    (eventually_of_mem (hVo.mem_nhds hzV) fun z hz => hhc.continuousAt (hVo.mem_nhds hz))).1 ?_
  have hFpos : PositivelyEmbeds S.orientation (T.face f) ((inv ∘ ψ) z₀) := by
    rw [Function.comp_apply, hinv₀]
    exact positivelyEmbeds_of_mfderiv hI hy₀ hFc hFd (T.face_positive f y₀ hy₀)
  refine hFpos.isOrientationPreservingAt hVo hzV hhc hhi hI
    (hinv _ (hVsub hzV).2.1).1 hFc (T.face_injOn f) ?_
  refine PositivelyEmbeds.congr (positivelyEmbeds_of_mfderiv hU hz₀ hψc hψd hψp) ?_
  filter_upwards [hψev] with z hz
  exact (hinv _ hz.1).2.symm

end Canon.IdealTriangulation

end
