import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph

/-!
# The inverse function theorem at interior points

The extended chart at an interior point is a local diffeomorphism there, so a map into a manifold
without boundary with bijective differential at an interior point is one as well.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {x : M}

/-- The extended chart at an interior point is a local diffeomorphism there onto the model vector
space. -/
theorem isLocalDiffeomorphAt_extChartAt (hx : I.IsInteriorPoint x) :
    IsLocalDiffeomorphAt I 𝓘(ℝ, E) ∞ (extChartAt I x) x := by
  let e := extChartAt I x
  refine ⟨{ toPartialEquiv :=
              { toFun := e
                invFun := e.symm
                source := e.source ∩ e ⁻¹' interior e.target
                target := interior e.target
                map_source' := fun y hy => hy.2
                map_target' := fun p hp => ⟨e.map_target (interior_subset hp),
                  show e (e.symm p) ∈ interior e.target by
                    rwa [e.right_inv (interior_subset hp)]⟩
                left_inv' := fun y hy => e.left_inv hy.1
                right_inv' := fun p hp => e.right_inv (interior_subset hp) }
            open_source := (continuousOn_extChartAt x).isOpen_inter_preimage
              (isOpen_extChartAt_source x) isOpen_interior
            open_target := isOpen_interior
            contMDiffOn_toFun := contMDiffOn_extChartAt.mono fun y hy => by
              rw [← extChartAt_source I]
              exact hy.1
            contMDiffOn_invFun := (contMDiffOn_extChartAt_symm x).mono interior_subset },
    ⟨mem_extChartAt_source x, (I.isInteriorPoint_iff).1 hx⟩, fun _ _ => rfl⟩

variable [FiniteDimensional ℝ E] {f : M → N} {U : Set M}

/-- A map smooth near an interior point, with bijective differential there and an interior point as
image, is a local diffeomorphism at that point. -/
theorem isLocalDiffeomorphAt_of_bijective_mfderiv_of_interior_image (hx : I.IsInteriorPoint x)
    (hfx' : J.IsInteriorPoint (f x))
    (hU : U ∈ 𝓝 x) (hf : ContMDiffOn I J ∞ f U) (hbij : Bijective (mfderiv I J f x)) :
    IsLocalDiffeomorphAt I J ∞ f x := by
  set e := extChartAt I x
  set e' := extChartAt J (f x)
  set p := e x
  set h := e' ∘ f ∘ e.symm with hh
  have hte : e.target ∈ 𝓝 p := mem_interior_iff_mem_nhds.1 (I.isInteriorPoint_iff.1 hx)
  have hsymm : Tendsto e.symm (𝓝 p) (𝓝 x) := by
    have := continuousAt_extChartAt_symm (I := I) x
    rwa [ContinuousAt, extChartAt_to_inv] at this
  have hfx : ContMDiffAt I J ∞ f x := hf.contMDiffAt hU
  obtain ⟨D, hDsub, hDo, hpD⟩ := mem_nhds_iff.1 (inter_mem hte
    (hsymm (inter_mem (interior_mem_nhds.2 hU)
      (hfx.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := J) (f x))))))
  have hhD : ContDiffOn ℝ ∞ h D := by
    refine ContMDiffOn.contDiffOn fun q hq => ?_
    obtain ⟨hqt, hqU, hqf⟩ := hDsub hq
    exact ((contMDiffAt_extChartAt' (by simpa [e'] using hqf)).comp q
      ((hf.contMDiffAt (mem_interior_iff_mem_nhds.1 hqU)).comp q
        ((contMDiffOn_extChartAt_symm x).contMDiffAt
          (mem_of_superset (hDo.mem_nhds hq) fun r hr => (hDsub hr).1)))).contMDiffWithinAt
  have hd : mfderiv I J f x = fderiv ℝ h p := by
    rw [(hfx.mdifferentiableAt (by simp)).mfderiv]
    exact fderivWithin_of_mem_nhds (mem_of_superset hte (extChartAt_target_subset_range x))
  have : FiniteDimensional ℝ F :=
    Module.Finite.of_surjective (fderiv ℝ h p).toLinearMap
      (by have h := hbij.2; rw [hd] at h; exact h)
  let L : E ≃L[ℝ] F :=
    (LinearEquiv.ofBijective (fderiv ℝ h p).toLinearMap
      (by have h := hbij; rw [hd] at h; exact h)).toContinuousLinearEquiv
  have hhp : ContDiffAt ℝ ∞ h p := hhD.contDiffAt (hDo.mem_nhds hpD)
  have hL : HasFDerivAt h (L : E →L[ℝ] F) p := (hhp.differentiableAt (by simp)).hasFDerivAt
  have hs := hhp.hasStrictFDerivAt' hL (by simp)
  have hev : ∀ᶠ q in 𝓝 p, q ∈ D ∧ fderiv ℝ h q ∈ range ((↑) : (E ≃L[ℝ] F) → E →L[ℝ] F) ∧
      q ∈ (hs.toOpenPartialHomeomorph h).source := by
    refine (hDo.eventually_mem hpD).and (Eventually.and ?_
      ((hs.toOpenPartialHomeomorph h).open_source.mem_nhds hs.mem_toOpenPartialHomeomorph_source))
    exact (hhp.continuousAt_fderiv (by simp)).preimage_mem_nhds
      (ContinuousLinearEquiv.isOpen.mem_nhds ⟨L, hL.fderiv.symm⟩)
  obtain ⟨V, hV, hVo, hpV⟩ := eventually_nhds_iff.1 hev
  have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ h p := by
    refine isLocalDiffeomorphAt_of_injOn hVo
      ((hhD.mono fun q hq => (hV q hq).1).contMDiffOn) ?_ (fun q hq => ?_) hpV
    · exact fun q hq q' hq' hqq' =>
        (hs.toOpenPartialHomeomorph h).injOn (hV q hq).2.2 (hV q' hq').2.2 hqq'
    · obtain ⟨A, hA⟩ := (hV q hq).2.1
      rw [mfderiv_eq_fderiv, ← hA]
      exact A.bijective
  have he' : IsLocalDiffeomorphAt J 𝓘(ℝ, F) ∞ e' (f x) :=
    isLocalDiffeomorphAt_extChartAt hfx'
  refine he'.of_comp hfx.continuousAt ?_
  refine IsLocalDiffeomorphAt.congr_of_eventuallyEq
    (f := h ∘ e) ((isLocalDiffeomorphAt_extChartAt hx).comp 𝓘(ℝ, F) F hloc) ?_
  filter_upwards [extChartAt_source_mem_nhds (I := I) x] with y hy
  simp only [hh, comp_apply, e, (extChartAt I x).left_inv hy]

/-- A map smooth near an interior point into a manifold without boundary, with bijective
differential there, is a local diffeomorphism at that point. -/
theorem isLocalDiffeomorphAt_of_bijective_mfderiv_of_isInteriorPoint [J.Boundaryless]
    (hx : I.IsInteriorPoint x)
    (hU : U ∈ 𝓝 x) (hf : ContMDiffOn I J ∞ f U) (hbij : Bijective (mfderiv I J f x)) :
    IsLocalDiffeomorphAt I J ∞ f x :=
  isLocalDiffeomorphAt_of_bijective_mfderiv_of_interior_image hx
    BoundarylessManifold.isInteriorPoint hU hf hbij

end Canon
