/-
The inverse of a smooth homeomorphism with invertible differentials is smooth, for any model with
corners.
-/
import Canon.Lemmas.Manifold.ParametrisationInverse
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Smooth homeomorphisms with invertible differentials, with corners

The inverse function theorem does not hold at boundary points, but only its existence part fails
there: once a smooth map between manifolds with corners is known to be a homeomorphism, and its
differential is bijective at every point, the inverse is smooth.  In charts this is
`ContDiffOn.contDiffWithinAt_of_leftInverse`, the range of a model with corners being a set of
unique differentiability.

## Main results

* `Manifold.contMDiff_homeomorph_symm_of_bijective_mfderiv`: the inverse is smooth.
* `Manifold.exists_diffeomorph_eq_of_isClosedMap`: a smooth closed bijection with bijective
  differentials is a diffeomorphism.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

/-- The inverse of a smooth homeomorphism whose differential is bijective everywhere is smooth,
whatever the models with corners. -/
theorem contMDiff_homeomorph_symm_of_bijective_mfderiv (e : M ≃ₜ N)
    (he : ContMDiff I J ∞ e) (hd : ∀ x, Bijective (mfderiv I J e x)) :
    ContMDiff J I ∞ e.symm := by
  intro y
  rw [contMDiffAt_iff]
  refine ⟨e.symm.continuous.continuousAt, ?_⟩
  set x := e.symm y with hx
  set φ := extChartAt I x with hφ
  set ψ := extChartAt J y with hψ
  have hexy : e x = y := e.apply_symm_apply y
  -- the two domains
  obtain ⟨O, hO, hOs⟩ : ∃ O : Set E, IsOpen O ∧
      φ.target ∩ φ.symm ⁻¹' (e ⁻¹' ψ.source) = O ∩ range I := by
    refine ⟨I.symm ⁻¹' ((chartAt H x).target ∩
      (chartAt H x).symm ⁻¹' (e ⁻¹' ψ.source)), ?_, ?_⟩
    · exact ((chartAt H x).isOpen_inter_preimage_symm
        ((isOpen_extChartAt_source y).preimage e.continuous)).preimage I.continuous_symm
    · rw [hφ, extChartAt_target]
      ext z
      simp only [extChartAt_coe_symm, mem_inter_iff, mem_preimage, comp_apply]
      tauto
  have hs : UniqueDiffOn ℝ (φ.target ∩ φ.symm ⁻¹' (e ⁻¹' ψ.source)) := by
    rw [hOs, inter_comm]
    exact I.uniqueDiffOn.inter hO
  have hcd : ContDiffOn ℝ ∞ (ψ ∘ e ∘ φ.symm) (φ.target ∩ φ.symm ⁻¹' (e ⁻¹' ψ.source)) :=
    (contMDiff_iff.1 he).2 x y
  have hy₀ : ψ y ∈ ψ.target ∩ ψ.symm ⁻¹' (e.symm ⁻¹' φ.source) := by
    refine ⟨mem_extChartAt_target y, ?_⟩
    change e.symm (ψ.symm (ψ y)) ∈ φ.source
    rw [ψ.left_inv (mem_extChartAt_source y)]
    exact mem_extChartAt_source x
  have hmain : ContDiffWithinAt ℝ ∞ (φ ∘ e.symm ∘ ψ.symm)
      (ψ.target ∩ ψ.symm ⁻¹' (e.symm ⁻¹' φ.source)) (ψ y) := by
    refine hcd.contDiffWithinAt_of_leftInverse (by simp) hs ?_ ?_ ?_ hy₀ ?_
    · exact (continuousOn_extChartAt x).comp
        (e.symm.continuous.comp_continuousOn
          ((continuousOn_extChartAt_symm y).mono inter_subset_left)) fun z hz => hz.2
    · intro z hz
      refine ⟨φ.map_source hz.2, ?_⟩
      change e (φ.symm (φ (e.symm (ψ.symm z)))) ∈ ψ.source
      rw [φ.left_inv hz.2, e.apply_symm_apply]
      exact ψ.map_target hz.1
    · intro z hz
      change ψ (e (φ.symm (φ (e.symm (ψ.symm z))))) = z
      rw [φ.left_inv hz.2, e.apply_symm_apply, ψ.right_inv hz.1]
    · have hval : (φ ∘ e.symm ∘ ψ.symm) (ψ y) = φ x := by
        change φ (e.symm (ψ.symm (ψ y))) = φ x
        rw [ψ.left_inv (mem_extChartAt_source y)]
      have hxO : φ x ∈ O := by
        have h : φ x ∈ φ.target ∩ φ.symm ⁻¹' (e ⁻¹' ψ.source) := by
          refine ⟨mem_extChartAt_target x, ?_⟩
          change e (φ.symm (φ x)) ∈ ψ.source
          rw [φ.left_inv (mem_extChartAt_source x), hexy]
          exact mem_extChartAt_source y
        rw [hOs] at h
        exact h.1
      have hder : fderivWithin ℝ (ψ ∘ e ∘ φ.symm) (φ.target ∩ φ.symm ⁻¹' (e ⁻¹' ψ.source))
          (φ x) = mfderiv I J e x := by
        rw [hOs, inter_comm, fderivWithin_inter (hO.mem_nhds hxO),
          (he.mdifferentiableAt (by simp)).mfderiv]
        simp only [writtenInExtChartAt, hexy, hψ, hφ]
      rw [hval, hder]
      exact ⟨ContinuousLinearEquiv.ofBijective (mfderiv I J e x)
        (LinearMap.ker_eq_bot_of_injective (hd x).1)
        (LinearMap.range_eq_top_of_surjective _ (hd x).2),
        ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
  exact hmain.mono_of_mem_nhdsWithin (inter_mem (extChartAt_target_mem_nhdsWithin y)
    (mem_nhdsWithin_of_mem_nhds (extChartAt_preimage_mem_nhds
      (e.symm.continuous.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds x)))))

/-- A smooth closed bijection with bijective differential at every point is a diffeomorphism,
whatever the models with corners. -/
theorem exists_diffeomorph_eq_of_isClosedMap {f : M → N} (hf : ContMDiff I J ∞ f)
    (hbij : Bijective f) (hcl : IsClosedMap f) (hd : ∀ x, Bijective (mfderiv I J f x)) :
    ∃ e : M ≃ₘ^∞⟮I, J⟯ N, ⇑e = f := by
  let h : M ≃ₜ N := (Equiv.ofBijective f hbij).toHomeomorphOfContinuousClosed hf.continuous hcl
  exact ⟨{ toEquiv := h.toEquiv
           contMDiff_toFun := hf
           contMDiff_invFun := contMDiff_homeomorph_symm_of_bijective_mfderiv h hf hd }, rfl⟩

end Manifold
