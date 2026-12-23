/-
Sections of submersions onto finite-dimensional manifolds.
-/
import Canon.Lemmas.Manifold.SubmersionChart

/-!
# Sections of submersions of Banach manifolds

A smooth map of a manifold modelled on any normed space onto a finite-dimensional manifold has
smooth local sections through the points where its differential is surjective: it restricts to a
local diffeomorphism on a finite-dimensional slice in a chart.

## Main results

* `Manifold.exists_contMDiffAt_section_of_finiteDimensional`: the section.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

/-- A smooth map to a finite-dimensional manifold with surjective differential at `p` has a
smooth local section through `p`, whatever the dimension of its source. -/
theorem exists_contMDiffAt_section_of_finiteDimensional {f : M → N} (hf : ContMDiff J I ∞ f)
    {p : M} (hsurj : Surjective (mfderiv J I f p)) :
    ∃ g : N → M, g (f p) = p ∧ (∀ᶠ y in 𝓝 (f p), ContMDiffAt I J ∞ g y) ∧
      ∀ᶠ y in 𝓝 (f p), f (g y) = y := by
  obtain ⟨R, hR⟩ := LinearMap.exists_rightInverse_of_surjective
    (show F →ₗ[ℝ] E from (mfderiv J I f p).toLinearMap) (LinearMap.range_eq_top.2 hsurj)
  set c : F := extChartAt J p p
  set L : E →L[ℝ] F := LinearMap.toContinuousLinearMap R
  set h : E → M := fun w => (extChartAt J p).symm (c + L w)
  set φ : E → E := fun w => extChartAt I (f p) (f (h w))
  have hT : IsOpen (extChartAt J p).target := isOpen_extChartAt_target p
  have hL : Continuous fun w : E => c + L w := continuous_const.add L.continuous
  have hA : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ fun w : E => c + L w :=
    (contDiff_const.add L.contDiff).contMDiff
  have hh : ContMDiffOn 𝓘(ℝ, E) J ∞ h ((fun w => c + L w) ⁻¹' (extChartAt J p).target) :=
    (contMDiffOn_extChartAt_symm p).comp hA.contMDiffOn fun w hw => hw
  set W : Set E := (fun w => c + L w) ⁻¹' (extChartAt J p).target ∩
    (f ∘ h) ⁻¹' (extChartAt I (f p)).source
  have hWo : IsOpen W := (hf.continuous.comp_continuousOn hh.continuousOn).isOpen_inter_preimage
    (hT.preimage hL) (isOpen_extChartAt_source _)
  have h0 : h 0 = p := by simp [h, c]
  have h0W : (0 : E) ∈ W :=
    ⟨by simp [c], by rw [mem_preimage, comp_apply, h0]; exact mem_extChartAt_source _⟩
  have hφ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ W :=
    (contMDiffOn_extChartAt (x := f p)).comp
      (hf.comp_contMDiffOn (hh.mono inter_subset_left))
      fun w hw => by rw [← extChartAt_source (I := I)]; exact hw.2
  have hd : HasFDerivAt φ (ContinuousLinearMap.id ℝ E) 0 := by
    have hfd := ((hf p).mdifferentiableAt (by simp)).hasMFDerivAt.2
    rw [J.range_eq_univ] at hfd
    have hfd' : HasFDerivAt (writtenInExtChartAt J I p f)
        (show F →L[ℝ] E from mfderiv J I f p) c := hasFDerivWithinAt_univ.1 hfd
    have hA' : HasFDerivAt (fun w : E => c + L w) L 0 :=
      L.hasFDerivAt.const_add c
    have hfd0 : HasFDerivAt (writtenInExtChartAt J I p f)
        (show F →L[ℝ] E from mfderiv J I f p) (c + L 0) := by simpa using hfd'
    refine (hfd0.comp (0 : E) hA').congr_fderiv ?_
    ext w
    exact congrArg (fun T : E →ₗ[ℝ] E => T w) hR
  obtain ⟨e, h0e, hes, hev, -, hei⟩ :=
    exists_openPartialHomeomorph_of_bijective_fderiv (J := 𝓘(ℝ, E)) hWo h0W hφ (by
      simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, PartialEquiv.refl_symm,
        comp_id, id_eq]
      rw [hd.fderiv]
      exact bijective_id)
  have e0 : e 0 = extChartAt I (f p) (f p) := by rw [hev 0 h0e]; simp [φ, h0]
  set g : N → M := fun y => h (e.symm (extChartAt I (f p) y))
  set S : Set N := (extChartAt I (f p)).source ∩ extChartAt I (f p) ⁻¹' e.target
  have hSo : IsOpen S :=
    (continuousOn_extChartAt (f p)).isOpen_inter_preimage (isOpen_extChartAt_source _) e.open_target
  have hpS : f p ∈ S :=
    ⟨mem_extChartAt_source _, by rw [mem_preimage, ← e0]; exact e.map_source h0e⟩
  refine ⟨g, ?_, ?_, ?_⟩
  · show h (e.symm (extChartAt I (f p) (f p))) = p
    rw [← e0, e.left_inv h0e, h0]
  · filter_upwards [hSo.mem_nhds hpS] with y hy
    have h1 : e.symm (extChartAt I (f p) y) ∈ W := (hes (e.map_target hy.2)).1
    refine ((hh.contMDiffAt ((hT.preimage hL).mem_nhds h1.1)).comp _
      (hei.contMDiffAt (e.open_target.mem_nhds hy.2))).comp y (contMDiffAt_extChartAt' ?_)
    rw [← extChartAt_source (I := I)]; exact hy.1
  · filter_upwards [hSo.mem_nhds hpS] with y hy
    have h1 : e.symm (extChartAt I (f p) y) ∈ W := (hes (e.map_target hy.2)).1
    refine (extChartAt I (f p)).injOn h1.2 hy.1 ?_
    have h2 := hev _ (e.map_target hy.2)
    rw [e.right_inv hy.2] at h2
    exact h2.symm

end Manifold
