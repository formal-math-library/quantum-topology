import Canon.Other.Proofs.Manifold.Orientation
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Blending local extensions of a map of a compact set

Smooth maps, each given near a point of a compact set, that agree with one map on the set and
have their differentials at its points in prescribed convex sets are blended, chart by chart in
the target, into one smooth map near the whole compact set with the same properties.

## Main result

* `Canon.exists_contMDiffOn_extension_of_local`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold Topology ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Where a map into a vector space vanishes, the differential of its product with a function is
the value of the function times its differential. -/
theorem hasMFDerivAt_smul_of_eq_zero {h : M → ℝ} {D : M → F} {y : M} {D' : E →L[ℝ] F}
    (hh : MDifferentiableAt I 𝓘(ℝ) h y) (hD : HasMFDerivAt I 𝓘(ℝ, F) D y D') (h0 : D y = 0) :
    HasMFDerivAt I 𝓘(ℝ, F) (fun x => h x • D x) y (h y • D') := by
  refine ⟨hh.continuousAt.smul hD.continuousAt, ?_⟩
  have h₁ := hh.hasMFDerivAt.2
  have h₂ := hD.2
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    CompTriple.comp_eq] at h₁ h₂ ⊢
  refine ((h₁.smul h₂).congr_fderiv ?_ :)
  ext v
  simp [h0]
  exact smul_zero _

variable [IsManifold J ∞ N] [J.Boundaryless] [T2Space M]

/-- Local smooth maps that agree with one map on a compact set and have their differentials at
its points in given convex sets give one such map near the whole set. -/
theorem exists_contMDiffOn_extension_of_local {K : Set M} (hK : IsCompact K) (g : M → N)
    (P : M → Set (E →L[ℝ] F)) (hP : ∀ y ∈ K, Convex ℝ (P y))
    (hloc : ∀ x ∈ K, ∃ U, IsOpen U ∧ x ∈ U ∧ ∃ f : M → N, ContMDiffOn I J ∞ f U ∧
      ∀ y ∈ K ∩ U, f y = g y ∧ differential I J f y ∈ P y) :
    ∃ O : Set M, IsOpen O ∧ K ⊆ O ∧ ∃ G : M → N, ContMDiffOn I J ∞ G O ∧
      ∀ y ∈ K, G y = g y ∧ differential I J G y ∈ P y := by
  classical
  have hloc' : ∀ x : K, ∃ U, IsOpen U ∧ (x : M) ∈ U ∧ ∃ f : M → N, ContMDiffOn I J ∞ f U ∧
      (∀ y ∈ U, f y ∈ (extChartAt J (g x)).source) ∧
      ∀ y ∈ K ∩ U, f y = g y ∧ differential I J f y ∈ P y := fun x => by
    obtain ⟨U, hU, hxU, f, hf, hfg⟩ := hloc x x.2
    refine ⟨U ∩ f ⁻¹' (extChartAt J (g x)).source,
      hf.continuousOn.isOpen_inter_preimage hU (isOpen_extChartAt_source _),
      ⟨hxU, ?_⟩, f, hf.mono inter_subset_left, fun y hy => hy.2, fun y hy => hfg y ⟨hy.1, hy.2.1⟩⟩
    show f x ∈ (extChartAt J (g x)).source
    rw [(hfg x ⟨x.2, hxU⟩).1]
    exact mem_extChartAt_source _
  choose U hU hxU f hf hfc hfg using hloc'
  choose χ hχ using fun x : K =>
    (SmoothBumpFunction.nhds_basis_tsupport (I := I) (x : M)).mem_iff.1 ((hU x).mem_nhds (hxU x))
  let V : K → Set M := fun x => interior {y | χ x y = 1} ∩ U x
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover V (fun x => isOpen_interior.inter (hU x)) fun y hy =>
    mem_iUnion.2 ⟨⟨y, hy⟩, mem_interior_iff_mem_nhds.2 (χ ⟨y, hy⟩).eventuallyEq_one, hxU _⟩
  suffices ∀ t : Finset K, ∃ O : Set M, IsOpen O ∧ (∀ x ∈ t, K ∩ V x ⊆ O) ∧ ∃ G : M → N,
      ContMDiffOn I J ∞ G O ∧ ∀ y ∈ K ∩ O, G y = g y ∧ differential I J G y ∈ P y by
    obtain ⟨O, hO, hsub, G, hG, hGg⟩ := this t
    have hKO : K ⊆ O := fun y hy => by
      obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (ht hy)
      exact hsub x hx ⟨hy, hyx⟩
    exact ⟨O, hO, hKO, G, hG, fun y hy => hGg y ⟨hy, hKO hy⟩⟩
  intro t
  induction t using Finset.induction with
  | empty => exact ⟨∅, isOpen_empty, by simp, g, fun y hy => hy.elim, fun y hy => hy.2.elim⟩
  | insert x t _ ih =>
    obtain ⟨O, hO, hsub, G, hG, hGg⟩ := ih
    set c := extChartAt J (g x)
    set ρ : M → ℝ := ⇑(χ x)
    set mix : M → F := fun y => c (f x y) + (1 - ρ y) • (c (G y) - c (f x y)) with hmix
    set G' : M → N := fun y => if y ∈ tsupport ρ then c.symm (mix y) else G y with hG'
    have hρ : ContMDiff I 𝓘(ℝ) ∞ ρ := (χ x).contMDiff
    have hsupp : tsupport ρ ⊆ U x := (hχ x).2
    have hoff : ∀ y ∉ tsupport ρ, ρ y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport hy
    have hV : ∀ y ∈ V x, G' =ᶠ[𝓝 y] f x := fun y hy => by
      filter_upwards [(isOpen_interior.inter (hU x)).mem_nhds hy] with z hz
      have h1 : ρ z = 1 := interior_subset (s := {y | χ x y = 1}) hz.1
      have h2 : z ∈ tsupport ρ := subset_closure (by simp [h1])
      simp only [hG']
      rw [if_pos h2, hmix]
      simp only [h1, sub_self, zero_smul, add_zero]
      exact c.left_inv (hfc x z hz.2)
    set W := (O ∩ U x) ∩ G ⁻¹' c.source with hWdef
    have hW : IsOpen W := (hG.continuousOn.mono inter_subset_left).isOpen_inter_preimage
      (hO.inter (hU x)) (isOpen_extChartAt_source _)
    have hc : ContMDiffOn J 𝓘(ℝ, F) ∞ c c.source := by
      rw [extChartAt_source]; exact contMDiffOn_extChartAt
    have hcf : ∀ y ∈ U x, ContMDiffAt I 𝓘(ℝ, F) ∞ (c ∘ f x) y := fun y hy =>
      (hc.contMDiffAt ((isOpen_extChartAt_source _).mem_nhds (hfc x y hy))).comp y
        ((hf x).contMDiffAt ((hU x).mem_nhds hy))
    have hcG : ∀ y ∈ W, ContMDiffAt I 𝓘(ℝ, F) ∞ (c ∘ G) y := fun y hy =>
      (hc.contMDiffAt ((isOpen_extChartAt_source _).mem_nhds hy.2)).comp y
        (hG.contMDiffAt (hO.mem_nhds hy.1.1))
    have hρ1 : ∀ y, ContMDiffAt I 𝓘(ℝ) ∞ (fun z => 1 - ρ z) y := fun y =>
      (contMDiffAt_const (c := (1 : ℝ))).sub (hρ y)
    have hmixs : ∀ y ∈ W, ContMDiffAt I 𝓘(ℝ, F) ∞ mix y := fun y hy =>
      (hcf y hy.1.2).add ((hρ1 y).smul
        ((hcG y hy).sub (hcf y hy.1.2)))
    set W' := W ∩ mix ⁻¹' c.target with hW'def
    have hmixc : ContinuousOn mix W := fun y hy => (hmixs y hy).continuousAt.continuousWithinAt
    have hW' : IsOpen W' := hmixc.isOpen_inter_preimage hW (isOpen_extChartAt_target _)
    have hmid : ∀ y ∈ W', G' =ᶠ[𝓝 y] c.symm ∘ mix := fun y hy => by
      filter_upwards [hW'.mem_nhds hy] with z hz
      rcases em (z ∈ tsupport ρ) with h | h
      · simp only [hG']; rw [if_pos h]; rfl
      · simp only [hG']
        rw [if_neg h, comp_apply, hmix]
        simp only [hoff z h, sub_zero, one_smul, add_sub_cancel]
        exact (c.left_inv hz.1.2).symm
    have hout : ∀ y ∈ O \ tsupport ρ, G' =ᶠ[𝓝 y] G := fun y hy => by
      filter_upwards [(isClosed_tsupport ρ).isOpen_compl.mem_nhds hy.2] with z hz
      simp only [hG']
      rw [if_neg hz]
    refine ⟨(O \ tsupport ρ) ∪ V x ∪ W', ((hO.sdiff (isClosed_tsupport ρ)).union
      (isOpen_interior.inter (hU x))).union hW', ?_, G', fun y hy => ?_, fun y hy => ?_⟩
    · intro z hz y hy
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact .inl (.inr hy.2)
      · have hyO := hsub z hz hy
        by_cases hys : y ∈ tsupport ρ
        · have hyU := hsupp hys
          obtain ⟨hGy, -⟩ := hGg y ⟨hy.1, hyO⟩
          obtain ⟨hfy, -⟩ := hfg x y ⟨hy.1, hyU⟩
          have hs : G y ∈ c.source := by rw [hGy, ← hfy]; exact hfc x y hyU
          refine .inr ⟨⟨⟨hyO, hyU⟩, hs⟩, ?_⟩
          show mix y ∈ c.target
          simp only [hmix, hGy, hfy, sub_self, smul_zero, add_zero]
          exact c.map_source (hfy ▸ hfc x y hyU)
        · exact .inl (.inl ⟨hyO, hys⟩)
    · refine ContMDiffAt.contMDiffWithinAt ?_
      rcases hy with (hy | hy) | hy
      · exact (hG.contMDiffAt (hO.mem_nhds hy.1)).congr_of_eventuallyEq (hout y hy)
      · exact ((hf x).contMDiffAt ((hU x).mem_nhds hy.2)).congr_of_eventuallyEq (hV y hy)
      · exact (((contMDiffOn_extChartAt_symm (n := ∞) (g x)).contMDiffAt
          ((isOpen_extChartAt_target _).mem_nhds hy.2)).comp y (hmixs y hy.1)).congr_of_eventuallyEq
            (hmid y hy)
    · obtain ⟨hyK, hy⟩ := hy
      rcases hy with (hy | hy) | hy
      · obtain ⟨h₁, h₂⟩ := hGg y ⟨hyK, hy.1⟩
        unfold differential
        rw [(hout y hy).self_of_nhds, (hout y hy).mfderiv_eq]
        exact ⟨h₁, h₂⟩
      · obtain ⟨h₁, h₂⟩ := hfg x y ⟨hyK, hy.2⟩
        unfold differential
        rw [(hV y hy).self_of_nhds, (hV y hy).mfderiv_eq]
        exact ⟨h₁, h₂⟩
      · obtain ⟨⟨⟨hyO, hyU⟩, hGs⟩, hyt⟩ := hy
        obtain ⟨hGy, hGP⟩ := hGg y ⟨hyK, hyO⟩
        obtain ⟨hfy, hfP⟩ := hfg x y ⟨hyK, hyU⟩
        have hW'y : y ∈ W' := ⟨⟨⟨hyO, hyU⟩, hGs⟩, hyt⟩
        have hval : mix y = c (g y) := by
          simp [hmix, hGy, hfy]
        refine ⟨?_, ?_⟩
        · rw [(hmid y hW'y).self_of_nhds, comp_apply, hval]
          exact c.left_inv (hfy ▸ hfc x y hyU)
        have hT : MDifferentiableAt 𝓘(ℝ, F) J c.symm (c (g y)) :=
          ((contMDiffOn_extChartAt_symm (n := ∞) (g x)).contMDiffAt
            ((isOpen_extChartAt_target _).mem_nhds (hval ▸ hyt))).mdifferentiableAt (by simp)
        set T : F →L[ℝ] F := differential 𝓘(ℝ, F) J c.symm (c (g y))
        have hda := (hcG y hW'y.1).mdifferentiableAt (by simp)
        have hdb := (hcf y hyU).mdifferentiableAt (by simp)
        have hρd : MDifferentiableAt I 𝓘(ℝ) (fun z => 1 - ρ z) y :=
          (hρ1 y).mdifferentiableAt (by simp)
        have hd := hdb.hasMFDerivAt.add (hasMFDerivAt_smul_of_eq_zero hρd
          (hda.hasMFDerivAt.sub hdb.hasMFDerivAt) (by simp [hGy, hfy]))
        have hA : differential I J G y = T.comp (differential I 𝓘(ℝ, F) (c ∘ G) y) := by
          have he : G =ᶠ[𝓝 y] c.symm ∘ (c ∘ G) := by
            filter_upwards [hW.mem_nhds hW'y.1] with z hz
            exact (c.left_inv hz.2).symm
          unfold differential
          rw [he.mfderiv_eq]
          exact (mfderiv_comp_of_eq hT hda (by simp [hGy])).trans
            (congrArg (fun p => (differential 𝓘(ℝ, F) J c.symm p).comp
              (differential I 𝓘(ℝ, F) (c ∘ G) y)) (show (c ∘ G) y = c (g y) from congrArg c hGy))
        have hB : differential I J (f x) y = T.comp (differential I 𝓘(ℝ, F) (c ∘ f x) y) := by
          have he : f x =ᶠ[𝓝 y] c.symm ∘ (c ∘ f x) := by
            filter_upwards [(hU x).mem_nhds hyU] with z hz
            exact (c.left_inv (hfc x z hz)).symm
          unfold differential
          rw [he.mfderiv_eq]
          exact (mfderiv_comp_of_eq hT hdb (by simp [hfy])).trans
            (congrArg (fun p => (differential 𝓘(ℝ, F) J c.symm p).comp
              (differential I 𝓘(ℝ, F) (c ∘ f x) y))
                (show (c ∘ f x) y = c (g y) from congrArg c hfy))
        have hmix' : differential I 𝓘(ℝ, F) mix y = differential I 𝓘(ℝ, F) (c ∘ f x) y +
            (1 - ρ y) • (differential I 𝓘(ℝ, F) (c ∘ G) y -
              differential I 𝓘(ℝ, F) (c ∘ f x) y) := hd.mfderiv
        have hG'd : differential I J G' y = T.comp (differential I 𝓘(ℝ, F) mix y) := by
          unfold differential
          rw [(hmid y hW'y).mfderiv_eq]
          exact (mfderiv_comp_of_eq hT ((hmixs y hW'y.1).mdifferentiableAt (by simp)) hval).trans
            (congrArg (fun p => (differential 𝓘(ℝ, F) J c.symm p).comp
              (differential I 𝓘(ℝ, F) mix y)) hval)
        have hkey : differential I J G' y =
            ρ y • differential I J (f x) y + (1 - ρ y) • differential I J G y := by
          rw [hG'd, hmix', hA, hB, T.comp_add, T.comp_smul, T.comp_sub]
          module
        rw [hkey]
        exact hP y hyK hfP hGP ((χ x).nonneg) (sub_nonneg.2 ((χ x).le_one))
          (add_sub_cancel _ _)

end Canon

end
