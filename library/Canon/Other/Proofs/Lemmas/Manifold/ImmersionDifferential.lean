import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Differentials of immersions

An immersion has injective differentials.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners 𝕜 E'' G} {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {n : ℕ∞ω} {f : M → N} {x : M}

/-- An immersion has an injective differential. -/
theorem injective_mfderiv_of_isImmersionAt [IsManifold I n M] [IsManifold J n N]
    (h : _root_.Manifold.IsImmersionAt I J n f x) (hn : n ≠ 0) :
    Injective (mfderiv I J f x) := by
  set φ := h.domChart.extend I
  set ψ := h.codChart.extend J
  have hf : MDifferentiableAt I J f x := h.contMDiffAt.mdifferentiableAt hn
  have hφ : MDifferentiableAt I 𝓘(𝕜, E) φ x :=
    (OpenPartialHomeomorph.contMDiffAt_extend h.domChart_mem_maximalAtlas h.mem_domChart_source).mdifferentiableAt hn
  have hψ : MDifferentiableAt J 𝓘(𝕜, E'') ψ (f x) :=
    (OpenPartialHomeomorph.contMDiffAt_extend h.codChart_mem_maximalAtlas h.mem_codChart_source).mdifferentiableAt hn
  have hs : h.domChart.source ∈ 𝓝 x := h.domChart.open_source.mem_nhds h.mem_domChart_source
  set L : E →L[𝕜] E'' :=
    (h.equiv : _ →L[𝕜] E'').comp (ContinuousLinearMap.inl 𝕜 E h.complement)
  have hL : Injective L := h.equiv.injective.comp fun a b hab ↦ congrArg Prod.fst hab
  have heq : ψ ∘ f =ᶠ[𝓝 x] L ∘ φ := by
    filter_upwards [hs] with y hy
    have hy' : φ y ∈ φ.target := φ.map_source (by rwa [OpenPartialHomeomorph.extend_source])
    have := h.writtenInCharts hy'
    simpa [φ, ψ, L, h.domChart.left_inv hy] using this
  have key : mfderiv I 𝓘(𝕜, E'') (ψ ∘ f) x = L.comp (mfderiv I 𝓘(𝕜, E) φ x) := by
    rw [heq.mfderiv_eq]
    exact (L.hasMFDerivAt.comp x hφ.hasMFDerivAt).mfderiv
  have hinj : Injective (mfderiv I 𝓘(𝕜, E) φ x) := by
    have hsymm : MDifferentiableWithinAt 𝓘(𝕜, E) I φ.symm (range I) (φ x) :=
      (((contMDiffOn_extend_symm h.domChart_mem_maximalAtlas) (φ x)
        ⟨h.domChart x, h.domChart.map_source h.mem_domChart_source, rfl⟩
          ).mdifferentiableWithinAt hn).mono_of_mem_nhdsWithin
        (h.domChart.extend_target' (I := I) ▸
          h.domChart.extend_target_mem_nhdsWithin h.mem_domChart_source)
    have hid : φ.symm ∘ φ =ᶠ[𝓝 x] id := by
      filter_upwards [hs] with y hy using OpenPartialHomeomorph.extend_left_inv _ hy
    have hc := hsymm.hasMFDerivWithinAt.comp x (hφ.hasMFDerivAt.hasMFDerivWithinAt (s := univ))
      (fun y _ ↦ ⟨_, rfl⟩)
    have hc' := (hc.congr_of_eventuallyEq (f₁ := id)
      (by rw [nhdsWithin_univ]; exact hid.symm) hid.eq_of_nhds.symm)
    have := hasMFDerivAt_unique (hasMFDerivWithinAt_univ.1 hc') (hasMFDerivAt_id x)
    intro a b hab
    simpa using (DFunLike.congr_fun this a).symm.trans
      ((congrArg (mfderivWithin 𝓘(𝕜, E) I φ.symm (range I) (φ x)) hab).trans
        (DFunLike.congr_fun this b))
  intro a b hab
  have h₁ := (hψ.hasMFDerivAt.comp x hf.hasMFDerivAt).mfderiv
  rw [key] at h₁
  refine hinj (hL ?_)
  have := congrArg (mfderiv J 𝓘(𝕜, E'') ψ (f x)) hab
  exact (DFunLike.congr_fun h₁ a).trans (this.trans (DFunLike.congr_fun h₁ b).symm)

end Canon.Manifold
