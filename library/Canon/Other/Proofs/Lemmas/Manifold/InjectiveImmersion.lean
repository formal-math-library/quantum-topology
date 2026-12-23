import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Injective maps into a vector space with bijective differential

A smooth injective map of a boundaryless manifold into a finite-dimensional vector space with
everywhere bijective differential is open and has a smooth inverse on its range.
-/

open Filter Function Set
open scoped Manifold Topology ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : M → V}

/-- A smooth injective map with bijective differential at a point has a neighbourhood of the image
point in its range, and any left inverse is smooth there. -/
theorem map_nhds_and_contMDiffAt_of_leftInverse (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) (x : M)
    (hbij : Bijective (mfderiv I 𝓘(ℝ, V) f x)) :
    map f (𝓝 x) = 𝓝 (f x) ∧
      ∀ g : V → M, LeftInverse g f → ContMDiffAt 𝓘(ℝ, V) I ∞ g (f x) := by
  set e := extChartAt I x with he
  have hopen : e.target ∈ 𝓝 (e x) := extChartAt_target_mem_nhds (I := I) x
  have hh : ContDiffAt ℝ ∞ (f ∘ e.symm) (e x) := by
    have h1 : ContMDiffAt 𝓘(ℝ, E) I ∞ e.symm (e x) :=
      (contMDiffOn_extChartAt_symm x).contMDiffAt hopen
    exact ((hf _).comp (e x) h1).contDiffAt
  have hd : mfderiv I 𝓘(ℝ, V) f x = fderiv ℝ (f ∘ e.symm) (e x) := by
    rw [((hf x).mdifferentiableAt (by simp)).mfderiv]
    simp [writtenInExtChartAt, he, I.range_eq_univ]
    rfl
  let L : E ≃L[ℝ] V :=
    haveI : FiniteDimensional ℝ V :=
      Module.Finite.of_surjective (fderiv ℝ (f ∘ e.symm) (e x)).toLinearMap
        (by have h := hbij.2; rw [hd] at h; exact h)
    (LinearEquiv.ofBijective (fderiv ℝ (f ∘ e.symm) (e x)).toLinearMap
      (by have h := hbij; rw [hd] at h; exact h)).toContinuousLinearEquiv
  have hL : HasFDerivAt (f ∘ e.symm) (L : E →L[ℝ] V) (e x) :=
    (hh.differentiableAt (by simp)).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hs := hh.hasStrictFDerivAt' hL hn
  have hfx : (f ∘ e.symm) (e x) = f x := congrArg f (extChartAt_to_inv (I := I) x)
  have hsymm : map e.symm (𝓝 (e x)) = 𝓝 x := by
    have := map_extChartAt_symm_nhdsWithin_range (I := I) x
    rwa [I.range_eq_univ, nhdsWithin_univ] at this
  constructor
  · rw [← hsymm, map_map, hs.map_nhds_eq_of_equiv, hfx]
  · intro g hg
    have hl := hh.to_localInverse hL hn
    have heq : g =ᶠ[𝓝 (f x)] e.symm ∘ hh.localInverse hL hn := by
      have := hs.eventually_right_inverse
      rw [hfx] at this
      filter_upwards [this] with y hy
      exact (congrArg g hy.symm).trans (hg _)
    rw [hfx] at hl
    refine ContMDiffAt.congr_of_eventuallyEq ?_ heq
    have h1 : ContMDiffAt 𝓘(ℝ, E) I ∞ e.symm (hh.localInverse hL hn (f x)) := by
      have hli := hh.localInverse_apply_image hL hn
      rw [hfx] at hli
      rw [hli]
      exact (contMDiffOn_extChartAt_symm x).contMDiffAt hopen
    exact h1.comp (f x) hl.contMDiffAt

/-- A smooth injective map with everywhere bijective differential is an open embedding. -/
theorem isOpenEmbedding_of_bijective_mfderiv (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) (hinj : Injective f)
    (hbij : ∀ x, Bijective (mfderiv I 𝓘(ℝ, V) f x)) : Topology.IsOpenEmbedding f :=
  .of_continuous_injective_isOpenMap hf.continuous hinj
    (isOpenMap_iff_nhds_le.2 fun x => (map_nhds_and_contMDiffAt_of_leftInverse hf x (hbij x)).1.ge)

end Canon
