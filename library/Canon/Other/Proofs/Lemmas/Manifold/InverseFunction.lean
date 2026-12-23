import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Injective smooth maps with bijective differential are local diffeomorphisms

A map from a manifold with boundaryless model to a manifold without boundary which is smooth and
injective on an open set, with bijective differential there, is a local diffeomorphism at each point
of that set. Into a vector space injectivity is automatic near a point where the differential is
bijective.
-/

open Filter Function Set
open scoped Manifold Topology ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [Nonempty M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [BoundarylessManifold J N]
  {f : M → N} {x : M} {U : Set M}

/-- A map smooth and injective on an open set about a point, with bijective differential at that
point, maps neighbourhoods of the point onto neighbourhoods of its image, and its inverse on that
set is smooth at the image. -/
theorem map_nhds_and_contMDiffAt_invFunOn (hU : IsOpen U) (hf : ContMDiffOn I J ∞ f U)
    (hinj : InjOn f U) (hx : x ∈ U) (hbij : Bijective (mfderiv I J f x)) :
    map f (𝓝 x) = 𝓝 (f x) ∧ ContMDiffAt J I ∞ (invFunOn f U) (f x) := by
  have hfx : ContMDiffAt I J ∞ f x := hf.contMDiffAt (hU.mem_nhds hx)
  set e := extChartAt I x with he
  set e' := extChartAt J (f x) with he'
  set h := e' ∘ f ∘ e.symm with hh_def
  have hh : ContDiffAt ℝ ∞ h (e x) := by
    have := (contMDiffAt_iff.1 hfx).2
    rwa [I.range_eq_univ, contDiffWithinAt_univ] at this
  have hd : mfderiv I J f x = fderiv ℝ h (e x) := by
    rw [(hfx.mdifferentiableAt (by simp)).mfderiv]
    simp only [writtenInExtChartAt, I.range_eq_univ, fderivWithin_univ]
    rfl
  have : FiniteDimensional ℝ F :=
    Module.Finite.of_surjective (fderiv ℝ h (e x)).toLinearMap
      (by have h := hbij.2; rw [hd] at h; exact h)
  let L : E ≃L[ℝ] F :=
    (LinearEquiv.ofBijective (fderiv ℝ h (e x)).toLinearMap
      (by have h := hbij; rw [hd] at h; exact h)).toContinuousLinearEquiv
  have hL : HasFDerivAt h (L : E →L[ℝ] F) (e x) :=
    (hh.differentiableAt (by simp)).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hs := hh.hasStrictFDerivAt' hL hn
  have hex : h (e x) = e' (f x) := by simp [hh_def, he]
  have hsymm : map e.symm (𝓝 (e x)) = 𝓝 x := by
    have := map_extChartAt_symm_nhdsWithin_range (I := I) x
    rwa [I.range_eq_univ, nhdsWithin_univ] at this
  have hsymm' : map e'.symm (𝓝 (e' (f x))) = 𝓝 (f x) := by
    have := map_extChartAt_symm_nhdsWithin_range (I := J) (f x)
    rwa [nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1
      (BoundarylessManifold.isInteriorPoint (I := J) (x := f x)))] at this
  have hev : f =ᶠ[𝓝 x] e'.symm ∘ h ∘ e := by
    filter_upwards [extChartAt_source_mem_nhds (I := I) x,
      hfx.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := J) (f x))] with y hy hy'
    simp only [comp_apply, hh_def, he, he', (extChartAt I x).left_inv hy]
    exact ((extChartAt J (f x)).left_inv hy').symm
  have hmap : map f (𝓝 x) = 𝓝 (f x) := by
    have hxe : map e (𝓝 x) = 𝓝 (e x) := by
      have := map_extChartAt_nhds (I := I) x
      rwa [I.range_eq_univ, nhdsWithin_univ] at this
    rw [map_congr hev, ← map_map, ← map_map, hxe, hs.map_nhds_eq_of_equiv, hex, hsymm']
  refine ⟨hmap, ?_⟩
  have h1 : ContMDiffAt 𝓘(ℝ, F) I ∞ (e.symm ∘ hh.localInverse hL hn) (e' (f x)) := by
    have hli := hh.localInverse_apply_image hL hn
    have hl := hh.to_localInverse hL hn
    rw [hex] at hli hl
    refine ContMDiffAt.comp (I' := 𝓘(ℝ, E)) _ ?_ hl.contMDiffAt
    rw [hli]
    exact (contMDiffOn_extChartAt_symm x).contMDiffAt (extChartAt_target_mem_nhds x)
  refine (h1.comp (f x) (contMDiffAt_extChartAt (x := f x))).congr_of_eventuallyEq ?_
  rw [EventuallyEq, ← hmap, eventually_map]
  have hxe : ContinuousAt e x := continuousAt_extChartAt x
  filter_upwards [hU.mem_nhds hx, extChartAt_source_mem_nhds (I := I) x, hev,
    hxe.eventually hs.eventually_left_inverse] with y hy hys hyf hyl
  rw [hinj.leftInvOn_invFunOn hy]
  have hyl' : hh.localInverse hL hn (h (e y)) = e y := hyl
  have : h (e y) = e' (f y) := congrArg (e' ∘ f) (e.left_inv hys)
  rw [this] at hyl'
  simp only [comp_apply, hyl']
  exact (e.left_inv hys).symm

/-- A map smooth and injective on an open set, with bijective differential on it, is a local
diffeomorphism at each of its points. -/
theorem isLocalDiffeomorphAt_of_injOn (hU : IsOpen U) (hf : ContMDiffOn I J ∞ f U)
    (hinj : InjOn f U) (hbij : ∀ y ∈ U, Bijective (mfderiv I J f y)) (hx : x ∈ U) :
    IsLocalDiffeomorphAt I J ∞ f x := by
  refine ⟨{ toPartialEquiv := hinj.toPartialEquiv f U
            open_source := hU
            open_target := ?_
            contMDiffOn_toFun := hf
            contMDiffOn_invFun := ?_ }, hx, fun _ _ => rfl⟩
  · refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [← (map_nhds_and_contMDiffAt_invFunOn hU hf hinj hy (hbij y hy)).1]
    exact image_mem_map (hU.mem_nhds hy)
  · rintro _ ⟨y, hy, rfl⟩
    exact (map_nhds_and_contMDiffAt_invFunOn hU hf hinj hy (hbij y hy)).2.contMDiffWithinAt

section VectorSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Inverse function theorem: a map into a vector space, smooth about a point where its
differential is bijective, is a local diffeomorphism at that point. -/
theorem isLocalDiffeomorphAt_of_bijective_mfderiv {g : M → F} {U : Set M} {x : M}
    (hU : IsOpen U) (hg : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ g U) (hx : x ∈ U)
    (hbij : Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) g x)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ g x := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set c := chartAt E x
  set h := g ∘ c.symm
  set V := c.target ∩ c.symm ⁻¹' U
  have hV : IsOpen V := c.isOpen_inter_preimage_symm hU
  have hh : ContDiffOn ℝ ∞ h V :=
    (hg.comp (contMDiffOn_chart_symm.mono inter_subset_left) fun z hz => hz.2).contDiffOn
  have hxV : c x ∈ V :=
    ⟨c.map_source (mem_chart_source E x), by simp [c, hx]⟩
  have hd : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) g x = fderiv ℝ h (c x) := by
    rw [((hg.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)).mfderiv]
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe]
    simp [h, c]
    rfl
  have : FiniteDimensional ℝ F :=
    Module.Finite.of_surjective (fderiv ℝ h (c x)).toLinearMap
      (by have h := hbij.2; rw [hd] at h; exact h)
  let L : E ≃L[ℝ] F := (LinearEquiv.ofBijective (fderiv ℝ h (c x)).toLinearMap
    (by have h := hbij; rw [hd] at h; exact h)).toContinuousLinearEquiv
  have hat : ContDiffAt ℝ ∞ h (c x) := hh.contDiffAt (hV.mem_nhds hxV)
  have hL : HasFDerivAt h (L : E →L[ℝ] F) (c x) :=
    (hat.differentiableAt (by simp)).hasFDerivAt
  set W := V ∩ fderiv ℝ h ⁻¹' Set.range ((↑) : (E ≃L[ℝ] F) → E →L[ℝ] F)
  have hW : IsOpen W :=
    (hh.continuousOn_fderiv_of_isOpen hV (by simp)).isOpen_inter_preimage hV
      ContinuousLinearEquiv.isOpen
  set P := (hat.toOpenPartialHomeomorph h hL (by simp)).restrOpen W hW
  set e := c.trans P
  have hsymm : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ P.symm P.target := fun w hw => by
    obtain ⟨hwV, L', hL'⟩ : P.symm w ∈ W := (P.map_target hw).2
    refine (P.contDiffAt_symm (f₀' := L') hw ?_
      (hh.contDiffAt (hV.mem_nhds hwV))).contMDiffAt.contMDiffWithinAt
    rw [hL']
    exact ((hh.contDiffAt (hV.mem_nhds hwV)).differentiableAt (by simp)).hasFDerivAt
  refine ⟨{ toPartialEquiv := e.toPartialEquiv
            open_source := e.open_source
            open_target := e.open_target
            contMDiffOn_toFun := ?_
            contMDiffOn_invFun := ?_ }, ?_, ?_⟩
  · exact (hh.contMDiffOn.comp ((contMDiffOn_chart (x := x)).mono inter_subset_left)
      fun z hz => hz.2.2.1)
  · exact contMDiffOn_chart_symm.comp (hsymm.mono fun w hw => hw.1) fun w hw => hw.2
  · exact ⟨mem_chart_source E x, ContDiffAt.mem_toOpenPartialHomeomorph_source hat hL (by simp),
      hxV, L, hL.fderiv.symm⟩
  · exact fun z hz => congrArg g (c.left_inv hz.1).symm

end VectorSpace

end Canon
