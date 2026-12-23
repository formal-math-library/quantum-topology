import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The inverse function theorem along a compact set

A smooth map between manifolds of one dimension that is injective on a compact set and has smooth
left inverses near each of its points is a smooth open partial homeomorphism near the set.

## Main results

* `Canon.exists_openPartialHomeomorph_of_leftInverse`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [Nonempty M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [BoundarylessManifold J N] [T2Space N]

omit [I.Boundaryless] [Nonempty M] [BoundarylessManifold J N] [T2Space N] [IsManifold I ∞ M]
  [IsManifold J ∞ N] in
/-- Where a map has a differentiable left inverse its differential is bijective, the dimensions
being equal. -/
theorem bijective_mfderiv_of_leftInverse (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    {f : M → N} {L : N → M} {y : M} (hf : MDifferentiableAt I J f y)
    (hL : MDifferentiableAt J I L (f y)) (hLf : ∀ᶠ z in 𝓝 y, L (f z) = z) :
    Bijective (mfderiv I J f y) := by
  have h1 : mfderiv I I (L ∘ f) y = (mfderiv J I L (f y)).comp (mfderiv I J f y) :=
    mfderiv_comp y hL hf
  have h2 : mfderiv I I (L ∘ f) y = mfderiv I I (id : M → M) y :=
    Filter.EventuallyEq.mfderiv_eq hLf
  let A : E →L[ℝ] F := mfderiv I J f y
  let B : F →L[ℝ] E := mfderiv J I L (f y)
  have hBA : ∀ v, B (A v) = v := fun v => by
    have := DFunLike.congr_fun ((h1.symm.trans h2).trans mfderiv_id) v
    exact this
  have hi : Injective A := LeftInverse.injective hBA
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
    (f := A.toLinearMap)).1 hi⟩

/-- A smooth map, injective on a compact set and with smooth left inverses near each of its
points, is a smooth open partial homeomorphism on a neighbourhood of the set. -/
theorem exists_openPartialHomeomorph_of_leftInverse
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) {f : M → N} {K U : Set M}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hf : ContMDiffOn I J ∞ f U)
    (hinj : InjOn f K)
    (hL : ∀ x ∈ K, ∃ L : N → M, ContMDiffAt J I ∞ L (f x) ∧ ∀ᶠ y in 𝓝 x, L (f y) = y) :
    ∃ Φ : OpenPartialHomeomorph M N, K ⊆ Φ.source ∧ Φ.source ⊆ U ∧ ⇑Φ = f ∧
      ContMDiffOn I J ∞ Φ Φ.source ∧ ContMDiffOn J I ∞ Φ.symm Φ.target := by
  have hloc : ∀ x ∈ K, ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ InjOn f V ∧
      ∀ y ∈ V, Bijective (mfderiv I J f y) := fun x hx => by
    obtain ⟨L, hLs, hLf⟩ := hL x hx
    have hfc : ContinuousAt f x := hf.continuousOn.continuousAt (hU.mem_nhds (hKU hx))
    have hnear := (hfc.eventually ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1
      (hLs.of_le (by simp)))).and (hLf.and (hU.mem_nhds (hKU hx)))
    obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1 hnear
    refine ⟨V, hVo, hxV, fun a ha b hb hab => ?_, fun y hy => ?_⟩
    · rw [← (hV a ha).2.1, ← (hV b hb).2.1, hab]
    · refine bijective_mfderiv_of_leftInverse hdim
        ((hf.contMDiffAt (hU.mem_nhds (hV y hy).2.2)).mdifferentiableAt (by simp))
        ((hV y hy).1.mdifferentiableAt (by simp)) ?_
      exact eventually_of_mem (hVo.mem_nhds hy) fun z hz => (hV z hz).2.1
  choose! V hVo hxV hVi hVb using hloc
  obtain ⟨W₀, hW₀, hKW₀, hW₀i⟩ := hinj.exists_isOpen_superset hK
    (fun x hx => hf.continuousOn.continuousAt (hU.mem_nhds (hKU hx)))
    fun x hx => ⟨V x, (hVo x hx).mem_nhds (hxV x hx), hVi x hx⟩
  set W := W₀ ∩ U ∩ ⋃ x ∈ K, V x
  have hW : IsOpen W := (hW₀.inter hU).inter (isOpen_biUnion hVo)
  have hWf : ContMDiffOn I J ∞ f W := hf.mono fun y hy => hy.1.2
  have hWi : InjOn f W := hW₀i.mono fun y hy => hy.1.1
  have hWb : ∀ y ∈ W, Bijective (mfderiv I J f y) := fun y hy => by
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hy.2
    exact hVb x hx y hyx
  let Φ : OpenPartialHomeomorph M N :=
    { toPartialEquiv := hWi.toPartialEquiv f W
      open_source := hW
      open_target := by
        refine isOpen_iff_mem_nhds.2 ?_
        rintro _ ⟨y, hy, rfl⟩
        rw [← (map_nhds_and_contMDiffAt_invFunOn hW hWf hWi hy (hWb y hy)).1]
        exact image_mem_map (hW.mem_nhds hy)
      continuousOn_toFun := hWf.continuousOn
      continuousOn_invFun := by
        rintro _ ⟨y, hy, rfl⟩
        exact (map_nhds_and_contMDiffAt_invFunOn hW hWf hWi hy
          (hWb y hy)).2.continuousAt.continuousWithinAt }
  refine ⟨Φ, fun x hx => ⟨⟨hKW₀ hx, hKU hx⟩, mem_iUnion₂.2 ⟨x, hx, hxV x hx⟩⟩,
    fun y hy => hy.1.2, rfl, hWf, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact (map_nhds_and_contMDiffAt_invFunOn hW hWf hWi hy (hWb y hy)).2.contMDiffWithinAt

end Canon
