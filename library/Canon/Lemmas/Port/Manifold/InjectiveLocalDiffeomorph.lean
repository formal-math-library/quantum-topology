import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Injective local diffeomorphisms

An injective local diffeomorphism is a diffeomorphism onto an open set, and so is a map that is
injective on an open set and a local diffeomorphism at each of its points.

## Main definitions

* `IsLocalDiffeomorph.toPartialDiffeomorphOfInjective`
* `IsLocalDiffeomorphOn.toPartialDiffeomorphOfInjOn`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

/-- An injective local diffeomorphism is a partial diffeomorphism onto its range. -/
def IsLocalDiffeomorph.toPartialDiffeomorphOfInjective' {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {H H' : Type*} [TopologicalSpace H]
    [TopologicalSpace H'] {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F H'} {M N : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N] [Nonempty M]
    {n : ℕ∞ω} {f : M → N} (hf : IsLocalDiffeomorph I J n f) (hi : Function.Injective f) :
    PartialDiffeomorph I J M N n where
  toFun := f
  invFun := Function.invFun f
  source := univ
  target := range f
  map_source' x _ := mem_range_self x
  map_target' _ _ := mem_univ _
  left_inv' x _ := Function.leftInverse_invFun hi x
  right_inv' _ hy := Function.invFun_eq hy
  open_source := isOpen_univ
  open_target := hf.isOpen_range
  contMDiffOn_toFun := hf.contMDiff.contMDiffOn
  contMDiffOn_invFun := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨Φ, hx, he⟩ := hf x
    refine ContMDiffAt.contMDiffWithinAt ?_
    have hmem : f x ∈ Φ.target := he hx ▸ Φ.map_source hx
    refine (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hmem)).congr_of_eventuallyEq ?_
    filter_upwards [Φ.open_target.mem_nhds hmem] with y hy
    have h : f (Φ.invFun y) = y := (he (Φ.map_target hy)).trans (Φ.right_inv hy)
    conv_lhs => rw [← h]
    exact Function.leftInverse_invFun hi _

/-- A map injective on an open set and a local diffeomorphism at its points is a partial
diffeomorphism of it onto its image. -/
def IsLocalDiffeomorphOn.toPartialDiffeomorphOfInjOn' {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {H H' : Type*} [TopologicalSpace H]
    [TopologicalSpace H'] {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F H'} {M N : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N] [Nonempty M]
    {n : ℕ∞ω} {f : M → N} {U : Set M} (hf : IsLocalDiffeomorphOn I J n f U) (hi : InjOn f U)
    (hU : IsOpen U) : PartialDiffeomorph I J M N n where
  toPartialEquiv := hi.toPartialEquiv f U
  open_source := hU
  open_target := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨Φ, hxΦ, he⟩ := hf ⟨x, hx⟩
    have hn := (Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (Φ.open_source.inter hU) inter_subset_left).mem_nhds ⟨x, ⟨hxΦ, hx⟩, rfl⟩
    rw [he hxΦ]
    refine Filter.mem_of_superset hn ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, hy.2, he hy.1⟩
  contMDiffOn_toFun := hf.contMDiffOn
  contMDiffOn_invFun := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨Φ, hxΦ, he⟩ := hf ⟨x, hx⟩
    refine ContMDiffAt.contMDiffWithinAt ?_
    have hmem : f x ∈ Φ.target := he hxΦ ▸ Φ.map_source hxΦ
    have hcont : ContinuousAt Φ.invFun (f x) :=
      (Φ.contMDiffOn_invFun.continuousOn).continuousAt (Φ.open_target.mem_nhds hmem)
    refine (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hmem)).congr_of_eventuallyEq ?_
    have hinv : Φ.invFun (f x) = x := by rw [he hxΦ]; exact Φ.left_inv hxΦ
    filter_upwards [Φ.open_target.mem_nhds hmem,
      hcont.eventually_mem (hinv.symm ▸ hU.mem_nhds hx)] with y hy hyU
    have h : f (Φ.invFun y) = y := (he (Φ.map_target hy)).trans (Φ.right_inv hy)
    show Function.invFunOn f U y = Φ.invFun y
    conv_lhs => rw [← h]
    exact hi.leftInvOn_invFunOn hyU
