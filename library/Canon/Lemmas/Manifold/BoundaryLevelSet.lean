/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# The image of the boundary under a local diffeomorphism is locally a level set

Let `f : M → N` be a smooth map between manifolds modelled on a Euclidean half-space whose
differential is bijective at a boundary point `x`, and let `f x` be an interior point of `N`, as
happens when two boundary arcs of a surface are glued.  Then near `f x` the image of the boundary
of `M` near `x` is a smooth hypersurface: the zero set of a smooth function with nonzero
differential.

In the chart at `x` the map is defined on a half-space only.  Its restriction to the bounding
hyperplane `ℓ = 0` is extended to the whole space by `u ↦ φ (u - ℓ u • e₀) + ℓ u • A e₀`, with
`A` the differential at the point; the extension is smooth with differential `A` at the point, so
it has a smooth local inverse `Θ⁻¹`, and `ℓ ∘ Θ⁻¹`, read in the chart at `f x`, is the function.

## Main results

* `Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero`: in a chart, the boundary points
  are the points whose first coordinate is `0`.
* `Manifold.HalfSpace.eventually_mem_connectedComponentIn_boundary`: the boundary is locally
  connected.
* `Manifold.HalfSpace.exists_levelSet_of_isBoundaryPoint`: the statement above.
-/

open scoped Topology ContDiff Manifold
open Filter Set

namespace Manifold.HalfSpace

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

/-- In a chart of a smooth manifold modelled on a half-space, the boundary points are the points
whose first coordinate vanishes. -/
theorem isBoundaryPoint_iff_extChartAt_apply_zero {x w : M}
    (hw : w ∈ (chartAt (EuclideanHalfSpace n) x).source) :
    (𝓡∂ n).IsBoundaryPoint w ↔ extChartAt (𝓡∂ n) x w 0 = 0 := by
  have hnn : 0 ≤ extChartAt (𝓡∂ n) x w 0 := by
    have h : extChartAt (𝓡∂ n) x w ∈ Set.range (𝓡∂ n) := Set.mem_range_self _
    rw [range_modelWithCornersEuclideanHalfSpace] at h
    exact h
  have hint : (𝓡∂ n).IsInteriorPoint w ↔ 0 < extChartAt (𝓡∂ n) x w 0 := by
    rw [(𝓡∂ n).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
      (chart_mem_atlas (EuclideanHalfSpace n) x) hw]
    constructor
    · intro h
      have h' := OpenPartialHomeomorph.interior_extend_target_subset_interior_range _ h
      rw [interior_range_modelWithCornersEuclideanHalfSpace] at h'
      exact h'
    · intro h
      have hopen : IsOpen ((𝓡∂ n).symm ⁻¹' (chartAt (EuclideanHalfSpace n) x).target ∩
          interior (Set.range (𝓡∂ n))) :=
        ((chartAt (EuclideanHalfSpace n) x).open_target.preimage
          (𝓡∂ n).continuous_symm).inter isOpen_interior
      refine mem_interior.2 ⟨_, ?_, hopen, ?_⟩
      · rw [OpenPartialHomeomorph.extend_target]
        exact Set.inter_subset_inter_right _ interior_subset
      · have ht : extChartAt (𝓡∂ n) x w ∈ (extChartAt (𝓡∂ n) x).target :=
          (extChartAt (𝓡∂ n) x).map_source (by rwa [extChartAt_source])
        rw [extChartAt_target] at ht
        refine ⟨ht.1, ?_⟩
        rw [interior_range_modelWithCornersEuclideanHalfSpace]
        exact h
  rw [(𝓡∂ n).isBoundaryPoint_iff_not_isInteriorPoint, hint]
  constructor
  · intro h
    exact le_antisymm (not_lt.1 h) hnn
  · intro h
    rw [h]
    exact lt_irrefl 0

/-- The boundary of a smooth manifold modelled on a half-space is locally connected: the boundary
points near a boundary point `x` lie in the component of `x` in the boundary. -/
theorem eventually_mem_connectedComponentIn_boundary {x : M} (hx : (𝓡∂ n).IsBoundaryPoint x) :
    ∀ᶠ w in 𝓝 x, (𝓡∂ n).IsBoundaryPoint w →
      w ∈ connectedComponentIn ((𝓡∂ n).boundary M) x := by
  set e := extChartAt (𝓡∂ n) x with he
  set u₀ : EuclideanSpace ℝ (Fin n) := e x with hu₀
  have hsrc : ∀ w, w ∈ e.source ↔ w ∈ (chartAt (EuclideanHalfSpace n) x).source := by
    intro w
    rw [he, extChartAt_source]
  have hu₀0 : u₀ 0 = 0 :=
    (isBoundaryPoint_iff_extChartAt_apply_zero (mem_chart_source _ x)).1 hx
  have hrange : Set.range (𝓡∂ n) = {u | 0 ≤ u 0} := range_modelWithCornersEuclideanHalfSpace n
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, Metric.ball u₀ r ∩ Set.range (𝓡∂ n) ⊆ e.target :=
    Metric.mem_nhdsWithin_iff.1 (extChartAt_target_mem_nhdsWithin x)
  set P : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball u₀ r ∩ {u | u 0 = 0} with hP
  have hPt : P ⊆ e.target := fun u hu => hball ⟨hu.1, by rw [hrange]; exact hu.2.ge⟩
  have hPconv : Convex ℝ P := by
    refine (convex_ball u₀ r).inter ?_
    have : {u : EuclideanSpace ℝ (Fin n) | u 0 = 0} =
        {u | EuclideanSpace.proj (0 : Fin n) u = 0} := rfl
    rw [this]
    exact convex_hyperplane (EuclideanSpace.proj (0 : Fin n)).toLinearMap.isLinear 0
  have hK : IsPreconnected (e.symm '' P) :=
    hPconv.isPreconnected.image _ ((continuousOn_extChartAt_symm x).mono hPt)
  have hxK : x ∈ e.symm '' P :=
    ⟨u₀, ⟨Metric.mem_ball_self hr, hu₀0⟩, extChartAt_to_inv x⟩
  have hKb : e.symm '' P ⊆ (𝓡∂ n).boundary M := by
    rintro _ ⟨u, hu, rfl⟩
    have h1 : e.symm u ∈ (chartAt (EuclideanHalfSpace n) x).source :=
      (hsrc _).1 (e.map_target (hPt hu))
    refine (isBoundaryPoint_iff_extChartAt_apply_zero h1).2 ?_
    rw [← he, e.right_inv (hPt hu)]
    exact hu.2
  have hsub := hK.subset_connectedComponentIn hxK hKb
  have h1 : e ⁻¹' Metric.ball u₀ r ∈ 𝓝 x :=
    (continuousAt_extChartAt x).preimage_mem_nhds (Metric.ball_mem_nhds _ hr)
  filter_upwards [h1, extChartAt_source_mem_nhds (I := 𝓡∂ n) x] with w hw hws hwb
  refine hsub ⟨e w, ⟨hw, ?_⟩, e.left_inv hws⟩
  exact (isBoundaryPoint_iff_extChartAt_apply_zero ((hsrc w).1 hws)).1 hwb

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace n) N]
  [IsManifold (𝓡∂ n) ∞ N]

/-- **The image of the boundary is a level set.**  Let `f` be a smooth map between manifolds with
boundary of the same dimension, with bijective differential at a boundary point `x` which it
sends to an interior point.  Then there are an open set `V` around `f x` and a smooth function
`g` on `V` with nowhere vanishing differential such that `f` maps the boundary near `x` into the
zero set of `g`, and every zero of `g` in `V` is the image of a boundary point as near to `x` as
we please. -/
theorem exists_levelSet_of_isBoundaryPoint {f : M → N} (hf : ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ f)
    {x : M} (hx : (𝓡∂ n).IsBoundaryPoint x)
    (hbij : Function.Bijective (mfderiv (𝓡∂ n) (𝓡∂ n) f x))
    (hp : (𝓡∂ n).IsInteriorPoint (f x)) {U₀ : Set M} (hU₀ : U₀ ∈ 𝓝 x) :
    ∃ V : Set N, IsOpen V ∧ f x ∈ V ∧ ∃ g : N → ℝ, ContMDiffOn (𝓡∂ n) 𝓘(ℝ) ∞ g V ∧
      (∀ z ∈ V, mfderiv (𝓡∂ n) 𝓘(ℝ) g z ≠ 0) ∧
      (∀ᶠ w in 𝓝 x, (𝓡∂ n).IsBoundaryPoint w → g (f w) = 0) ∧
      ∀ z ∈ V, g z = 0 → ∃ w ∈ U₀, (𝓡∂ n).IsBoundaryPoint w ∧ f w = z := by
  set ℓ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin n) with hℓ
  set e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (0 : Fin n) (1 : ℝ) with he₀
  have hℓe₀ : ℓ e₀ = 1 := by simp [hℓ, he₀]
  have hrange : Set.range (𝓡∂ n) = {u | 0 ≤ ℓ u} := range_modelWithCornersEuclideanHalfSpace n
  set e := extChartAt (𝓡∂ n) x with he
  set κ := extChartAt (𝓡∂ n) (f x) with hκ
  set c := chartAt (EuclideanHalfSpace n) x with hc
  set φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    writtenInExtChartAt (𝓡∂ n) (𝓡∂ n) x f with hφ
  set u₀ : EuclideanSpace ℝ (Fin n) := e x with hu₀
  have hφapp : ∀ u, φ u = κ (f (e.symm u)) := fun u => rfl
  have hesymm : e.symm u₀ = x := extChartAt_to_inv x
  have hφu₀ : φ u₀ = κ (f x) := by rw [hφapp, hesymm]
  have hu₀0 : ℓ u₀ = 0 :=
    (isBoundaryPoint_iff_extChartAt_apply_zero (mem_chart_source _ x)).1 hx
  have hfc : Continuous f := hf.continuous
  -- the part of the chart on which everything is defined
  set Q : Set M := f ⁻¹' κ.source ∩ interior U₀ with hQ
  have hQo : IsOpen Q := ((isOpen_extChartAt_source (f x)).preimage hfc).inter isOpen_interior
  have hxQ : x ∈ Q := ⟨mem_extChartAt_source (f x), mem_interior_iff_mem_nhds.2 hU₀⟩
  set O' : Set (EuclideanSpace ℝ (Fin n)) := (𝓡∂ n).symm ⁻¹' (c.target ∩ c.symm ⁻¹' Q) with hO'
  have hO'o : IsOpen O' := (c.isOpen_inter_preimage_symm hQo).preimage (𝓡∂ n).continuous_symm
  have hO't : ∀ u ∈ O', 0 ≤ ℓ u → u ∈ e.target ∧ e.symm u ∈ Q := by
    intro u hu hu0
    refine ⟨?_, hu.2⟩
    rw [he, extChartAt_target]
    exact ⟨hu.1, by rw [hrange]; exact hu0⟩
  have hu₀O' : u₀ ∈ O' := by
    have h := mem_extChartAt_target (I := 𝓡∂ n) x
    rw [extChartAt_target] at h
    refine ⟨h.1, ?_⟩
    change e.symm u₀ ∈ Q
    rw [hesymm]
    exact hxQ
  -- the projection onto the bounding hyperplane
  set πL : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearMap.id ℝ _ - ℓ.smulRight e₀ with hπL
  have hπLapp : ∀ u, πL u = u - ℓ u • e₀ := fun u => rfl
  have hℓπL : ∀ u, ℓ (πL u) = 0 := by
    intro u
    rw [hπLapp, map_sub, map_smul, hℓe₀, smul_eq_mul, mul_one, sub_self]
  have hπLfix : ∀ u, ℓ u = 0 → πL u = u := by
    intro u hu
    rw [hπLapp, hu, zero_smul, sub_zero]
  set O : Set (EuclideanSpace ℝ (Fin n)) := πL ⁻¹' O' with hO
  have hOo : IsOpen O := hO'o.preimage πL.continuous
  have hu₀O : u₀ ∈ O := by
    change πL u₀ ∈ O'
    rw [hπLfix u₀ hu₀0]
    exact hu₀O'
  -- the differential, and the smooth extension of the map on the bounding hyperplane
  obtain ⟨A, hA⟩ : ∃ A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) =
        mfderiv (𝓡∂ n) (𝓡∂ n) f x :=
    ⟨ContinuousLinearEquiv.ofBijective (mfderiv (𝓡∂ n) (𝓡∂ n) f x)
      (LinearMap.ker_eq_bot.2 hbij.1) (LinearMap.range_eq_top.2 hbij.2), by ext v; rfl⟩
  set Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun u => φ (πL u) + ℓ u • A e₀ with hΨ
  have hΨφ : ∀ u, ℓ u = 0 → Ψ u = φ u := by
    intro u hu
    simp only [hΨ]
    rw [hπLfix u hu, hu, zero_smul, add_zero]
  have hφD : ContDiffOn ℝ ∞ φ (e.target ∩ e.symm ⁻¹' (f ⁻¹' κ.source)) :=
    (contMDiff_iff.1 hf).2 x (f x)
  have hΨsm : ContDiffOn ℝ ∞ Ψ O := by
    refine ContDiffOn.add (hφD.comp πL.contDiff.contDiffOn fun u hu => ?_) ?_
    · have h := hO't (πL u) hu (hℓπL u).ge
      exact ⟨h.1, h.2.1⟩
    · exact (ℓ.contDiff.smul contDiff_const).contDiffOn
  have hd : HasFDerivWithinAt φ (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
      (Set.range (𝓡∂ n)) u₀ := by
    rw [hA]
    exact ((hf x).mdifferentiableAt (by simp)).hasMFDerivAt.2
  have hΨd : HasFDerivAt Ψ (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) u₀ := by
    have h1 : HasFDerivAt (φ ∘ πL)
        ((A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).comp πL) u₀ := by
      rw [← hasFDerivWithinAt_univ]
      refine HasFDerivWithinAt.comp u₀ ?_ πL.hasFDerivWithinAt (t := Set.range (𝓡∂ n))
        fun u _ => ?_
      · rw [hπLfix u₀ hu₀0]
        exact hd
      · rw [hrange]
        exact (hℓπL u).ge
    have h2 : HasFDerivAt (fun u => ℓ u • A e₀) (ℓ.smulRight (A e₀)) u₀ :=
      ℓ.hasFDerivAt.smul_const (A e₀)
    have h3 := h1.add h2
    have h4 : (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).comp πL +
        ℓ.smulRight (A e₀) = A := by
      ext1 v
      simp only [add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearEquiv.coe_coe, hπLapp, map_sub,
        map_smul]
      abel
    rw [h4] at h3
    exact h3
  have hΨat : ∀ u ∈ O, ContDiffAt ℝ ∞ Ψ u := fun u hu => hΨsm.contDiffAt (hOo.mem_nhds hu)
  have hstrict : HasStrictFDerivAt Ψ
      (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) u₀ :=
    (hΨat u₀ hu₀O).hasStrictFDerivAt' hΨd (by simp)
  set Θ := hstrict.toOpenPartialHomeomorph Ψ with hΘ
  have hΘcoe : ⇑Θ = Ψ := hstrict.toOpenPartialHomeomorph_coe
  have hu₀Θ : u₀ ∈ Θ.source := hstrict.mem_toOpenPartialHomeomorph_source
  -- a neighbourhood of `u₀` on which the extension is a diffeomorphism onto an open set
  have hG : IsOpen (O ∩ fderiv ℝ Ψ ⁻¹' Set.range ((↑) : (EuclideanSpace ℝ (Fin n) ≃L[ℝ]
      EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) :=
    (hΨsm.continuousOn_fderiv_of_isOpen hOo (by simp)).isOpen_inter_preimage hOo
      ContinuousLinearEquiv.isOpen
  have hG' : IsOpen (O ∩ Ψ ⁻¹' interior κ.target) :=
    hΨsm.continuousOn.isOpen_inter_preimage hOo isOpen_interior
  set O₂ : Set (EuclideanSpace ℝ (Fin n)) :=
    (O ∩ fderiv ℝ Ψ ⁻¹' Set.range ((↑) : (EuclideanSpace ℝ (Fin n) ≃L[ℝ]
      EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) ∩
    (O ∩ Ψ ⁻¹' interior κ.target) ∩ Θ.source with hO₂
  have hO₂o : IsOpen O₂ := (hG.inter hG').inter Θ.open_source
  have hu₀O₂ : u₀ ∈ O₂ := by
    refine ⟨⟨⟨hu₀O, ?_⟩, hu₀O, ?_⟩, hu₀Θ⟩
    · exact ⟨A, hΨd.fderiv.symm⟩
    · change Ψ u₀ ∈ interior κ.target
      rw [hΨφ u₀ hu₀0, hφu₀]
      exact (𝓡∂ n).isInteriorPoint_iff.1 hp
  have hO₂O : ∀ u ∈ O₂, u ∈ O := fun u hu => hu.1.1.1
  have hO₂Θ : O₂ ⊆ Θ.source := fun u hu => hu.2
  set T : Set (EuclideanSpace ℝ (Fin n)) := Θ '' O₂ with hT
  have hTo : IsOpen T := Θ.isOpen_image_of_subset_source hO₂o hO₂Θ
  have hTsymm : ∀ a ∈ T, Θ.symm a ∈ O₂ ∧ Ψ (Θ.symm a) = a := by
    rintro _ ⟨u, hu, rfl⟩
    rw [Θ.left_inv (hO₂Θ hu)]
    exact ⟨hu, by rw [hΘcoe]⟩
  have hTκ : T ⊆ interior κ.target := by
    rintro _ ⟨u, hu, rfl⟩
    rw [hΘcoe]
    exact hu.1.2.2
  have hsymm : ContDiffOn ℝ ∞ Θ.symm T := by
    intro a ha
    obtain ⟨hu, -⟩ := hTsymm a ha
    obtain ⟨B, hB⟩ := hu.1.1.2
    have haT : a ∈ Θ.target := by
      obtain ⟨u, hu', rfl⟩ := ha
      exact Θ.map_source (hO₂Θ hu')
    have hder : HasFDerivAt Θ (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
        (Θ.symm a) := by
      rw [hΘcoe, hB]
      exact ((hΨat _ (hO₂O _ hu)).differentiableAt (by simp)).hasFDerivAt
    have hsm : ContDiffAt ℝ ∞ Θ (Θ.symm a) := by
      rw [hΘcoe]
      exact hΨat _ (hO₂O _ hu)
    exact (Θ.contDiffAt_symm haT hder hsm).contDiffWithinAt
  set V : Set N := κ.source ∩ κ ⁻¹' T with hV
  have hVo : IsOpen V :=
    (continuousOn_extChartAt (f x)).isOpen_inter_preimage (isOpen_extChartAt_source (f x)) hTo
  set g : N → ℝ := fun z => ℓ (Θ.symm (κ z)) with hg
  have hgsm : ContMDiffOn (𝓡∂ n) 𝓘(ℝ) ∞ g V := by
    have h1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) ∞ (fun a => ℓ (Θ.symm a)) T :=
      (ℓ.contDiff.comp_contDiffOn hsymm).contMDiffOn
    have h2 : ContMDiffOn (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ κ V :=
      (contMDiffOn_extChartAt (x := f x)).mono fun z hz => by
        have h := hz.1
        rwa [hκ, extChartAt_source] at h
    exact h1.comp h2 fun z hz => hz.2
  refine ⟨V, hVo, ⟨mem_extChartAt_source (f x), ?_⟩, g, hgsm, ?_, ?_, ?_⟩
  · change κ (f x) ∈ T
    refine ⟨u₀, hu₀O₂, ?_⟩
    rw [hΘcoe, hΨφ u₀ hu₀0, hφu₀]
  · -- the differential does not vanish: `g` grows at unit speed along a curve
    intro z hz hzero
    obtain ⟨hv, hΨv⟩ := hTsymm (κ z) hz.2
    set v := Θ.symm (κ z) with hvdef
    set σ : ℝ → N := fun t => κ.symm (Ψ (v + t • e₀)) with hσ
    have hσ0 : σ 0 = z := by
      simp only [hσ, zero_smul, add_zero]
      rw [hΨv]
      exact κ.left_inv hz.1
    have hline : ContinuousAt (fun t : ℝ => v + t • e₀) 0 := by fun_prop
    have hev : ∀ᶠ t : ℝ in 𝓝 0, v + t • e₀ ∈ O₂ := by
      refine hline.preimage_mem_nhds (hO₂o.mem_nhds ?_)
      simpa using hv
    have hgσ : g ∘ σ =ᶠ[𝓝 0] fun t => ℓ v + t := by
      filter_upwards [hev] with t ht
      have h1 : Ψ (v + t • e₀) ∈ κ.target := interior_subset ht.1.2.2
      simp only [hσ, hg, Function.comp_apply]
      rw [κ.right_inv h1, ← hΘcoe, Θ.left_inv (hO₂Θ ht), map_add, map_smul, hℓe₀, smul_eq_mul,
        mul_one]
    have hσd : MDifferentiableAt 𝓘(ℝ) (𝓡∂ n) σ 0 := by
      have h1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ n) ∞ κ.symm
          (Ψ (v + (0 : ℝ) • e₀)) := by
        have h2 : Ψ (v + (0 : ℝ) • e₀) ∈ interior κ.target := by
          simpa using hv.1.2.2
        exact ((contMDiffOn_extChartAt_symm (f x)) _ (interior_subset h2)).contMDiffAt
          (mem_interior_iff_mem_nhds.1 h2)
      have h4 : DifferentiableAt ℝ Ψ (v + (0 : ℝ) • e₀) := by
        simpa using (hΨat v (hO₂O v hv)).differentiableAt (by simp)
      have h3 : DifferentiableAt ℝ (Ψ ∘ fun t : ℝ => v + t • e₀) 0 :=
        DifferentiableAt.comp (g := Ψ) (0 : ℝ) h4 (by fun_prop)
      exact (h1.mdifferentiableAt (by simp)).comp (0 : ℝ) h3.mdifferentiableAt
    have hgd : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ) g (σ 0) := by
      rw [hσ0]
      exact ((hgsm z hz).contMDiffAt (hVo.mem_nhds hz)).mdifferentiableAt (by simp)
    have hcomp := HasMFDerivAt.comp (0 : ℝ) hgd.hasMFDerivAt hσd.hasMFDerivAt
    rw [hσ0, hzero] at hcomp
    have h6 : HasDerivAt (fun t : ℝ => ℓ v + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add _
    have h7 : HasDerivAt (g ∘ σ) 1 0 := h6.congr_of_eventuallyEq hgσ
    have h8 := DFunLike.congr_fun (h7.hasFDerivAt.unique hcomp.hasFDerivAt) (1 : ℝ)
    have h9 : (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)) 1 = 0 := h8
    simp at h9
  · -- the boundary near `x` is mapped into the zero set
    have h1 : e ⁻¹' O₂ ∈ 𝓝 x :=
      (continuousAt_extChartAt x).preimage_mem_nhds (hO₂o.mem_nhds hu₀O₂)
    filter_upwards [h1, extChartAt_source_mem_nhds (I := 𝓡∂ n) x] with w hw hws hwb
    have hw0 : ℓ (e w) = 0 :=
      (isBoundaryPoint_iff_extChartAt_apply_zero (by rwa [extChartAt_source] at hws)).1 hwb
    have h2 : κ (f w) = Ψ (e w) := by
      rw [hΨφ _ hw0, hφapp, e.left_inv hws]
    change ℓ (Θ.symm (κ (f w))) = 0
    rw [h2, ← hΘcoe, Θ.left_inv (hO₂Θ hw), hw0]
  · -- the zero set consists of images of boundary points
    intro z hz hgz
    obtain ⟨hv, hΨv⟩ := hTsymm (κ z) hz.2
    set v := Θ.symm (κ z) with hvdef
    have hv0 : ℓ v = 0 := hgz
    have hvO' : v ∈ O' := by
      have h := hO₂O v hv
      change πL v ∈ O' at h
      rwa [hπLfix v hv0] at h
    obtain ⟨hvt, hvQ⟩ := hO't v hvO' hv0.ge
    refine ⟨e.symm v, interior_subset hvQ.2, ?_, ?_⟩
    · have h1 : e.symm v ∈ c.source := by
        have h := e.map_target hvt
        rwa [he, extChartAt_source] at h
      refine (isBoundaryPoint_iff_extChartAt_apply_zero h1).2 ?_
      rw [← he, e.right_inv hvt]
      exact hv0
    · have h1 : κ (f (e.symm v)) = κ z := by
        rw [← hφapp, ← hΨφ v hv0, hΨv]
      exact κ.injOn hvQ.1 hz.1 h1

end Manifold.HalfSpace
