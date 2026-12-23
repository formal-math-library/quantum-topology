import Canon.Other.Proofs.Lemmas.Analysis.MorseSard
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Manifold.ThreeManifold.LevelSurface
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Regular levels of smooth functions on 3-manifolds with boundary

By the theorem of Morse and Sard almost every value of a smooth function is regular both for the
function and for its restriction to the boundary, so a compact band of levels contains a level
that is a smooth two-sided surface.

## Main results

* `volume_image_irregular_eq_zero`: the irregular values form a null set.
* `exists_isSmoothTwoSidedSurface_level`: a band of levels contains a smooth two-sided surface.
-/

open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- A point is on the boundary exactly when a half-space chart around it sends it to the
hyperplane. -/
theorem mem_boundary_iff_chart_zero (e : OpenPartialHomeomorph M (EuclideanHalfSpace 3)) {x : M}
    (hx : x ∈ e.source) : x ∈ (𝓡∂ 3).boundary M ↔ (e x).val 0 = 0 := by
  rw [← manifoldBoundary_eq_boundary, OpenPartialHomeomorph.mem_manifoldBoundary_iff e hx,
    mem_manifoldBoundary_halfSpace_iff]

/-- The plane as the bounding hyperplane of the half-space. -/
noncomputable def planeInclusion : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => !₂[0, w 0, w 1]
      map_add' := fun v w => by ext i; fin_cases i <;> simp
      map_smul' := fun a v => by ext i; fin_cases i <;> simp }

/-- The first coordinate of a point of the hyperplane is zero. -/
@[simp] theorem planeInclusion_apply_zero (w : EuclideanSpace ℝ (Fin 2)) :
    planeInclusion w 0 = 0 := by
  simp [planeInclusion]

/-- The hyperplane lies in the range of the model. -/
theorem planeInclusion_mem_range (w : EuclideanSpace ℝ (Fin 2)) :
    planeInclusion w ∈ range (𝓡∂ 3) := by
  rw [range_modelWithCornersEuclideanHalfSpace]
  simp

/-- Every point of the hyperplane is the image of the plane. -/
theorem exists_planeInclusion_eq {p : EuclideanSpace ℝ (Fin 3)} (hp : p 0 = 0) :
    ∃ w, planeInclusion w = p :=
  ⟨!₂[p 1, p 2], by ext i; fin_cases i <;> simp [planeInclusion, hp]⟩

variable [IsManifold (𝓡∂ 3) ∞ M] {U : Set M} {h : M → ℝ}

/-- The image of the interior points at which the differential vanishes is null. -/
theorem volume_image_critical_interior_eq_zero [SecondCountableTopology M] (hU : IsOpen U)
    (hh : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ h U) :
    volume (h '' {x ∈ U | x ∈ (𝓡∂ 3).interior M ∧ mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) h x = 0}) = 0 := by
  refine measure_image_eq_zero_of_locally h fun z hz => ?_
  set c := extChartAt (𝓡∂ 3) z
  refine ⟨c.source, extChartAt_source_mem_nhds z, ?_⟩
  set O := interior c.target ∩ c.symm ⁻¹' U
  have hO : IsOpen O :=
    ((continuousOn_extChartAt_symm z).mono interior_subset).isOpen_inter_preimage isOpen_interior hU
  have hg : ContDiffOn ℝ ∞ (h ∘ c.symm) O :=
    (hh.comp ((contMDiffOn_extChartAt_symm (n := ∞) z).mono
      (inter_subset_left.trans interior_subset)) fun p hp => hp.2).contDiffOn
  refine measure_mono_null ?_ (volume_image_critical_eq_zero hO hg)
  rintro _ ⟨x, ⟨⟨hxU, hxi, hx0⟩, hxs⟩, rfl⟩
  have hxc : c x ∈ interior c.target := by
    have h1 := ((𝓡∂ 3).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas _ z)
      (extChartAt_source (I := 𝓡∂ 3) z ▸ hxs)).1 hxi
    exact h1
  have hsymm : c.symm (c x) = x := c.left_inv hxs
  refine ⟨c x, ⟨⟨hxc, by rwa [mem_preimage, hsymm]⟩, ?_⟩, congrArg h hsymm⟩
  have hhd : HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, ℝ) h x (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) h x) :=
    ((hh.contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt (by simp)).hasMFDerivAt
  have hc : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) c.symm (c x) :=
    ((contMDiffOn_extChartAt_symm (n := ∞) z).contMDiffAt
      (mem_interior_iff_mem_nhds.1 hxc)).mdifferentiableAt (by simp)
  rw [hx0, ← hsymm] at hhd
  have hd := hhd.comp (c x) hc.hasMFDerivAt
  rw [← mfderiv_eq_fderiv, hd.mfderiv]
  ext v
  rfl

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The differential of a map into the boundary is tangent to the boundary. -/
theorem mfderiv_apply_zero_of_eventually_mem_boundary {φ : EuclideanSpace ℝ (Fin 2) → M}
    {w : EuclideanSpace ℝ (Fin 2)}
    (hφ : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 3) φ w)
    (hb : ∀ᶠ w' in 𝓝 w, φ w' ∈ (𝓡∂ 3).boundary M) (u : EuclideanSpace ℝ (Fin 2)) :
    (show EuclideanSpace ℝ (Fin 3) from
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 3) φ w u) 0 = 0 := by
  set c := extChartAt (𝓡∂ 3) (φ w)
  have hsrc : ∀ᶠ w' in 𝓝 w, φ w' ∈ c.source :=
    hφ.continuousAt.eventually (extChartAt_source_mem_nhds (φ w))
  have hd : HasFDerivAt (c ∘ φ)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 3) φ w) w := by
    have := hφ.hasMFDerivAt.2
    simp [writtenInExtChartAt, chartAt_self_eq, Function.comp_def] at this
    exact this.hasFDerivAt univ_mem
  have h0 : EuclideanSpace.proj (0 : Fin 3) ∘ c ∘ φ =ᶠ[𝓝 w] fun _ => (0 : ℝ) := by
    filter_upwards [hsrc, hb] with w' hs hw'
    exact (mem_boundary_iff_chart_zero (chartAt _ (φ w))
      (extChartAt_source (I := 𝓡∂ 3) (φ w) ▸ hs)).1 hw'
  have h1 := ((EuclideanSpace.proj (0 : Fin 3)).hasFDerivAt.comp w hd).unique
    ((hasFDerivAt_const (0 : ℝ) w).congr_of_eventuallyEq h0)
  exact DFunLike.congr_fun h1 u

/-- The image of the boundary points at which the differential vanishes on the tangent plane of the
boundary is null. -/
theorem volume_image_critical_boundary_eq_zero [SecondCountableTopology M] (hU : IsOpen U)
    (hh : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ h U) :
    volume (h '' {x ∈ U | x ∈ (𝓡∂ 3).boundary M ∧
      ∀ v : EuclideanSpace ℝ (Fin 3), v 0 = 0 →
        mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) h x v = (0 : ℝ)}) = 0 := by
  refine measure_image_eq_zero_of_locally h fun z hz => ?_
  set c := extChartAt (𝓡∂ 3) z
  refine ⟨c.source, extChartAt_source_mem_nhds z, ?_⟩
  let φ : EuclideanSpace ℝ (Fin 2) → M := c.symm ∘ planeInclusion
  set T := planeInclusion ⁻¹' c.target
  have hT : IsOpen T := by
    have hT' : c.target = (𝓡∂ 3).symm ⁻¹' (chartAt _ z).target ∩ range (𝓡∂ 3) :=
      extChartAt_target (I := 𝓡∂ 3) z
    rw [show T = planeInclusion ⁻¹' ((𝓡∂ 3).symm ⁻¹' (chartAt _ z).target) by
      ext w
      simp only [T, hT', mem_preimage, mem_inter_iff, and_iff_left (planeInclusion_mem_range w)]]
    exact ((chartAt _ z).open_target.preimage (𝓡∂ 3).continuous_symm).preimage
      planeInclusion.continuous
  have hφ : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 3) ∞ φ T :=
    (contMDiffOn_extChartAt_symm (n := ∞) z).comp planeInclusion.contDiff.contMDiff.contMDiffOn
      fun w hw => hw
  set O := T ∩ φ ⁻¹' U
  have hO : IsOpen O := hφ.continuousOn.isOpen_inter_preimage hT hU
  have hg : ContDiffOn ℝ ∞ (h ∘ φ) O :=
    (hh.comp (hφ.mono inter_subset_left) fun p hp => hp.2).contDiffOn
  refine measure_mono_null ?_ (volume_image_critical_eq_zero hO hg)
  rintro _ ⟨x, ⟨⟨hxU, hxb, hx0⟩, hxs⟩, rfl⟩
  have hmem : ∀ w ∈ T, φ w ∈ (𝓡∂ 3).boundary M := fun w hw => by
    have hs : φ w ∈ c.source := c.map_target hw
    refine (mem_boundary_iff_chart_zero (chartAt _ z)
      (extChartAt_source (I := 𝓡∂ 3) z ▸ hs)).2 ?_
    show (c (c.symm (planeInclusion w))) 0 = 0
    rw [c.right_inv hw, planeInclusion_apply_zero]
  obtain ⟨w, hw⟩ := exists_planeInclusion_eq (p := c x)
    ((mem_boundary_iff_chart_zero (chartAt _ z) (extChartAt_source (I := 𝓡∂ 3) z ▸ hxs)).1 hxb)
  have hwT : w ∈ T := by
    show planeInclusion w ∈ c.target
    rw [hw]
    exact c.map_source hxs
  have hφw : φ w = x := by
    show c.symm (planeInclusion w) = x
    rw [hw, c.left_inv hxs]
  subst hφw
  refine ⟨w, ⟨⟨hwT, hxU⟩, ?_⟩, rfl⟩
  have hφd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 3) φ w :=
    (hφ.contMDiffAt (hT.mem_nhds hwT)).mdifferentiableAt (by simp)
  have hhd : HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, ℝ) h (φ w) (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) h (φ w)) :=
    ((hh.contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt (by simp)).hasMFDerivAt
  have hd := HasMFDerivAt.comp w hhd hφd.hasMFDerivAt
  rw [← mfderiv_eq_fderiv, hd.mfderiv]
  ext u
  exact hx0 _ (mfderiv_apply_zero_of_eventually_mem_boundary hφd
    (eventually_of_mem (hT.mem_nhds hwT) hmem) u)

/-- Almost every value is regular for the function and for its restriction to the boundary. -/
theorem volume_image_irregular_eq_zero [SecondCountableTopology M] (hU : IsOpen U)
    (hh : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ h U) :
    volume (h '' {x ∈ U | ∀ v : EuclideanSpace ℝ (Fin 3), (x ∈ (𝓡∂ 3).boundary M → v 0 = 0) →
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) h x v = (0 : ℝ)}) = 0 := by
  refine measure_mono_null ?_ (measure_union_null (volume_image_critical_interior_eq_zero hU hh)
    (volume_image_critical_boundary_eq_zero hU hh))
  rw [← image_union]
  refine image_mono fun x ⟨hxU, hx⟩ => ?_
  by_cases hb : x ∈ (𝓡∂ 3).boundary M
  · exact Or.inr ⟨hxU, hb, fun v hv => hx v fun _ => hv⟩
  · refine Or.inl ⟨hxU, ?_, ContinuousLinearMap.ext fun v => hx v fun hb' => absurd hb' hb⟩
    rwa [← (𝓡∂ 3).compl_boundary, mem_compl_iff]

/-- A compact band of levels of a smooth function on a compact 3-manifold contains a level that is
a smooth two-sided surface. -/
theorem exists_isSmoothTwoSidedSurface_level [T2Space M] [CompactSpace M] (hU : IsOpen U)
    (hh : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ h U) {a b : ℝ} (hab : a < b)
    (hK : IsCompact (U ∩ h ⁻¹' Icc a b)) :
    ∃ c ∈ Ioo a b, IsSmoothTwoSidedSurface {x ∈ U | h x = c} := by
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    inferInstanceAs (SecondCountableTopology {p : EuclideanSpace ℝ (Fin 3) // 0 ≤ p 0})
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  obtain ⟨c, hc, hreg⟩ : ∃ c ∈ Ioo a b, c ∉ h '' {x ∈ U | ∀ v : EuclideanSpace ℝ (Fin 3),
      (x ∈ (𝓡∂ 3).boundary M → v 0 = 0) → mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) h x v = (0 : ℝ)} := by
    refine not_subset.1 fun hsub => ?_
    have := measure_mono_null hsub (volume_image_irregular_eq_zero hU hh)
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this
    linarith
  refine ⟨c, hc, ?_, U, fun x => h x - c, hU, hh.sub contMDiffOn_const,
    by ext x; simp [sub_eq_zero], fun x hx => ?_⟩
  · have hcl : IsClosed (U ∩ h ⁻¹' Icc a b ∩ h ⁻¹' {c}) :=
      (hh.continuousOn.mono inter_subset_left).preimage_isClosed_of_isClosed hK.isClosed
        isClosed_singleton
    convert hcl using 1
    ext x
    exact ⟨fun hx => ⟨⟨hx.1, by simp [hx.2, hc.1.le, hc.2.le]⟩, hx.2⟩, fun hx => ⟨hx.1.1, hx.2⟩⟩
  · by_contra hv
    push Not at hv
    refine hreg ⟨x, ⟨hx.1, fun v hb => ?_⟩, hx.2⟩
    have hs : HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun y => h y - c) x
        (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) h x) := by
      have h1 := ((hh.contMDiffAt (hU.mem_nhds hx.1)).mdifferentiableAt (by simp)).hasMFDerivAt.sub
        (hasMFDerivAt_const (I := 𝓡∂ 3) (I' := 𝓘(ℝ, ℝ)) c x)
      have e : mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) h x - 0 = mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) h x := by
        ext v
        exact sub_zero (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) h x v)
      exact e ▸ h1
    rw [← hs.mfderiv]
    exact hv v hb

end Canon
