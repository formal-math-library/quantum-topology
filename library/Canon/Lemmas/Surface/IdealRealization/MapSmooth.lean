/-
Maps between glued spaces of ideal triangles are smooth and preserve the orientation.
-/
import Canon.Lemmas.Surface.IdealRealization.Orientation
import Canon.Lemmas.Manifold.OrientationPreserves

/-!
# Smoothness of the maps between glued spaces of ideal triangles

An injective map of faces that is compatible with two labellings of sides induces a map
`Surface.IdealRealization.map` between the glued spaces.  Read in the charts of the two glued
spaces it is, near every point, an affine map of the plane whose linear part has positive
determinant: on the interior of a face it is the identity, and around a side it is a translation,
by one unit when a boundary side of the source becomes an inner side of the target.  Hence the
map is smooth and preserves the orientations given by the charts.  These are the maps of the
gluings of triangulated surfaces.

## Main results

* `Surface.IdealRealization.exists_isPosAffine_map`: the map read in the preferred charts.
* `Surface.IdealRealization.contMDiff_map`: the map is smooth.
* `Surface.IdealRealization.preserves_map`: the map preserves the orientation.
-/

open Topology Set Module
open scoped Manifold ContDiff

noncomputable section

namespace Surface

namespace IdealRealization

variable {F₁ E₁ F E : Type*} {side₁ : F₁ → Fin 3 → E₁} {side : F → Fin 3 → E}

/-- Near every point, a map between glued spaces read in suitable charts of the two atlases is
an affine map with linear part of positive determinant: the identity in the charts of a face,
a translation in the charts around a side. -/
theorem exists_isPosAffine_map_aux (hs₁ : SideLeTwo side₁) (hs : SideLeTwo side) (φ : F₁ → F)
    (hφ : Function.Injective φ) (ψ : E₁ → E) (h : ∀ f k, side (φ f) k = ψ (side₁ f k))
    (z : IdealRealization side₁) :
    ∃ c₁ ∈ atlasSet hs₁, ∃ c ∈ atlasSet hs, z ∈ c₁.source ∧ map φ hφ ψ h z ∈ c.source ∧
      ∃ Φ, IsPosAffine Φ ∧ ∀ᶠ z' in 𝓝 z, (c (map φ hφ ψ h z')).1 = Φ (c₁ z').1 := by
  obtain ⟨g, x, rfl⟩ := exists_rep z
  by_cases hpos : ∀ i, 0 < (x : Fin 3 → ℝ) i
  · refine ⟨faceChart hs₁ g, Or.inl ⟨g, rfl⟩, faceChart hs (φ g), Or.inl ⟨φ g, rfl⟩,
      ⟨x, rfl, hpos⟩, ⟨x, rfl, hpos⟩, fun u => u, IsPosAffine.id, ?_⟩
    filter_upwards [(isOpen_faceNhd hs₁ g).mem_nhds ⟨x, rfl, hpos⟩] with z' hz'
    obtain ⟨x', rfl, hpos'⟩ := hz'
    rw [map_mk, faceChart_coe hs (φ g) hpos', faceChart_coe hs₁ g hpos']
  · push Not at hpos
    obtain ⟨i, hi⟩ := hpos
    have hi0 : (x : Fin 3 → ℝ) i = 0 := le_antisymm hi (idealTriangle_nonneg x.2 i)
    obtain ⟨k, hk⟩ := exists_side_of_eq_zero hi0
    have hnear : NearSide (x : Fin 3 → ℝ) k := nearSide_of_side x.2 hk
    refine ⟨edgeChart hs₁ g k, Or.inr ⟨g, k, rfl⟩, edgeChart hs (φ g) k, Or.inr ⟨φ g, k, rfl⟩,
      ⟨g, x, k, rfl, hnear, rfl⟩, ⟨φ g, x, k, rfl, hnear, rfl⟩,
      fun u => u + (edgeShift side (φ g) k - edgeShift side₁ g k),
      IsPosAffine.id.add_const _, ?_⟩
    filter_upwards [(isOpen_edgeNhd hs₁ (side₁ g k)).mem_nhds ⟨g, x, k, rfl, hnear, rfl⟩]
      with z' hz'
    obtain ⟨g', x', j, rfl, hj, hje⟩ := hz'
    have hje' : side (φ g') j = side (φ g) k := by rw [h, h, hje]
    rw [map_mk, edgeChart_coe hs (φ g) k ⟨φ g', x', j, rfl, hj, hje'⟩,
      edgeChart_coe hs₁ g k ⟨g', x', j, rfl, hj, hje⟩, edgeChartMap_mk, edgeChartMap_mk,
      edgeChartFun_of_nearSide hj hje', edgeChartFun_of_nearSide hj hje]
    have hiff : (φ g', j) = (φ g, k) ↔ (g', j) = (g, k) := by
      simp only [Prod.mk.injEq, hφ.eq_iff]
    by_cases hc : (g', j) = (g, k)
    · rw [if_pos (hiff.2 hc), if_pos hc]
      abel
    · rw [if_neg (mt hiff.1 hc), if_neg hc]
      abel

/-- Near every point, a map between glued spaces read in the preferred charts at the point and
at its image is an affine map with linear part of positive determinant. -/
theorem exists_isPosAffine_map [hs₁ : Fact (SideLeTwo side₁)] [hs : Fact (SideLeTwo side)]
    (φ : F₁ → F) (hφ : Function.Injective φ) (ψ : E₁ → E)
    (h : ∀ f k, side (φ f) k = ψ (side₁ f k)) (z : IdealRealization side₁) :
    ∃ Φ, IsPosAffine Φ ∧ ∀ᶠ z' in 𝓝 z,
      (chartAt (EuclideanHalfSpace 2) (map φ hφ ψ h z) (map φ hφ ψ h z')).1 =
        Φ (chartAt (EuclideanHalfSpace 2) z z').1 := by
  obtain ⟨c₁, hc₁, c, hc, hz, hz', Φ, hΦ, hev⟩ :=
    exists_isPosAffine_map_aux hs₁.out hs.out φ hφ ψ h z
  obtain ⟨φ₁, hφ₁, hev₁⟩ := exists_isPosAffine_chart hs₁.out (chartAt_mem_atlasSet z) hc₁
    (mem_chart_source _ z) hz
  obtain ⟨φ₂, hφ₂, hev₂⟩ := exists_isPosAffine_chart hs.out hc
    (chartAt_mem_atlasSet (map φ hφ ψ h z)) hz' (mem_chart_source _ _)
  refine ⟨fun u => φ₂ (Φ (φ₁ u)), hφ₂.comp (hΦ.comp hφ₁), ?_⟩
  filter_upwards [hev, hev₁, (continuous_map φ hφ ψ h).continuousAt.eventually hev₂]
    with z' h1 h2 h3
  rw [h3, h1, h2]

/-- A map between glued spaces, written in the preferred charts at a point and at its image,
agrees near the image of the point, within the half-plane, with an affine map with linear part
of positive determinant. -/
theorem exists_isPosAffine_writtenInExtChartAt_map [hs₁ : Fact (SideLeTwo side₁)]
    [hs : Fact (SideLeTwo side)] (φ : F₁ → F) (hφ : Function.Injective φ) (ψ : E₁ → E)
    (h : ∀ f k, side (φ f) k = ψ (side₁ f k)) (z : IdealRealization side₁) :
    ∃ Φ, IsPosAffine Φ ∧ ∀ᶠ u in 𝓝[range (𝓡∂ 2)] (extChartAt (𝓡∂ 2) z z),
      writtenInExtChartAt (𝓡∂ 2) (𝓡∂ 2) z (map φ hφ ψ h) u = Φ u := by
  obtain ⟨Φ, hΦ, hev⟩ := exists_isPosAffine_map φ hφ ψ h z
  refine ⟨Φ, hΦ, ?_⟩
  set c := chartAt (EuclideanHalfSpace 2) z with hc
  have hzs : z ∈ c.source := mem_chart_source _ z
  have hv : extChartAt (𝓡∂ 2) z z = (𝓡∂ 2) (c z) := rfl
  have hy : (𝓡∂ 2).symm ((𝓡∂ 2) (c z)) ∈ c.target := by
    rw [(𝓡∂ 2).left_inv]
    exact c.map_source hzs
  have hcont : ContinuousAt (fun u => c.symm ((𝓡∂ 2).symm u)) ((𝓡∂ 2) (c z)) :=
    (c.continuousAt_symm hy).comp (𝓡∂ 2).continuous_symm.continuousAt
  have hcz : c.symm ((𝓡∂ 2).symm ((𝓡∂ 2) (c z))) = z := by
    rw [(𝓡∂ 2).left_inv, c.left_inv hzs]
  have h1 : ∀ᶠ u in 𝓝 ((𝓡∂ 2) (c z)),
      (chartAt (EuclideanHalfSpace 2) (map φ hφ ψ h z)
        (map φ hφ ψ h (c.symm ((𝓡∂ 2).symm u)))).1 = Φ (c (c.symm ((𝓡∂ 2).symm u))).1 := by
    have hev' : ∀ᶠ z' in 𝓝 (c.symm ((𝓡∂ 2).symm ((𝓡∂ 2) (c z)))),
        (chartAt (EuclideanHalfSpace 2) (map φ hφ ψ h z) (map φ hφ ψ h z')).1 =
          Φ (c z').1 := by
      rw [hcz]
      exact hev
    exact hcont.eventually hev'
  have h2 : ∀ᶠ u in 𝓝 ((𝓡∂ 2) (c z)), (𝓡∂ 2).symm u ∈ c.target :=
    (𝓡∂ 2).continuous_symm.continuousAt.eventually (c.open_target.mem_nhds hy)
  rw [hv]
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds h1,
    eventually_nhdsWithin_of_eventually_nhds h2, self_mem_nhdsWithin] with u hu1 hu2 hu3
  have h3 : ((𝓡∂ 2).symm u).1 = u := (𝓡∂ 2).right_inv hu3
  change (chartAt (EuclideanHalfSpace 2) (map φ hφ ψ h z)
    (map φ hφ ψ h (c.symm ((𝓡∂ 2).symm u)))).1 = Φ u
  rw [hu1, c.right_inv hu2, h3]

/-- **The maps between glued spaces of ideal triangles are smooth.**  The map induced by an
injective map of faces compatible with the labellings of the sides is of every class of
differentiability for the charts of the two glued spaces. -/
theorem contMDiff_map [Fact (SideLeTwo side₁)] [Fact (SideLeTwo side)] (φ : F₁ → F)
    (hφ : Function.Injective φ) (ψ : E₁ → E) (h : ∀ f k, side (φ f) k = ψ (side₁ f k))
    (n : WithTop ℕ∞) :
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) n (map (side₁ := side₁) (side := side) φ hφ ψ h) := by
  intro z
  obtain ⟨Φ, hΦ, hev⟩ := exists_isPosAffine_writtenInExtChartAt_map φ hφ ψ h z
  rw [contMDiffAt_iff]
  refine ⟨(continuous_map φ hφ ψ h).continuousAt, ?_⟩
  exact (hΦ.contDiff n).contDiffWithinAt.congr_of_eventuallyEq hev
    (hev.self_of_nhdsWithin (mem_range_self _))

/-- The differential of a map between glued spaces of ideal triangles is, at every point, a
linear map of positive determinant of the plane. -/
theorem exists_hasMFDerivAt_map [Fact (SideLeTwo side₁)] [Fact (SideLeTwo side)] (φ : F₁ → F)
    (hφ : Function.Injective φ) (ψ : E₁ → E) (h : ∀ f k, side (φ f) k = ψ (side₁ f k))
    (z : IdealRealization side₁) :
    ∃ L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      0 < LinearMap.det (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ∧
        HasMFDerivAt (𝓡∂ 2) (𝓡∂ 2) (map (side₁ := side₁) (side := side) φ hφ ψ h) z L := by
  obtain ⟨Φ, hΦ, hev⟩ := exists_isPosAffine_writtenInExtChartAt_map φ hφ ψ h z
  obtain ⟨L, hL, hd⟩ := hΦ.hasFDerivAt
  refine ⟨L, hL, (continuous_map φ hφ ψ h).continuousAt, ?_⟩
  exact (hd _).hasFDerivWithinAt.congr_of_eventuallyEq hev
    (hev.self_of_nhdsWithin (mem_range_self _))

/-- **The maps between glued spaces of ideal triangles preserve the orientation.**  The map
induced by an injective map of faces compatible with the labellings of the sides carries the
orientation given by the charts of the source to that of the target; in particular its
differential is invertible at every point, also at the points of a boundary side of the source
that becomes an inner side of the target. -/
theorem preserves_map [Fact (SideLeTwo side₁)] [Fact (SideLeTwo side)] (φ : F₁ → F)
    (hφ : Function.Injective φ) (ψ : E₁ → E) (h : ∀ f k, side (φ f) k = ψ (side₁ f k)) :
    (orientation (side := side₁)).Preserves (orientation (side := side))
      (map (side₁ := side₁) (side := side) φ hφ ψ h) := by
  rw [Manifold.Orientation.preserves_iff]
  intro z
  obtain ⟨L, hL, hmf⟩ := exists_hasMFDerivAt_map φ hφ ψ h z
  let A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.equivOfDetNeZero
      (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) hL.ne'
  have hA : _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) A
      planeOrientation = planeOrientation :=
    (_root_.Orientation.map_eq_iff_det_pos planeOrientation A (by simp)).2 hL
  refine ⟨A, fun v => ?_, hA⟩
  rw [hmf.mfderiv]
  rfl

end IdealRealization

end Surface
