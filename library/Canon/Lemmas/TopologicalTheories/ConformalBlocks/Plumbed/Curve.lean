/-
Plumbed curves made from band data.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.Band
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.Collapsed
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.Coefficient

/-!
# Plumbed curves along band data

The coordinate on the band and, over the exterior, the charts of the curve read through the
collapse form a complex structure on the glued surface; with the points and coordinates pulled
back it is a plumbed curve.

## Main definitions

* `FarTopology.ConformalBlocks.BandData.IsBandCurve`: the curves made in this way.

## Main results

* `FarTopology.ConformalBlocks.BandData.exists_isBandCurve`: such curves exist.
* `FarTopology.ConformalBlocks.BandData.IsBandCurve.isPlumbed`: they are plumbed.
-/

noncomputable section

open BordismB BordismB.MarkedSurface Set Filter Metric Manifold
open scoped Manifold ContDiff Topology ComplexConjugate

namespace FarTopology.ConformalBlocks

variable {S S' : MarkedSurface} {m : ℕ} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}

/-- The differential of a function read through the collapse. -/
theorem coordinateDifferential_comp_collapse (G : S.Glueing p q g S') {y : S'.surface.carrier}
    (hy : y ∉ range G.seam) {f : S.surface.carrier → ℂ}
    (hf : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) f (G.collapse y))
    (v : TangentSpace (𝓡 2) y) :
    coordinateDifferential (f ∘ G.collapse) y v =
      coordinateDifferential f (G.collapse y) (mfderiv (𝓡 2) (𝓡 2) G.collapse y v) :=
  DFunLike.congr_fun (mfderiv_comp y hf ((G.contMDiffAt_collapse hy).mdifferentiableAt (by simp))) v

namespace BandData

variable {G : S.Glueing p q g S'} {c : ℝ → PointedCurve S m} (D : BandData G c)

/-- The band of a time is open. -/
theorem isOpen_band_slice {s : ℝ} (hs : s ∈ D.times) : IsOpen (D.band s) := by
  have h := D.isOpen_band.preimage (Continuous.prodMk_right s (Y := S'.surface.carrier))
  rwa [show Prod.mk s ⁻¹' {b : ℝ × S'.surface.carrier | b.1 ∈ D.times ∧ b.2 ∈ D.band b.1} =
    D.band s from Set.ext fun z => ⟨fun h => h.2, fun h => ⟨hs, h⟩⟩] at h

/-- The exterior of a time is open. -/
theorem isOpen_exterior_slice {s : ℝ} (hs : s ∈ D.times) : IsOpen (D.exterior s) := by
  have h := D.isOpen_exterior.preimage (Continuous.prodMk_right s (Y := S'.surface.carrier))
  rwa [show Prod.mk s ⁻¹' {b : ℝ × S'.surface.carrier | b.1 ∈ D.times ∧ b.2 ∈ D.exterior b.1} =
    D.exterior s from Set.ext fun z => ⟨fun h => h.2, fun h => ⟨hs, h⟩⟩] at h

/-- Where the band meets the exterior, it lies over the outer collars. -/
theorem mem_collar {s : ℝ} {y : S'.surface.carrier} (hb : y ∈ D.band s) (he : y ∈ D.exterior s) :
    G.collapse y ∈ (c s).coordPreimage (Sum.inl p) (ball 0 D.δ \ closedBall 0 (D.δ / 2)) ∨
      G.collapse y ∈ (c s).coordPreimage (Sum.inl q) (ball 0 D.δ \ closedBall 0 (D.δ / 2)) :=
  hb.imp (fun h => ⟨h.1, h.2, fun h' => he (Or.inl ⟨h.1, h'⟩)⟩)
    fun h => ⟨h.1, h.2, fun h' => he (Or.inr ⟨h.1, h'⟩)⟩

/-- On the overlap the differential of the coordinate is a nonzero multiple of that of a
coordinate of the curve at `p` or at `q`. -/
theorem exists_differential_eq {a : ℝ × ℝ} (ha : a.1 ∈ D.times) {y : S'.surface.carrier}
    (hb : y ∈ D.band a.1) (he : y ∈ D.exterior a.1) :
    ∃ (i : PointIndex S m) (b : ℂ), b ≠ 0 ∧ G.collapse y ∈ (c a.1).coordDomain i ∧
      ∀ v, coordinateDifferential (D.bandCoord a) y v =
        b * coordinateDifferential ((c a.1).coord i ∘ G.collapse) y v := by
  have hseam := D.notMem_seam he
  have hnhd : D.band a.1 ∩ D.exterior a.1 ∈ 𝓝 y :=
    ((D.isOpen_band_slice ha).inter (D.isOpen_exterior_slice ha)).mem_nhds ⟨hb, he⟩
  have hcc := (G.contMDiffAt_collapse hseam).continuousAt
  rcases D.mem_collar hb he with h | h
  · refine ⟨Sum.inl p, 1, one_ne_zero, h.1, fun v => ?_⟩
    have hV := ((D.discp.mem_coordPreimage_iff ha
      (sdiff_subset.trans (ball_subset_ball D.δ_lt.le)) _).1 h).1
    have hev : D.bandCoord a =ᶠ[𝓝 y] (c a.1).coord (Sum.inl p) ∘ G.collapse := by
      filter_upwards [hnhd, hcc.preimage_mem_nhds (D.discp.isOpen_set.mem_nhds hV)] with z hz hz'
      rcases D.mem_collar hz.1 hz.2 with h' | h'
      · exact D.bandCoord_left_collar ha h'
      · exact absurd ((D.discq.mem_coordPreimage_iff ha
          (sdiff_subset.trans (ball_subset_ball D.δ_lt.le)) _).1 h').1
          (Set.disjoint_left.1 D.disjoint_sets hz')
    rw [coordinateDifferential, hev.mfderiv_eq, one_mul]
    rfl
  · have hV := ((D.discq.mem_coordPreimage_iff ha
      (sdiff_subset.trans (ball_subset_ball D.δ_lt.le)) _).1 h).1
    set η := (c a.1).coord (Sum.inl q) (G.collapse y)
    have hη : η ≠ 0 := D.coord_right_ne_zero ha hV
    refine ⟨Sum.inl q, -(Real.exp a.2 : ℂ) / η ^ 2, div_ne_zero (neg_ne_zero.2
      (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')) (pow_ne_zero _ hη), h.1, fun v => ?_⟩
    have hev : D.bandCoord a =ᶠ[𝓝 y]
        (fun w => (Real.exp a.2 : ℂ) / w) ∘ ((c a.1).coord (Sum.inl q) ∘ G.collapse) := by
      filter_upwards [hnhd, hcc.preimage_mem_nhds (D.discq.isOpen_set.mem_nhds hV)] with z hz hz'
      rcases D.mem_collar hz.1 hz.2 with h' | h'
      · exact absurd ((D.discp.mem_coordPreimage_iff ha
          (sdiff_subset.trans (ball_subset_ball D.δ_lt.le)) _).1 h').1
          (Set.disjoint_right.1 D.disjoint_sets hz')
      · exact D.bandCoord_right_collar ha h'
    have hd : HasDerivAt (fun w => (Real.exp a.2 : ℂ) / w) (-(Real.exp a.2 : ℂ) / η ^ 2) η :=
      ((hasDerivAt_const η (Real.exp a.2 : ℂ)).div (hasDerivAt_id η) hη).congr_deriv (by
        simp)
    have hg : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) ((c a.1).coord (Sum.inl q) ∘ G.collapse) y :=
      (((((c a.1).contMDiffOn_coord _).contMDiffAt (((c a.1).insertion.coord _).open_source.mem_nhds
        h.1))).mdifferentiableAt (by simp)).comp y
        ((G.contMDiffAt_collapse hseam).mdifferentiableAt (by simp))
    rw [coordinateDifferential, hev.mfderiv_eq]
    exact DFunLike.congr_fun
      ((hd.complexToReal_fderiv.hasMFDerivAt).comp (f := (c a.1).coord (Sum.inl q) ∘ G.collapse)
        y hg.hasMFDerivAt).mfderiv v

/-- The band curves at the time `a.1` and the logarithm `a.2` of the parameter. -/
structure IsBandCurve (a : ℝ × ℝ) (c' : PointedCurve S' m) : Prop where
  /-- The time is one of those of the data. -/
  mem : a.1 ∈ D.times
  /-- The parameter is small. -/
  le : a.2 ≤ logParameterBound D.κ (frameScale (c a.1) p q D.P D.Q)
  /-- The coordinate on the band is holomorphic. -/
  holomorphic_band : c'.complexStructure.IsHolomorphicOn (D.bandCoord a) (D.band a.1)
  /-- The collapse is holomorphic on the exterior. -/
  holomorphic_exterior : ∀ y ∈ D.exterior a.1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
    (M := c'.complexStructure.Curve) (M' := (c a.1).complexStructure.Curve) G.collapse y
  /-- The points lie in the exterior over those of the curve. -/
  point : ∀ i, c'.point i ∈ D.exterior a.1 ∧
    G.collapse (c'.point i) = (c a.1).point (glueingPointIndex G i)
  /-- The domains of the coordinates are over those of the curve. -/
  coordDomain : ∀ i, c'.coordDomain i =
    D.exterior a.1 ∩ G.collapse ⁻¹' (c a.1).coordDomain (glueingPointIndex G i)
  /-- The coordinates are those of the curve read through the collapse. -/
  coord : ∀ i, c'.coord i = (c a.1).coord (glueingPointIndex G i) ∘ G.collapse

/-- **Band curves exist.** -/
theorem exists_isBandCurve {a : ℝ × ℝ} (ha : a.1 ∈ D.times)
    (hℓ : a.2 ≤ logParameterBound D.κ (frameScale (c a.1) p q D.P D.Q))
    (hp : ∀ x, ∃ k, (c a.1).point (Sum.inr k) ∈
      connectedComponent (α := S.surface.carrier) x) :
    ∃ c' : PointedCurve S' m, D.IsBandCurve a c' := by
  set C := (c a.1).complexStructure
  let χ : S.surface.carrier → OpenPartialHomeomorph S.surface.carrier ℂ :=
    fun x => chartAt ℂ (M := C.Curve) x
  have hχ : ∀ x, χ x ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C.Curve := fun x =>
    IsManifold.chart_mem_maximalAtlas (M := C.Curve) x
  have hχd : ∀ x y : S.surface.carrier, y ∈ (χ x).source →
      MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (χ x) y := fun x y hy =>
    ((C.contMDiffOn_chart _ (chart_mem_atlas ℂ (M := C.Curve) x)).contMDiffAt
      ((χ x).open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  let U : Option S.surface.carrier → Set S'.surface.carrier := fun o =>
    o.elim (D.band a.1) fun x => D.exterior a.1 ∩ G.collapse ⁻¹' (χ x).source
  let f : Option S.surface.carrier → S'.surface.carrier → ℂ := fun o =>
    o.elim (D.bandCoord a) fun x => χ x ∘ G.collapse
  have hcont : ContinuousOn G.collapse (D.exterior a.1) := fun y hy =>
    (G.contMDiffAt_collapse (D.notMem_seam hy)).continuousAt.continuousWithinAt
  have hU : ∀ o, IsOpen (U o) := fun o => by
    cases o
    · exact D.isOpen_band_slice ha
    · exact hcont.isOpen_inter_preimage (D.isOpen_exterior_slice ha) (χ _).open_source
  have hcov : ∀ y, ∃ o, y ∈ U o := fun y =>
    (D.mem_band_or_exterior a.1 y).elim (fun h => ⟨none, h⟩)
      fun h => ⟨some (G.collapse y), h, mem_chart_source ℂ (M := C.Curve) _⟩
  have hf : ∀ o, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ (f o) (U o) := fun o y hy => by
    cases o with
    | none => exact (D.contMDiffAt_bandCoord_slice ha hy).contMDiffWithinAt
    | some x =>
      exact (((C.contMDiffOn_chart _ (chart_mem_atlas ℂ (M := C.Curve) x)).contMDiffAt
        ((χ x).open_source.mem_nhds hy.2)).comp y
          (G.contMDiffAt_collapse (D.notMem_seam hy.1))).contMDiffWithinAt
  have hfp : ∀ o, ∀ y ∈ U o, S'.surface.orientation.PreservesAt planeOrientation (f o) y := by
    intro o y hy
    cases o with
    | none => exact D.preservesAt_bandCoord ha hℓ hy
    | some x =>
      exact (C.preservesAt_chart _ (chart_mem_atlas ℂ (M := C.Curve) x) _ hy.2).comp
        (G.preservesAt_collapse y (D.notMem_seam hy.1)) (hχd x _ hy.2)
        ((G.contMDiffAt_collapse (D.notMem_seam hy.1)).mdifferentiableAt (by simp))
  -- holomorphic functions of the curve read through the collapse have multiple differentials
  have hmul : ∀ {e : OpenPartialHomeomorph C.Curve ℂ},
      e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C.Curve → ∀ {h : S.surface.carrier → ℂ}
      {y : S'.surface.carrier}, y ∉ range G.seam → G.collapse y ∈ e.source →
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := C.Curve) h (G.collapse y) →
      ∃ k : ℂ, ∀ v, coordinateDifferential (h ∘ G.collapse) y v =
        k * coordinateDifferential ((e : S.surface.carrier → ℂ) ∘ G.collapse) y v := by
    intro e he h y hy hye hh
    have hed : MDifferentiableAt (M := S.surface.carrier) (𝓡 2) 𝓘(ℝ, ℂ) e (G.collapse y) :=
      ((PointedCurve.contMDiffOn_of_mem_maximalAtlas_curve C he).contMDiffAt
        (e.open_source.mem_nhds hye)).mdifferentiableAt (by simp)
    obtain ⟨k, hk⟩ := C.exists_eq_mul_of_mdifferentiableAt he hye hed hh
    exact ⟨k, fun v => by
      rw [coordinateDifferential_comp_collapse G hy
          (C.mdifferentiableAt_of_mdifferentiableAt_curve hh), hk]
      exact congrArg (k * ·) (coordinateDifferential_comp_collapse G hy hed v).symm⟩
  have hχh : ∀ x y : S.surface.carrier, y ∈ (χ x).source →
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := C.Curve) (χ x : S.surface.carrier → ℂ) y := fun x y hy =>
    mdifferentiableAt_atlas (chart_mem_atlas ℂ (M := C.Curve) x) hy
  have hcomp : ∀ o o', ∀ y ∈ U o, y ∈ U o' →
      ∃ k : ℂ, ∀ v, coordinateDifferential (f o') y v = k * coordinateDifferential (f o) y v := by
    intro o o' y hy hy'
    cases o with
    | none =>
      cases o' with
      | none => exact ⟨1, fun v => (one_mul _).symm⟩
      | some x =>
        obtain ⟨i, b, hb, hi, hW⟩ := D.exists_differential_eq ha hy hy'.1
        obtain ⟨k, hk⟩ := hmul ((c a.1).insertion.2 i).1 (D.notMem_seam hy'.1) hi
          (hχh x _ hy'.2)
        refine ⟨k / b, fun v => ?_⟩
        show _ = k / b * coordinateDifferential (D.bandCoord a) y v
        rw [hW, ← mul_assoc, div_mul_cancel₀ _ hb]
        exact hk v
    | some x =>
      cases o' with
      | none =>
        obtain ⟨i, b, -, hi, hW⟩ := D.exists_differential_eq ha hy' hy.1
        obtain ⟨k, hk⟩ := hmul (hχ x) (h := (c a.1).coord i) (D.notMem_seam hy.1) hy.2
          (((contMDiffOn_of_mem_maximalAtlas ((c a.1).insertion.2 i).1).contMDiffAt
            (((c a.1).insertion.coord i).open_source.mem_nhds hi)).mdifferentiableAt (by simp))
        refine ⟨b * k, fun v => ?_⟩
        show coordinateDifferential (D.bandCoord a) y v = _
        rw [hW, hk, mul_assoc]
        rfl
      | some x' => exact hmul (hχ x) (D.notMem_seam hy.1) hy.2 (hχh x' _ hy'.2)
  obtain ⟨J, hJ⟩ := ComplexStructure.exists_of_coordinates U f hU hcov hf hfp hcomp
  have hcol : ∀ y ∈ D.exterior a.1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := J.Curve) (M' := C.Curve)
      G.collapse y := by
    intro y hy
    have hx : G.collapse y ∈ (χ (G.collapse y)).source := mem_chart_source ℂ (M := C.Curve) _
    refine ((mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ (M := C.Curve) (G.collapse y))
      ((χ _).map_source hx)).comp (M := J.Curve) y
      (hJ (some (G.collapse y)) y ⟨hy, hx⟩)).congr_of_eventuallyEq ?_
    filter_upwards [(G.contMDiffAt_collapse (D.notMem_seam hy)).continuousAt.preimage_mem_nhds
      ((χ _).open_source.mem_nhds hx)] with w hw
    exact ((χ _).left_inv hw).symm
  have hpts : ∀ i, i ≠ Sum.inl p → i ≠ Sum.inl q →
      ∃ y ∈ D.exterior a.1, G.collapse y = (c a.1).point i := by
    intro i hip hiq
    have hne : (c a.1).point i ∈ ({(p : S.surface.carrier), (q : S.surface.carrier)} : Set _)ᶜ := by
      rintro (h | h)
      · exact hip ((c a.1).insertion.point_injective (h.trans ((c a.1).point_inl p).symm))
      · exact hiq ((c a.1).insertion.point_injective (h.trans ((c a.1).point_inl q).symm))
    obtain ⟨y, hy, hye⟩ := G.bijOn_collapse.surjOn hne
    refine ⟨y, fun h => ?_, hye⟩
    rw [hye] at h
    have hle : closedBall (0 : ℂ) (D.δ / 2) ⊆ closedBall 0 D.δ :=
      closedBall_subset_closedBall (by linarith [D.δ_pos])
    exact (D.isPlumbingRadius ha).2.2.2.2 i hip hiq
      (h.imp (fun h' => ⟨h'.1, hle h'.2⟩) fun h' => ⟨h'.1, hle h'.2⟩)
  obtain ⟨c', rfl, hc'⟩ := PointedCurve.exists_of_collapse G (c a.1) J
    (D.isOpen_exterior_slice ha) (fun y hy => D.notMem_seam hy) hcol hpts hp
  exact ⟨c', ha, hℓ, hJ none, hcol, fun i => ⟨(hc' i).1, (hc' i).2.1⟩, fun i => (hc' i).2.2.1,
    fun i => funext (hc' i).2.2.2⟩

namespace IsBandCurve

variable {D} {a : ℝ × ℝ} {c' : PointedCurve S' m} (h : D.IsBandCurve a c')

include h

/-- **Band curves are plumbed.** -/
theorem isPlumbed : PointedCurve.IsPlumbed G (c a.1) (Real.exp a.2) c' := by
  refine ⟨Real.exp_pos _, D.δ, D.δ / 2, D.bandCoord a, ⟨half_pos D.δ_pos, half_lt_self D.δ_pos⟩,
    D.isPlumbingRadius h.mem,
    fun y hy => h.holomorphic_exterior y hy,
    ⟨D.bijOn_bandCoord h.mem h.le, h.holomorphic_band⟩,
    fun y hy => D.bandCoord_left_collar h.mem hy, fun y hy => D.bandCoord_right_collar h.mem hy,
    fun y hy => ⟨D.bandCoord_mul_conj_mem h.mem hy, D.bandCoord_mul_mem h.mem hy⟩,
    D.bandCoord_seam_mul_conj_mem h.mem, fun y x hx => ?_, fun k =>
      ⟨D.notMem_seam (h.point _).1, (h.point _).2, .of_eq (h.coord _)⟩⟩
  have e : glueingPointIndex G (Sum.inl y : PointIndex S' m) = Sum.inl x :=
    congrArg Sum.inl (Subtype.ext hx)
  exact .of_eq (e ▸ h.coord (Sum.inl y))

end IsBandCurve

end BandData

end FarTopology.ConformalBlocks

end
