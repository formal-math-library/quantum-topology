/-
Maps into boxes, read in the coordinates of the half-space.
-/
import Canon.Lemmas.Manifold.BoundaryInverse
import Canon.Lemmas.Manifold.HalfSpaceModelMap
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.Lane

/-!
# Boxes and coordinates

A box is an open smooth embedding of the half-space that keeps the boundary.  A lane that passes
through a box is read there as a map between pieces of the model, whose differential within the
half-space is injective, keeps the boundary plane and does not turn the depth around.

## Main definitions

* `Sutured.GoodSurface.IsBox B`: `B` is a box.
* `Sutured.GoodSurface.reading B L`: the lane `L` in the coordinates of the box `B`.

## Main results

* `Sutured.GoodSurface.reading_spec`: the differential of the reading along the central line.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Sutured.GoodSurface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- An open smooth embedding of the half-space with bijective differentials that keeps the
boundary. -/
structure IsBox (B : EuclideanHalfSpace 3 → M) : Prop where
  /-- It is an open embedding. -/
  isOpenEmbedding : Topology.IsOpenEmbedding B
  /-- It is smooth. -/
  contMDiff : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ B
  /-- Its differentials are bijective. -/
  bijective : ∀ x, Bijective (mfderiv (𝓡∂ 3) (𝓡∂ 3) B x)
  /-- It keeps the boundary. -/
  boundary : ∀ x, x.1 0 = 0 → B x ∈ (𝓡∂ 3).boundary M

/-- The half-space as a set of the model vector space. -/
def halfSet : Set (EuclideanSpace ℝ (Fin 3)) :=
  range (𝓡∂ 3)

theorem mem_halfSet {y : EuclideanSpace ℝ (Fin 3)} : y ∈ halfSet ↔ 0 ≤ y 0 :=
  Manifold.HalfSpace.mem_range_model

/-- A map of the half-space to the model space read on the half-space as a set. -/
def extended (f : EuclideanHalfSpace 3 → EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  f ∘ (𝓡∂ 3).symm

theorem extended_val (f : EuclideanHalfSpace 3 → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanHalfSpace 3) : extended f x.1 = f x :=
  congrArg f ((𝓡∂ 3).left_inv x)

/-- The central point at height `v`, as a vector. -/
def axis (v : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[0, 0, v]

@[simp]
theorem val_point_axis (v : ℝ) : (point 0 0 v).1 = axis v := by
  simp [axis]

theorem axis_mem (v : ℝ) : axis v ∈ halfSet :=
  mem_halfSet.2 (by simp [axis])

theorem hasDerivAt_axis (v : ℝ) : HasDerivAt axis (EuclideanSpace.single 2 1) v := by
  have h : axis = fun w : ℝ => w • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    funext w
    ext i
    fin_cases i <;> simp [axis]
  rw [h]
  simpa using (hasDerivAt_id v).smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))

theorem uniqueDiffOn_halfSet : UniqueDiffOn ℝ halfSet :=
  (𝓡∂ 3).uniqueDiffOn

/-- A map of the half-space into the model space with the given differential within it. -/
theorem hasMFDerivAt_comp_val {f : EuclideanHalfSpace 3 → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanHalfSpace 3}
    {D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (h : HasFDerivWithinAt (extended f) D halfSet x.1) :
    HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) f x D := by
  have hv : HasMFDerivWithinAt (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) univ x
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) :=
    ((𝓡∂ 3).hasMFDerivAt (x := x)).hasMFDerivWithinAt
  have h1 := h.hasMFDerivWithinAt.comp x hv fun y _ => mem_range_self y
  have he : extended f ∘ (𝓡∂ 3) = f := funext fun y => extended_val f y
  have h2 : HasMFDerivWithinAt (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (extended f ∘ (𝓡∂ 3)) univ x D := h1
  rw [he] at h2
  exact hasMFDerivWithinAt_univ.1 h2

/-- A smooth map of the half-space is smooth within the half-space as a set. -/
theorem contDiffWithinAt_extended {f : EuclideanHalfSpace 3 → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanHalfSpace 3}
    (h : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ f x) :
    ContDiffWithinAt ℝ ∞ (extended f) halfSet x.1 := by
  rw [contMDiffAt_iff] at h
  obtain ⟨-, h⟩ := h
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp] at h
  simpa [extended, halfSet, extChartAt, Function.comp_def, chartAt_self_eq] using h

/-- A map into the model space with a nonnegative first coordinate, followed by a box. -/
theorem IsBox.symm_comp_spec [IsManifold (𝓡∂ 3) ∞ M] {B : EuclideanHalfSpace 3 → M} (hB : IsBox B)
    {f : EuclideanHalfSpace 3 → EuclideanSpace ℝ (Fin 3)} (h0 : ∀ y, 0 ≤ f y 0)
    {x : EuclideanHalfSpace 3}
    (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ f y)
    {D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hD : HasFDerivWithinAt (extended f) D halfSet x.1) (hinj : Injective D) :
    (∀ᶠ y in 𝓝 x, ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ (fun y => B ((𝓡∂ 3).symm (f y))) y) ∧
      Bijective (mfderiv (𝓡∂ 3) (𝓡∂ 3) (fun y => B ((𝓡∂ 3).symm (f y))) x) := by
  have hsym : ∀ᶠ y in 𝓝 x, ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ ((𝓡∂ 3).symm ∘ f) y := by
    obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 hf
    have hs : ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ ((𝓡∂ 3).symm ∘ f) U :=
      Manifold.HalfSpace.contMDiffOn_symm_comp (fun y hy => (hU y hy).contMDiffWithinAt)
        fun y _ => h0 y
    exact eventually_nhds_iff.2
      ⟨U, fun y hy => hs.contMDiffAt (hUo.mem_nhds hy), hUo, hxU⟩
  refine ⟨hsym.mono fun y hy => (hB.contMDiff _).comp y hy, ?_⟩
  have hsd : HasMFDerivAt (𝓡∂ 3) (𝓡∂ 3) ((𝓡∂ 3).symm ∘ f) x D :=
    hasMFDerivWithinAt_univ.1 (Manifold.HalfSpace.hasMFDerivWithinAt_symm_comp
      (hasMFDerivWithinAt_univ.2 (hasMFDerivAt_comp_val hD)) (h0 x) fun y _ => h0 y)
  rw [show (fun y => B ((𝓡∂ 3).symm (f y))) = B ∘ ((𝓡∂ 3).symm ∘ f) from rfl,
    (((hB.contMDiff _).mdifferentiableAt (by simp)).hasMFDerivAt.comp x hsd).mfderiv]
  exact (hB.bijective _).comp ⟨hinj, D.toLinearMap.injective_iff_surjective.1 hinj⟩

variable (B L : EuclideanHalfSpace 3 → M)

/-- The lane `L` in the coordinates of the box `B`. -/
def reading (x : EuclideanHalfSpace 3) : EuclideanSpace ℝ (Fin 3) :=
  have : Nonempty (EuclideanHalfSpace 3) := ⟨point 0 0 0⟩
  (invFun B (L x)).1

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] in
theorem reading_nonneg (x : EuclideanHalfSpace 3) : 0 ≤ reading B L x 0 :=
  have : Nonempty (EuclideanHalfSpace 3) := ⟨point 0 0 0⟩
  (invFun B (L x)).2

variable {B L}

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] in
theorem box_reading (x : EuclideanHalfSpace 3) (hx : L x ∈ range B) :
    B ((𝓡∂ 3).symm (reading B L x)) = L x := by
  have : Nonempty (EuclideanHalfSpace 3) := ⟨point 0 0 0⟩
  rw [reading]
  exact (congrArg B ((𝓡∂ 3).left_inv _)).trans (invFun_eq hx)

theorem reading_box (hB : IsBox B) {x : EuclideanHalfSpace 3} {z : EuclideanHalfSpace 3}
    (hx : L x = B z) : reading B L x = z.1 := by
  have : Nonempty (EuclideanHalfSpace 3) := ⟨point 0 0 0⟩
  rw [reading, hx, leftInverse_invFun hB.isOpenEmbedding.injective]

variable [IsManifold (𝓡∂ 3) ∞ M]

theorem contMDiffAt_reading (hB : IsBox B) {x : EuclideanHalfSpace 3}
    (hL : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ L x) (hx : L x ∈ range B) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (reading B L) x := by
  have : Nonempty (EuclideanHalfSpace 3) := ⟨point 0 0 0⟩
  obtain ⟨z, hz⟩ := hx
  obtain ⟨Φ, hzΦ, hΦ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv_of_boundary
    hB.contMDiff (hB.bijective z) (Eventually.of_forall fun y hy =>
      hB.boundary y (Manifold.HalfSpace.mem_boundary_iff.1 hy))
  have hinv : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ (invFun B) (L x) := by
    have hmem : L x ∈ Φ.target := by
      rw [← hz, hΦ hzΦ]
      exact Φ.map_source hzΦ
    refine (Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds hmem)).congr_of_eventuallyEq
      (eventually_of_mem (Φ.open_target.mem_nhds hmem) fun p hp => ?_)
    refine hB.isOpenEmbedding.injective ?_
    have hs : Φ.symm p ∈ Φ.source := Φ.symm.map_source hp
    have hp' : B (Φ.symm p) = p := by
      rw [hΦ hs]
      exact Φ.toPartialEquiv.right_inv hp
    exact (invFun_eq ⟨_, hp'⟩).trans hp'.symm
  exact ((𝓡∂ 3).contMDiff _).comp x (hinv.comp x hL)

theorem eventually_contMDiffAt_reading (hB : IsBox B) {x : EuclideanHalfSpace 3}
    (hL : ∀ᶠ y in 𝓝 x, ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ L y) (hx : L x ∈ range B) :
    ∀ᶠ y in 𝓝 x, L y ∈ range B ∧
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (reading B L) y := by
  filter_upwards [hL, hL.self_of_nhds.continuousAt.preimage_mem_nhds
    (hB.isOpenEmbedding.isOpen_range.mem_nhds hx)] with y hy hy'
  exact ⟨hy', contMDiffAt_reading hB hy hy'⟩

/-- A point of the boundary is read at depth zero. -/
theorem reading_depth (hB : IsBox B) {x : EuclideanHalfSpace 3} (hx : L x ∈ range B)
    (hb : L x ∈ (𝓡∂ 3).boundary M) : reading B L x 0 = 0 := by
  obtain ⟨z, hz⟩ := hx
  rw [reading_box hB hz.symm]
  by_contra hz0
  have hzi : (𝓡∂ 3).IsInteriorPoint z :=
    Manifold.HalfSpace.mem_interior_iff.2 (lt_of_le_of_ne z.2 (Ne.symm hz0))
  obtain ⟨Φ, hzΦ, hΦ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv_of_boundary
    hB.contMDiff (hB.bijective z) (Eventually.of_forall fun w hw =>
      hB.boundary w (Manifold.HalfSpace.mem_boundary_iff.1 hw))
  have : (𝓡∂ 3).IsInteriorPoint (B z) :=
    (IsLocalDiffeomorphAt.isInteriorPoint_iff (n := ∞) (by simp)
      (⟨Φ, hzΦ, hΦ⟩ : IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ B z)).1 hzi
  exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).1 this (hz ▸ hb)

/-- The differential of the reading at a point of the segment is injective, keeps the boundary
plane and does not turn the depth around. -/
theorem reading_spec (hB : IsBox B) {A T v : ℝ} (hL : IsLaneOn L A T) (hv : v ∈ Icc A T)
    (hx : L (point 0 0 v) ∈ range B) :
    ∃ D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      HasFDerivWithinAt (extended (reading B L)) D halfSet (axis v) ∧ Injective D ∧
      D (EuclideanSpace.single 1 1) 0 = 0 ∧ D (EuclideanSpace.single 2 1) 0 = 0 ∧
      0 < D (EuclideanSpace.single 0 1) 0 := by
  set x := point 0 0 v with hxdef
  have hxv : x.1 = axis v := val_point_axis v
  obtain hev := eventually_contMDiffAt_reading hB (hL.smooth v hv) hx
  have hF := contDiffWithinAt_extended hev.self_of_nhds.2
  rw [hxv] at hF
  set D := fderivWithin ℝ (extended (reading B L)) halfSet (axis v) with hDdef
  have hD : HasFDerivWithinAt (extended (reading B L)) D halfSet (axis v) :=
    (hF.differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hinj : Injective D := by
    have hR : HasMFDerivAt (𝓡∂ 3) (𝓡∂ 3) ((𝓡∂ 3).symm ∘ reading B L) x D :=
      hasMFDerivWithinAt_univ.1 (Manifold.HalfSpace.hasMFDerivWithinAt_symm_comp
        (hasMFDerivWithinAt_univ.2 (hasMFDerivAt_comp_val (hxv ▸ hD))) (reading_nonneg B L x)
        fun y _ => reading_nonneg B L y)
    have hLe : L =ᶠ[𝓝 x] B ∘ ((𝓡∂ 3).symm ∘ reading B L) :=
      hev.mono fun y hy => (box_reading y hy.1).symm
    have h := hL.bijective v hv
    rw [← hxdef, hLe.mfderiv_eq,
      (((hB.contMDiff _).mdifferentiableAt (by simp)).hasMFDerivAt.comp x hR).mfderiv] at h
    exact fun a b hab => h.1 (congrArg
      (fun c : EuclideanSpace ℝ (Fin 3) => mfderiv (𝓡∂ 3) (𝓡∂ 3) B _ c) hab)
  -- the depth vanishes near the point on the boundary plane
  have hplane : ∀ᶠ y in 𝓝[halfSet] axis v, y 0 = 0 → extended (reading B L) y 0 = 0 := by
    have hc : Tendsto (𝓡∂ 3).symm (𝓝[halfSet] axis v) (𝓝 x) := by
      have := ((𝓡∂ 3).continuous_symm.tendsto x.1).mono_left
        (nhdsWithin_le_nhds (s := halfSet) (a := x.1))
      rw [show (𝓡∂ 3).symm x.1 = x from (𝓡∂ 3).left_inv x, hxv] at this
      exact this
    filter_upwards [hc.eventually (hev.and (hL.boundary v hv)), self_mem_nhdsWithin]
      with y hy hy0 h0
    obtain ⟨⟨hy, -⟩, hyb⟩ := hy
    have hb := hyb (by
      rw [Manifold.HalfSpace.val_symm (mem_halfSet.1 hy0)]
      exact h0)
    exact reading_depth hB hy hb
  have hline : ∀ i : Fin 3, i ≠ 0 → D (EuclideanSpace.single i 1) 0 = 0 := by
    intro i hi
    set e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i 1
    have hl : HasDerivAt (fun t : ℝ => axis v + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add (axis v)
    have hmem : ∀ t : ℝ, axis v + t • e ∈ halfSet := fun t =>
      mem_halfSet.2 (by simp [axis, e, hi.symm])
    have h1 : HasDerivAt (fun t : ℝ => extended (reading B L) (axis v + t • e)) (D e) 0 := by
      have h := hD.comp_hasDerivWithinAt_of_eq (0 : ℝ) (hl.hasDerivWithinAt (s := univ))
        (fun t _ => hmem t) (by simp)
      rwa [hasDerivWithinAt_univ] at h
    have h2 : HasDerivAt (fun t : ℝ => extended (reading B L) (axis v + t • e) 0) (D e 0) 0 :=
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
        |>.comp_hasDerivAt 0 h1
    have h3 : (fun t : ℝ => extended (reading B L) (axis v + t • e) 0) =ᶠ[𝓝 0]
        fun _ => (0 : ℝ) := by
      have hc : Tendsto (fun t : ℝ => axis v + t • e) (𝓝 0) (𝓝[halfSet] axis v) :=
        tendsto_nhdsWithin_iff.2 ⟨by simpa using hl.continuousAt.tendsto, Eventually.of_forall hmem⟩
      exact (hc.eventually hplane).mono fun t ht => ht (by simp [axis, e, hi.symm])
    exact h2.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq h3)
  refine ⟨D, hD, hinj, hline 1 (by decide), hline 2 (by decide), ?_⟩
  set e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have hmem : ∀ t : ℝ, 0 ≤ t → axis v + t • e ∈ halfSet := fun t ht =>
    mem_halfSet.2 (by simpa [axis, e] using ht)
  have h0 : extended (reading B L) (axis v) 0 = 0 :=
    hplane.self_of_nhdsWithin (axis_mem v) (by simp [axis])
  have hnn : 0 ≤ D e 0 := by
    have hl : HasDerivWithinAt (fun t : ℝ => axis v + t • e) e (Ici 0) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const e).const_add (axis v)).hasDerivWithinAt
    have h1 := hD.comp_hasDerivWithinAt_of_eq (0 : ℝ) hl (fun t ht => hmem t ht)
      (by simp)
    have h2 : HasDerivWithinAt (fun t : ℝ => extended (reading B L) (axis v + t • e) 0) (D e 0)
        (Ici 0) 0 :=
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
        |>.comp_hasDerivWithinAt 0 h1
    have h3 := hasDerivWithinAt_iff_tendsto_slope.1 h2
    rw [show Ici (0 : ℝ) \ {0} = Ioi 0 by ext t; simp [lt_iff_le_and_ne, eq_comm]] at h3
    refine ge_of_tendsto h3 ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have ht0 : 0 < t := ht
    rw [slope_def_field]
    simp only [zero_smul, add_zero, h0, sub_zero]
    exact div_nonneg (reading_nonneg B L _) ht0.le
  refine lt_of_le_of_ne hnn fun he => ?_
  -- otherwise the image of the differential lies in the boundary plane
  obtain ⟨w, hw⟩ := D.toLinearMap.injective_iff_surjective.1 hinj e
  have hw0 : D w 0 = 0 := by
    have hsplit : w = w 0 • e + w 1 • EuclideanSpace.single 1 1 +
        w 2 • EuclideanSpace.single 2 1 := by
      ext i
      fin_cases i <;> simp [e]
    rw [hsplit]
    simp [← he, hline 1 (by decide), hline 2 (by decide)]
  have : (D w) 0 = 1 := by
    show (D.toLinearMap w) 0 = 1
    rw [hw]
    simp [e]
  linarith

end Sutured.GoodSurface
