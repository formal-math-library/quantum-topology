/-
Local models of a link diagram on a surface: arcs, crossings and ends exclude each other, they
depend only on the germ of the diagram, and all but finitely many points are points of arcs.
-/
import Canon.Skein.SurfaceDiagram
import Canon.Manifold.ModelChangeEuclidean
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The local models of a diagram on a surface

A link diagram on a surface is, near each of its points, an arc, a crossing of two arcs or the
end of an arc on the boundary (`Skein.SurfaceDiagram.IsArcAt`, `IsCrossingAt`, `IsEndAt`).  This
file proves the basic facts about these three local models of a subset `K` of the surface.

## Main results

* `isArcAt_iff`, `isCrossingAt_iff`, `isEndAt_iff`: each model, stated point by point in the
  chart.
* `isInteriorPoint_of_isSmoothChart`, `isBoundaryPoint_of_isEndAt`: arcs and crossings lie in
  the interior of the surface, ends on its boundary.
* `not_forall_cross_apply_one_eq_zero`: no diffeomorphism of the plane near the origin flattens
  the two coordinate axes into one.
* `not_isCrossingAt_of_isArcAt`, `not_isArcAt_of_isEndAt`, `not_isCrossingAt_of_isEndAt`: the
  three models exclude each other.
* `isArcAt_congr`, `isCrossingAt_congr`, `isEndAt_congr`: each model depends only on the germ of
  `K` at the point.
* `exists_isOpen_forall_isArcAt`: near a point with one of the three models, every other point
  of `K` is a point of an arc.
* `finite_setOf_isCrossingAt`, `finite_setOf_isEndAt`: a compact `K` with a local model at each
  point has finitely many crossings and finitely many ends.
-/

open scoped Manifold ContDiff Topology
open Set Filter

namespace Skein

namespace SurfaceDiagram

/-- Two sets with the same trace on `U` have the same points in `U`. -/
theorem mem_iff_of_inter_eq {X : Type*} {K K' U : Set X} (h : K ∩ U = K' ∩ U) {q : X} (hq : q ∈ U) :
    q ∈ K ↔ q ∈ K' := by
  have h1 : q ∈ K ∩ U ↔ q ∈ K' ∩ U := by rw [h]
  simpa [hq] using h1

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-! ### The local models, point by point -/

/-- A partial homeomorphism `e` carries the part of `K` in its source onto the part of `S` in its
target exactly when, on the source of `e`, a point lies in `K` iff its image lies in `S`. -/
theorem image_inter_source_eq_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X Y) (K : Set X) (S : Set Y) :
    e '' (K ∩ e.source) = S ∩ e.target ↔ ∀ q ∈ e.source, (q ∈ K ↔ e q ∈ S) := by
  rw [inter_comm K, inter_comm S]
  exact ⟨fun h q hq => (OpenPartialHomeomorph.IsImage.of_image_eq h hq).symm,
    fun h => OpenPartialHomeomorph.IsImage.image_eq fun q hq => (h q hq).symm⟩

/-- `K` is an arc near `p` iff some smooth plane chart centred at `p` sends the points of `K` in
its domain, and no others, into the first coordinate axis. -/
theorem isArcAt_iff {K : Set F} {p : F} :
    IsArcAt K p ↔ ∃ e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)),
      IsSmoothChart (𝓡 2) e ∧ p ∈ e.source ∧ e p = 0 ∧ ∀ q ∈ e.source, (q ∈ K ↔ e q 1 = 0) := by
  simp only [IsArcAt, image_inter_source_eq_iff, mem_ofPred_eq]

/-- `K` is a crossing near `p` with marked pair of corners `m` iff some smooth plane chart centred
at `p` sends the points of `K` in its domain, and no others, into the union of the two coordinate
axes, and `m` is the germ of the preimage of the open first and third quadrants. -/
theorem isCrossingAt_iff {K : Set F} {p : F} {m : Filter.Germ (𝓝 p) Prop} :
    IsCrossingAt K p m ↔ ∃ e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)),
      IsSmoothChart (𝓡 2) e ∧ p ∈ e.source ∧ e p = 0 ∧
        (∀ q ∈ e.source, (q ∈ K ↔ e q 0 = 0 ∨ e q 1 = 0)) ∧
        m = ((fun q => 0 < e q 0 * e q 1 : F → Prop) : Filter.Germ (𝓝 p) Prop) := by
  simp only [IsCrossingAt, image_inter_source_eq_iff, mem_ofPred_eq]

/-- `K` is the end of an arc near `p` iff some smooth half-plane chart centred at `p` sends the
points of `K` in its domain, and no others, into the ray on which the second coordinate
vanishes. -/
theorem isEndAt_iff {K : Set F} {p : F} :
    IsEndAt K p ↔ ∃ e : OpenPartialHomeomorph F (EuclideanHalfSpace 2),
      IsSmoothChart (𝓡∂ 2) e ∧ p ∈ e.source ∧ e p = 0 ∧
        ∀ q ∈ e.source, (q ∈ K ↔ (e q).1 1 = 0) := by
  simp only [IsEndAt, image_inter_source_eq_iff, mem_ofPred_eq]

/-- A point near which `K` is the end of an arc lies in `K`. -/
theorem IsEndAt.mem {K : Set F} {p : F} (h : IsEndAt K p) : p ∈ K := by
  obtain ⟨e, -, hp, hp0, hK⟩ := isEndAt_iff.1 h
  exact (hK p hp).2 (by rw [hp0]; rfl)

/-! ### Smooth local coordinates -/

section SmoothChart

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {e : OpenPartialHomeomorph F H'}

/-- Smooth local coordinates restrict to smooth local coordinates on a smaller open set. -/
theorem IsSmoothChart.restrOpen (he : IsSmoothChart J e) (U : Set F) (hU : IsOpen U) :
    IsSmoothChart J (e.restrOpen U hU) := by
  refine ⟨he.1.mono ?_, he.2.mono ?_⟩
  · rw [e.restrOpen_source]
    exact inter_subset_left
  · intro y hy
    have : y ∈ (e.toPartialEquiv.restr U).target := hy
    rw [PartialEquiv.restr_target] at this
    exact this.1

/-- Smooth local coordinates followed by a diffeomorphism between open subsets of the model
spaces are smooth local coordinates. -/
theorem IsSmoothChart.trans {E'' H'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    [TopologicalSpace H''] {J' : ModelWithCorners ℝ E'' H''} (he : IsSmoothChart J e)
    {φ : OpenPartialHomeomorph H' H''} (hφ : ContMDiffOn J J' ∞ φ φ.source)
    (hφ' : ContMDiffOn J' J ∞ φ.symm φ.target) : IsSmoothChart J' (e ≫ₕ φ) := by
  refine ⟨?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.coe_trans]
    exact hφ.comp' he.1
  · rw [OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.coe_trans_symm]
    exact he.2.comp' hφ'

/-- A system of smooth local coordinates is a local diffeomorphism at every point of its
domain. -/
theorem IsSmoothChart.isLocalDiffeomorphAt (he : IsSmoothChart J e) {p : F} (hp : p ∈ e.source) :
    IsLocalDiffeomorphAt (𝓡∂ 2) J ∞ e p :=
  ⟨{ toPartialEquiv := e.toPartialEquiv
     open_source := e.open_source
     open_target := e.open_target
     contMDiffOn_toFun := he.1
     contMDiffOn_invFun := he.2 }, hp, Set.eqOn_refl _ _⟩

end SmoothChart

/-- Smooth plane coordinates followed by a linear isomorphism of the plane are smooth plane
coordinates. -/
theorem IsSmoothChart.transLinear {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    (he : IsSmoothChart (𝓡 2) e)
    (L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    IsSmoothChart (𝓡 2) (e.transHomeomorph L.toHomeomorph) := by
  rw [OpenPartialHomeomorph.transHomeomorph_eq_trans]
  refine he.trans ?_ ?_
  · rw [contMDiffOn_iff_contDiffOn]
    exact L.contDiff.contDiffOn
  · rw [contMDiffOn_iff_contDiffOn]
    exact L.symm.contDiff.contDiffOn

/-! ### Interior points and boundary points -/

/-- A point in the domain of smooth local coordinates with values in the plane is an interior
point of the surface. -/
theorem isInteriorPoint_of_isSmoothChart {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    (he : IsSmoothChart (𝓡 2) e) {p : F} (hp : p ∈ e.source) : (𝓡∂ 2).IsInteriorPoint p :=
  ((he.isLocalDiffeomorphAt hp).isInteriorPoint_iff (by simp)).2
    BoundarylessManifold.isInteriorPoint

/-- The origin of the closed half-plane is a boundary point. -/
theorem isBoundaryPoint_zero : (𝓡∂ 2).IsBoundaryPoint (0 : EuclideanHalfSpace 2) := by
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace,
    extChartAt_self_apply]
  rfl

/-- A point at which a subset of the surface has the model of an end of an arc is a boundary
point of the surface. -/
theorem isBoundaryPoint_of_isEndAt {K : Set F} {p : F} (h : IsEndAt K p) :
    (𝓡∂ 2).IsBoundaryPoint p := by
  obtain ⟨e, he, hp, hp0, -⟩ := h
  rw [(he.isLocalDiffeomorphAt hp).isBoundaryPoint_iff (by simp), hp0]
  exact isBoundaryPoint_zero

/-- A point at which a subset of the surface has the model of an arc is an interior point of the
surface. -/
theorem isInteriorPoint_of_isArcAt {K : Set F} {p : F} (h : IsArcAt K p) :
    (𝓡∂ 2).IsInteriorPoint p := by
  obtain ⟨e, he, hp, -⟩ := h
  exact isInteriorPoint_of_isSmoothChart he hp

/-- A point at which a subset of the surface has the model of a crossing is an interior point of
the surface. -/
theorem isInteriorPoint_of_isCrossingAt {K : Set F} {p : F} {m : Filter.Germ (𝓝 p) Prop}
    (h : IsCrossingAt K p m) : (𝓡∂ 2).IsInteriorPoint p := by
  obtain ⟨e, he, hp, -⟩ := h
  exact isInteriorPoint_of_isSmoothChart he hp

/-- The end of an arc is not a point of an arc. -/
theorem not_isArcAt_of_isEndAt {K : Set F} {p : F} (h : IsEndAt K p) : ¬ IsArcAt K p := fun h' =>
  ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p).1 (isInteriorPoint_of_isArcAt h')
    (isBoundaryPoint_of_isEndAt h)

/-- The end of an arc is not a crossing. -/
theorem not_isCrossingAt_of_isEndAt {K : Set F} {p : F} (h : IsEndAt K p)
    (m : Filter.Germ (𝓝 p) Prop) : ¬ IsCrossingAt K p m := fun h' =>
  ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p).1 (isInteriorPoint_of_isCrossingAt h')
    (isBoundaryPoint_of_isEndAt h)

/-! ### An arc is not a crossing -/

/-- No diffeomorphism between open subsets of the plane that fixes the origin carries the
union of the two coordinate axes into the first coordinate axis: its derivative at the origin
would send both basis vectors into a line. -/
theorem not_forall_cross_apply_one_eq_zero
    (ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
    (hψ : ContDiffOn ℝ ∞ ψ ψ.source) (hψ' : ContDiffOn ℝ ∞ ψ.symm ψ.target)
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ ψ.source) (hψ0 : ψ 0 = 0) :
    ¬ ∀ x ∈ ψ.source, (x 0 = 0 ∨ x 1 = 0) → ψ x 1 = 0 := by
  intro hcross
  have h0t : (0 : EuclideanSpace ℝ (Fin 2)) ∈ ψ.target := hψ0 ▸ ψ.map_source h0
  have hsymm0 : ψ.symm 0 = 0 := by
    have := ψ.left_inv h0
    rwa [hψ0] at this
  -- the derivatives at the origin
  have hd : HasFDerivAt ψ (fderiv ℝ ψ 0) 0 :=
    ((hψ.contDiffAt (ψ.open_source.mem_nhds h0)).differentiableAt (by simp)).hasFDerivAt
  have hd' : HasFDerivAt ψ.symm (fderiv ℝ ψ.symm 0) 0 :=
    ((hψ'.contDiffAt (ψ.open_target.mem_nhds h0t)).differentiableAt (by simp)).hasFDerivAt
  -- the derivative of `ψ` at the origin has a right inverse
  have hcomp : HasFDerivAt (ψ ∘ ψ.symm) ((fderiv ℝ ψ 0).comp (fderiv ℝ ψ.symm 0)) 0 := by
    refine HasFDerivAt.comp (0 : EuclideanSpace ℝ (Fin 2)) ?_ hd'
    rw [hsymm0]
    exact hd
  have hid : HasFDerivAt (ψ ∘ ψ.symm) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) 0 := by
    refine (hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin 2))).congr_of_eventuallyEq ?_
    filter_upwards [ψ.open_target.mem_nhds h0t] with y hy
    exact ψ.right_inv hy
  have hDD' : (fderiv ℝ ψ 0).comp (fderiv ℝ ψ.symm 0) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := hcomp.unique hid
  -- the derivative sends the vectors of both axes into the first axis
  have haxis : ∀ v : EuclideanSpace ℝ (Fin 2), (v 0 = 0 ∨ v 1 = 0) → fderiv ℝ ψ 0 v 1 = 0 := by
    intro v hv
    have hline : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa using HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) v
    have hg : HasDerivAt (fun t : ℝ => ψ (t • v)) (fderiv ℝ ψ 0 v) 0 := by
      have hd0 : HasFDerivAt ψ (fderiv ℝ ψ 0) ((0 : ℝ) • v) := by
        rw [zero_smul]
        exact hd
      exact hd0.comp_hasDerivAt (0 : ℝ) hline
    have hg1 : HasDerivAt (fun t : ℝ => ψ (t • v) 1) (fderiv ℝ ψ 0 v 1) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hg
    have hzero : (fun t : ℝ => ψ (t • v) 1) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
      have hmem : ∀ᶠ t : ℝ in 𝓝 0, t • v ∈ ψ.source := by
        refine hline.continuousAt.eventually ?_
        show ∀ᶠ y in 𝓝 ((0 : ℝ) • v), y ∈ ψ.source
        rw [zero_smul]
        exact ψ.open_source.mem_nhds h0
      filter_upwards [hmem] with t ht
      refine hcross _ ht ?_
      rcases hv with hv | hv
      · left
        simp [hv]
      · right
        simp [hv]
    exact hg1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hzero)
  -- so the derivative takes its values in the first axis, and is not surjective
  have hall : ∀ v : EuclideanSpace ℝ (Fin 2), fderiv ℝ ψ 0 v 1 = 0 := by
    intro v
    have hv : v = EuclideanSpace.single 0 (v 0) + EuclideanSpace.single 1 (v 1) := by
      ext i
      fin_cases i <;> simp
    rw [hv, map_add, PiLp.add_apply, haxis _ (Or.inr (by simp)), haxis _ (Or.inl (by simp)),
      add_zero]
  have h1 := hall (fderiv ℝ ψ.symm 0 (EuclideanSpace.single 1 (1 : ℝ)))
  have h2 : fderiv ℝ ψ 0 (fderiv ℝ ψ.symm 0 (EuclideanSpace.single 1 (1 : ℝ))) =
      EuclideanSpace.single 1 (1 : ℝ) :=
    congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) =>
      L (EuclideanSpace.single 1 (1 : ℝ))) hDD'
  rw [h2] at h1
  simp at h1

/-- The change of coordinates between two smooth plane charts is smooth. -/
theorem IsSmoothChart.contDiffOn_symm_trans
    {e₁ e₂ : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (he₁ : IsSmoothChart (𝓡 2) e₁)
    (he₂ : IsSmoothChart (𝓡 2) e₂) :
    ContDiffOn ℝ ∞ (e₁.symm ≫ₕ e₂) (e₁.symm ≫ₕ e₂).source := by
  rw [← contMDiffOn_iff_contDiffOn, OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.coe_trans]
  exact he₂.1.comp' he₁.2

/-- A point near which `K` is an arc is not a crossing of `K`. -/
theorem not_isCrossingAt_of_isArcAt {K : Set F} {p : F} (h : IsArcAt K p)
    (m : Filter.Germ (𝓝 p) Prop) : ¬ IsCrossingAt K p m := by
  intro h'
  obtain ⟨e₁, he₁, hp₁, hp₁0, hK₁⟩ := isArcAt_iff.1 h
  obtain ⟨e₂, he₂, hp₂, hp₂0, hK₂, -⟩ := isCrossingAt_iff.1 h'
  have hsymm : (e₂.symm ≫ₕ e₁).symm = e₁.symm ≫ₕ e₂ := by
    rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
  have hp2 : e₂.symm 0 = p := by rw [← hp₂0, e₂.left_inv hp₂]
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ (e₂.symm ≫ₕ e₁).source := by
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨?_, ?_⟩
    · rw [← hp₂0]
      exact e₂.map_source hp₂
    · rw [mem_preimage, hp2]
      exact hp₁
  refine not_forall_cross_apply_one_eq_zero (e₂.symm ≫ₕ e₁) (he₂.contDiffOn_symm_trans he₁) ?_ h0
    ?_ ?_
  · have := he₁.contDiffOn_symm_trans he₂
    rw [← hsymm] at this
    exact this
  · rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, hp2, hp₁0]
  · intro x hx hx'
    rw [OpenPartialHomeomorph.trans_source] at hx
    have hx2 : e₂.symm x ∈ e₂.source := e₂.map_target hx.1
    have hxK : e₂.symm x ∈ K := by
      rw [hK₂ _ hx2, e₂.right_inv hx.1]
      exact hx'
    exact (hK₁ _ hx.2).1 hxK

/-! ### The local models depend only on the germ of the set -/

/-- Being an arc near `p` depends only on the germ of the set at `p`. -/
theorem isArcAt_congr {K K' U : Set F} (hU : IsOpen U) {p : F} (hp : p ∈ U)
    (h : K ∩ U = K' ∩ U) : IsArcAt K p ↔ IsArcAt K' p := by
  have key : ∀ {K K' : Set F}, K ∩ U = K' ∩ U → IsArcAt K p → IsArcAt K' p := by
    intro K K' h hK
    obtain ⟨e, he, hpe, hp0, hKe⟩ := isArcAt_iff.1 hK
    refine isArcAt_iff.2 ⟨e.restrOpen U hU, he.restrOpen U hU, ⟨hpe, hp⟩, hp0, fun q hq => ?_⟩
    rw [e.restrOpen_source] at hq
    rw [← mem_iff_of_inter_eq h hq.2]
    exact hKe q hq.1
  exact ⟨key h, key h.symm⟩

/-- Being a crossing near `p` with a given marked pair of corners depends only on the germ of the
set at `p`. -/
theorem isCrossingAt_congr {K K' U : Set F} (hU : IsOpen U) {p : F} (hp : p ∈ U)
    (h : K ∩ U = K' ∩ U) (m : Filter.Germ (𝓝 p) Prop) :
    IsCrossingAt K p m ↔ IsCrossingAt K' p m := by
  have key : ∀ {K K' : Set F}, K ∩ U = K' ∩ U → IsCrossingAt K p m → IsCrossingAt K' p m := by
    intro K K' h hK
    obtain ⟨e, he, hpe, hp0, hKe, hm⟩ := isCrossingAt_iff.1 hK
    refine isCrossingAt_iff.2
      ⟨e.restrOpen U hU, he.restrOpen U hU, ⟨hpe, hp⟩, hp0, fun q hq => ?_, hm⟩
    rw [e.restrOpen_source] at hq
    rw [← mem_iff_of_inter_eq h hq.2]
    exact hKe q hq.1
  exact ⟨key h, key h.symm⟩

/-- Being the end of an arc near `p` depends only on the germ of the set at `p`. -/
theorem isEndAt_congr {K K' U : Set F} (hU : IsOpen U) {p : F} (hp : p ∈ U)
    (h : K ∩ U = K' ∩ U) : IsEndAt K p ↔ IsEndAt K' p := by
  have key : ∀ {K K' : Set F}, K ∩ U = K' ∩ U → IsEndAt K p → IsEndAt K' p := by
    intro K K' h hK
    obtain ⟨e, he, hpe, hp0, hKe⟩ := isEndAt_iff.1 hK
    refine isEndAt_iff.2 ⟨e.restrOpen U hU, he.restrOpen U hU, ⟨hpe, hp⟩, hp0, fun q hq => ?_⟩
    rw [e.restrOpen_source] at hq
    rw [← mem_iff_of_inter_eq h hq.2]
    exact hKe q hq.1
  exact ⟨key h, key h.symm⟩

/-! ### The points near a given point of a diagram are arc points -/

/-- In smooth plane coordinates in which `K` is the first coordinate axis, `K` is an arc near
each of its points: translate the coordinates. -/
theorem isArcAt_of_isSmoothChart {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    (he : IsSmoothChart (𝓡 2) e) {K : Set F} (hK : ∀ q ∈ e.source, (q ∈ K ↔ e q 1 = 0)) {q : F}
    (hq : q ∈ e.source) (hqK : q ∈ K) : IsArcAt K q := by
  have hτ : ContMDiffOn (𝓡 2) (𝓡 2) ∞ (Homeomorph.addRight (-(e q))).toOpenPartialHomeomorph
      (Homeomorph.addRight (-(e q))).toOpenPartialHomeomorph.source := by
    rw [contMDiffOn_iff_contDiffOn]
    exact (contDiff_id.add contDiff_const).contDiffOn
  have hτ' : ContMDiffOn (𝓡 2) (𝓡 2) ∞
      (Homeomorph.addRight (-(e q))).toOpenPartialHomeomorph.symm
      (Homeomorph.addRight (-(e q))).toOpenPartialHomeomorph.target := by
    rw [contMDiffOn_iff_contDiffOn]
    exact (contDiff_id.add contDiff_const).contDiffOn
  refine isArcAt_iff.2 ⟨e ≫ₕ (Homeomorph.addRight (-(e q))).toOpenPartialHomeomorph,
    he.trans hτ hτ', ?_, ?_, fun q' hq' => ?_⟩
  · simp [hq]
  · simp
  · have hq'' : q' ∈ e.source := by simpa using hq'
    rw [hK q' hq'']
    simp [(hK q hq).1 hqK]

/-- In smooth plane coordinates in which `K` is the union of the two coordinate axes, `K` is an
arc near each of its points other than the centre: near a point of one axis away from the other,
`K` is that axis. -/
theorem isArcAt_of_isSmoothChart_cross {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    (he : IsSmoothChart (𝓡 2) e) {K : Set F}
    (hK : ∀ q ∈ e.source, (q ∈ K ↔ e q 0 = 0 ∨ e q 1 = 0)) {q : F} (hq : q ∈ e.source)
    (hqK : q ∈ K) (hq0 : e q ≠ 0) : IsArcAt K q := by
  have hq' := (hK q hq).1 hqK
  by_cases h1 : e q 1 = 0
  · have h0 : e q 0 ≠ 0 := by
      intro h0
      apply hq0
      ext i
      fin_cases i
      · exact h0
      · exact h1
    have hU : IsOpen (e.source ∩ e ⁻¹' {x | x 0 ≠ 0}) :=
      e.isOpen_inter_preimage (isOpen_ne_fun (by fun_prop) continuous_const)
    refine isArcAt_of_isSmoothChart (he.restrOpen _ hU) (fun q' hq' => ?_) ⟨hq, hq, h0⟩ hqK
    rw [e.restrOpen_source] at hq'
    rw [hK q' hq'.1]
    exact ⟨fun h => h.resolve_left hq'.2.2, Or.inr⟩
  · have h0 : e q 0 = 0 := hq'.resolve_right h1
    have hU : IsOpen (e.source ∩ e ⁻¹' {x | x 1 ≠ 0}) :=
      e.isOpen_inter_preimage (isOpen_ne_fun (by fun_prop) continuous_const)
    have hσ : ContMDiffOn (𝓡 2) (𝓡 2) ∞
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
          (Equiv.swap (0 : Fin 2) 1)).toHomeomorph.toOpenPartialHomeomorph
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
          (Equiv.swap (0 : Fin 2) 1)).toHomeomorph.toOpenPartialHomeomorph.source := by
      rw [contMDiffOn_iff_contDiffOn]
      exact (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
        (Equiv.swap (0 : Fin 2) 1)).contDiff.contDiffOn
    have hσ' : ContMDiffOn (𝓡 2) (𝓡 2) ∞
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
          (Equiv.swap (0 : Fin 2) 1)).toHomeomorph.toOpenPartialHomeomorph.symm
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
          (Equiv.swap (0 : Fin 2) 1)).toHomeomorph.toOpenPartialHomeomorph.target := by
      rw [contMDiffOn_iff_contDiffOn]
      exact (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
        (Equiv.swap (0 : Fin 2) 1)).symm.contDiff.contDiffOn
    refine isArcAt_of_isSmoothChart ((he.restrOpen _ hU).trans hσ hσ') (fun q' hq' => ?_) ?_ hqK
    · have hq'' : q' ∈ e.source ∧ e q' 1 ≠ 0 := by simpa using hq'
      rw [hK q' hq''.1]
      have hσ1 : ((e.restrOpen _ hU) ≫ₕ (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
          (Equiv.swap (0 : Fin 2) 1)).toHomeomorph.toOpenPartialHomeomorph) q' 1 = e q' 0 := by
        simp [LinearIsometryEquiv.piLpCongrLeft_apply]
      rw [hσ1]
      exact ⟨fun h => h.resolve_right hq''.2, Or.inl⟩
    · simp [hq, h1]

/-- In smooth half-plane coordinates in which `K` is the ray on which the second coordinate
vanishes, `K` is an arc near each of its points other than the centre: such a point lies in the
open half-plane. -/
theorem isArcAt_of_isSmoothChart_ray {e : OpenPartialHomeomorph F (EuclideanHalfSpace 2)}
    (he : IsSmoothChart (𝓡∂ 2) e) {K : Set F} (hK : ∀ q ∈ e.source, (q ∈ K ↔ (e q).1 1 = 0))
    {q : F} (hq : q ∈ e.source) (hqK : q ∈ K) (hq0 : e q ≠ 0) : IsArcAt K q := by
  have h1 : (e q).1 1 = 0 := (hK q hq).1 hqK
  have h0 : 0 < (e q).1 0 := by
    refine lt_of_le_of_ne (e q).2 fun h0 => hq0 ?_
    apply Subtype.ext
    ext i
    fin_cases i
    · exact h0.symm
    · exact h1
  refine isArcAt_of_isSmoothChart (he.trans (Manifold.contMDiffOn_halfSpaceInterior 2 ∞)
    (Manifold.contMDiffOn_halfSpaceInterior_symm 2 ∞)) (fun q' hq' => ?_) ⟨hq, h0⟩ hqK
  exact hK q' hq'.1

/-- Near a point at which `K` has one of the three local models, every other point of `K` is a
point of an arc. -/
theorem exists_isOpen_forall_isArcAt {K : Set F} {p : F}
    (h : IsArcAt K p ∨ (∃ m, IsCrossingAt K p m) ∨ IsEndAt K p) :
    ∃ U : Set F, IsOpen U ∧ p ∈ U ∧ ∀ q ∈ U, q ∈ K → q ≠ p → IsArcAt K q := by
  rcases h with h | ⟨m, h⟩ | h
  · obtain ⟨e, he, hp, -, hK⟩ := isArcAt_iff.1 h
    exact ⟨e.source, e.open_source, hp, fun q hq hqK _ => isArcAt_of_isSmoothChart he hK hq hqK⟩
  · obtain ⟨e, he, hp, hp0, hK, -⟩ := isCrossingAt_iff.1 h
    exact ⟨e.source, e.open_source, hp, fun q hq hqK hqp =>
      isArcAt_of_isSmoothChart_cross he hK hq hqK fun h0 =>
        hqp (e.injOn hq hp (h0.trans hp0.symm))⟩
  · obtain ⟨e, he, hp, hp0, hK⟩ := isEndAt_iff.1 h
    exact ⟨e.source, e.open_source, hp, fun q hq hqK hqp =>
      isArcAt_of_isSmoothChart_ray he hK hq hqK fun h0 =>
        hqp (e.injOn hq hp (h0.trans hp0.symm))⟩

/-- A compact set which has one of the three local models at each of its points has only
finitely many points that are not points of an arc. -/
theorem finite_setOf_not_isArcAt {K : Set F} (hK : IsCompact K)
    (h : ∀ p ∈ K, IsArcAt K p ∨ (∃ m, IsCrossingAt K p m) ∨ IsEndAt K p) :
    {p | p ∈ K ∧ ¬ IsArcAt K p}.Finite := by
  choose! U hUo hpU hU using fun p (hp : p ∈ K) => exists_isOpen_forall_isArcAt (h p hp)
  obtain ⟨t, htK, ht⟩ := hK.elim_nhds_subcover U fun p hp => (hUo p hp).mem_nhds (hpU p hp)
  refine t.finite_toSet.subset fun q hq => ?_
  obtain ⟨x, hx, hqx⟩ := mem_iUnion₂.1 (ht hq.1)
  by_contra hqt
  exact hq.2 (hU x (htK x hx) q hqx hq.1 fun hqx' => hqt (hqx' ▸ hx))

/-- A compact set which has one of the three local models at each of its points has only
finitely many crossings. -/
theorem finite_setOf_isCrossingAt {K : Set F} (hK : IsCompact K)
    (h : ∀ p ∈ K, IsArcAt K p ∨ (∃ m, IsCrossingAt K p m) ∨ IsEndAt K p) :
    {p | ∃ m, IsCrossingAt K p m}.Finite :=
  (finite_setOf_not_isArcAt hK h).subset fun p ⟨m, hm⟩ => by
    obtain ⟨e, -, hp, hp0, hKe, -⟩ := isCrossingAt_iff.1 hm
    exact ⟨(hKe p hp).2 (by simp [hp0]), fun ha => not_isCrossingAt_of_isArcAt ha m hm⟩

/-- A compact set which has one of the three local models at each of its points has only
finitely many ends. -/
theorem finite_setOf_isEndAt {K : Set F} (hK : IsCompact K)
    (h : ∀ p ∈ K, IsArcAt K p ∨ (∃ m, IsCrossingAt K p m) ∨ IsEndAt K p) :
    {p | IsEndAt K p}.Finite :=
  (finite_setOf_not_isArcAt hK h).subset fun _ hp => ⟨hp.mem, not_isArcAt_of_isEndAt hp⟩

end SurfaceDiagram

end Skein
