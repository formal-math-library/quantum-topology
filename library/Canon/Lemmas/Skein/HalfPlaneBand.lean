/-
Band systems with a single rectangle, and bands in the thickened closed half-plane.
-/
import Canon.Skein.BoundaryTangle
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Order.IntermediateValue

/-!
# Bands in the thickened closed half-plane

The closed half-plane `EuclideanHalfSpace 2` is the simplest surface with boundary.  This file
reduces the conditions of `Skein.IsBandSystem` for a rectangle in the thickened half-plane
`EuclideanHalfSpace 2 × ℝ` to statements about three real functions, the two coordinates of the
point of the half-plane and the height, and studies two rectangles: a semicircular band and a
half-twisted band.

## Main definitions and results

* `Skein.HalfPlaneBand.isBandSystem_single`, `Skein.HalfPlaneBand.isBandSystem_elim0_right`: band
  systems consisting of one rectangle, respectively of closed bands only.
* `Skein.HalfPlaneBand.pt a b`: the point of the closed half-plane with coordinates
  `(max a 0, b)`.
* `Skein.HalfPlaneBand.band x y z`: the map `q ↦ (pt (x q) (y q), z q)`.
* `Skein.HalfPlaneBand.contMDiffOn_band`, `Skein.HalfPlaneBand.injective_mfderivWithin_band`,
  `Skein.HalfPlaneBand.band_mem_boundary_iff`, `Skein.HalfPlaneBand.band_eq_iff`: smoothness,
  injectivity of the differential, boundary points and equality of points of such a map, in terms
  of the functions `x`, `y`, `z`.
* `Skein.HalfPlaneBand.arcBand lam ζ`: the semicircular band of scale `lam` with height function
  `ζ`, joining the points `(0, -lam)` and `(0, lam)` of the boundary line;
  `Skein.HalfPlaneBand.isBandSystem_arcBand`: it is an embedded rectangle meeting the boundary in
  its two ends.
* `Skein.HalfPlaneBand.markedEnds`, `Skein.HalfPlaneBand.markedEnds_eq_of_deformation`: the
  points of a finite set `B` under the boundary points of a system of bands do not change under a
  deformation each of whose ends keeps exactly one point over `B`.
* `Skein.HalfPlaneBand.exists_not_injective_mfderivWithin_of_codirected_ends`: a smooth map of
  the rectangle to the closed half-plane which sends both ends into the boundary line, in the
  same direction, is not an immersion.
* `Skein.HalfPlaneBand.twistBand`: the half-twisted band;
  `Skein.HalfPlaneBand.isBandSystem_twistBand`: it is an embedded rectangle meeting the boundary
  in its two ends; `Skein.HalfPlaneBand.exists_not_injective_of_ends_twistBand`: no smooth
  rectangle with the same ends projects to the half-plane by an immersion.
-/

open scoped Manifold ContDiff
open Set

namespace Skein.HalfPlaneBand

section BandSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The first coordinate of a point of the rectangle lies in `[0, 1]`. -/
theorem bandRect_fst {p : ℝ × ℝ} (hp : p ∈ bandRect) : p.1 ∈ Icc (0 : ℝ) 1 := hp.1

/-- The second coordinate of a point of the rectangle lies between `-1` and `1`. -/
theorem bandRect_snd {p : ℝ × ℝ} (hp : p ∈ bandRect) : -1 ≤ p.2 ∧ p.2 ≤ 1 :=
  ⟨by have := hp.2.1; linarith, hp.2.2⟩

/-- For `t` in `[0, 1]` the point `(t, 1/2)` lies in the rectangle. -/
theorem mk_half_mem_bandRect {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (t, (1 / 2 : ℝ)) ∈ bandRect :=
  ⟨ht, by norm_num, by norm_num⟩

/-- For `t` in `[0, 1]` the point `(t, 1)` lies in the rectangle. -/
theorem mk_one_mem_bandRect {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (t, (1 : ℝ)) ∈ bandRect :=
  ⟨ht, by norm_num, by norm_num⟩

/-- Derivatives within the rectangle are unique at each of its points. -/
theorem uniqueMDiffOn_bandRect : UniqueMDiffOn 𝓘(ℝ, ℝ × ℝ) bandRect :=
  ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))).uniqueMDiffOn

/-- The empty family is a family of bands. -/
theorem isBandFamily_elim0 : IsBandFamily J (Fin.elim0 : Fin 0 → ℝ × ℝ → M) :=
  ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

omit [TopologicalSpace M] in
/-- The empty family of bands sweeps out the empty set. -/
theorem bandSet_elim0 : bandSet (Fin.elim0 : Fin 0 → ℝ × ℝ → M) = ∅ := by
  ext x
  simp only [bandSet, mem_ofPred_eq, mem_empty_iff_false, iff_false]
  rintro ⟨i, -⟩
  exact i.elim0

omit [TopologicalSpace M] in
/-- The empty family of rectangles sweeps out the empty set. -/
theorem arcBandSet_elim0 : arcBandSet (Fin.elim0 : Fin 0 → ℝ × ℝ → M) = ∅ := by
  ext x
  simp only [arcBandSet, mem_iUnion, mem_empty_iff_false, iff_false]
  rintro ⟨i, -⟩
  exact i.elim0

omit [TopologicalSpace M] in
/-- A single rectangle `g` sweeps out the image of the rectangle `[0, 1] × [-1, 1]` under `g`. -/
theorem arcBandSet_single (g : ℝ × ℝ → M) : arcBandSet (fun _ : Fin 1 => g) = g '' bandRect := by
  ext x
  simp [arcBandSet]

omit [TopologicalSpace M] in
/-- The system made of no closed band and of the single rectangle `g` sweeps out the image of the
rectangle `[0, 1] × [-1, 1]` under `g`. -/
theorem bandSystemSet_single (g : ℝ × ℝ → M) :
    bandSystemSet (Fin.elim0 : Fin 0 → ℝ × ℝ → M) (fun _ : Fin 1 => g) = g '' bandRect := by
  rw [bandSystemSet, bandSet_elim0, arcBandSet_single, empty_union]

omit [TopologicalSpace M] in
/-- A system without rectangles sweeps out the set of its closed bands. -/
theorem bandSystemSet_elim0_right {n : ℕ} (c : Fin n → ℝ × ℝ → M) :
    bandSystemSet c (Fin.elim0 : Fin 0 → ℝ × ℝ → M) = bandSet c := by
  rw [bandSystemSet, arcBandSet_elim0, union_empty]

/-- A family of closed bands alone is a band system. -/
theorem isBandSystem_elim0_right {n : ℕ} {c : Fin n → ℝ × ℝ → M} (hc : IsBandFamily J c) :
    IsBandSystem J c (Fin.elim0 : Fin 0 → ℝ × ℝ → M) :=
  ⟨hc, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, by
    rw [arcBandSet_elim0]; exact disjoint_empty _⟩

/-- A single embedded rectangle is a band system. -/
theorem isBandSystem_single {g : ℝ × ℝ → M} (hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ g bandRect)
    (hder : ∀ p ∈ bandRect, Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) J g bandRect p))
    (hinj : InjOn g bandRect) (hbd : ∀ p ∈ bandRect, (g p ∈ J.boundary M ↔ p.1 = 0 ∨ p.1 = 1)) :
    IsBandSystem J (Fin.elim0 : Fin 0 → ℝ × ℝ → M) (fun _ : Fin 1 => g) :=
  ⟨isBandFamily_elim0, fun _ => hsm, fun _ => hder,
    fun j j' p hp p' hp' h => ⟨Subsingleton.elim _ _, hinj hp hp' h⟩, fun _ => hbd, by
    rw [bandSet_elim0]; exact empty_disjoint _⟩

/-- A band system does not change when it is kept constant in time: this is a smooth
deformation. -/
theorem isSmoothBandDeformation_const {n m : ℕ} {c : Fin n → ℝ × ℝ → M} {a : Fin m → ℝ × ℝ → M}
    (hc : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ (c i))
    (ha : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ (a j) bandRect) :
    IsSmoothBandDeformation J (fun _ : ℝ => c) (fun _ : ℝ => a) :=
  ⟨fun i => (hc i).comp contDiff_snd.contMDiff,
    fun j => (ha j).comp contDiff_snd.contMDiff.contMDiffOn fun _ hp => hp.2⟩

/-- Running a smooth deformation of band systems backwards gives a smooth deformation. -/
theorem isSmoothBandDeformation_reverse {n m : ℕ} {c : ℝ → Fin n → ℝ × ℝ → M}
    {a : ℝ → Fin m → ℝ × ℝ → M} (h : IsSmoothBandDeformation J c a) :
    IsSmoothBandDeformation J (fun u => c (1 - u)) (fun u => a (1 - u)) := by
  have hrev : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (fun p : ℝ × ℝ × ℝ => ((1 : ℝ) - p.1, p.2)) :=
    ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd).contMDiff
  exact ⟨fun i => (h.1 i).comp hrev,
    fun j => (h.2 j).comp hrev.contMDiffOn fun _ hp => ⟨mem_univ _, hp.2⟩⟩

/-- The points of a family of closed bands are interior points. -/
theorem bandSet_subset_interior {n : ℕ} {c : Fin n → ℝ × ℝ → M} (hc : IsBandFamily J c) :
    bandSet c ⊆ J.interior M := by
  rintro x ⟨i, s, t, ht, rfl⟩
  exact hc.2.2.2.2 i s t ht

omit [TopologicalSpace M] in
/-- A point of a rectangle lies in the set swept out by the band system. -/
theorem arc_mem_bandSystemSet {n m : ℕ} (c : Fin n → ℝ × ℝ → M) (a : Fin m → ℝ × ℝ → M)
    (j : Fin m) {p : ℝ × ℝ} (hp : p ∈ bandRect) : a j p ∈ bandSystemSet c a :=
  Or.inr (mem_iUnion.2 ⟨j, p, hp, rfl⟩)

omit [TopologicalSpace M] in
/-- The set swept out by a band system is empty exactly when there is no band. -/
theorem bandSystemSet_eq_empty_iff {n m : ℕ} (c : Fin n → ℝ × ℝ → M) (a : Fin m → ℝ × ℝ → M) :
    bandSystemSet c a = ∅ ↔ n = 0 ∧ m = 0 := by
  constructor
  · intro h
    constructor
    · by_contra hn
      have hx : c ⟨0, Nat.pos_of_ne_zero hn⟩ (0, 0) ∈ bandSystemSet c a :=
        Or.inl ⟨_, 0, 0, by simp, rfl⟩
      rw [h] at hx
      exact hx
    · by_contra hm
      have hx := arc_mem_bandSystemSet c a ⟨0, Nat.pos_of_ne_zero hm⟩
        (mk_half_mem_bandRect (t := 0) (by simp))
      rw [h] at hx
      exact hx
  · rintro ⟨rfl, rfl⟩
    ext x
    simp only [bandSystemSet, bandSet, arcBandSet, mem_union, mem_ofPred_eq, mem_iUnion,
      mem_empty_iff_false, iff_false]
    rintro (⟨i, -⟩ | ⟨j, -⟩)
    · exact i.elim0
    · exact j.elim0

/-- A band system whose set contains a boundary point has at least one rectangle. -/
theorem pos_of_mem_boundary {n m : ℕ} {c : Fin n → ℝ × ℝ → M} {a : Fin m → ℝ × ℝ → M}
    (hc : IsBandFamily J c) {q : M} (hq : q ∈ bandSystemSet c a) (hb : q ∈ J.boundary M) :
    0 < m := by
  rcases hq with hq | hq
  · exact absurd hb ((J.isInteriorPoint_iff_not_isBoundaryPoint q).1
      (bandSet_subset_interior hc hq))
  · obtain ⟨j, -⟩ := mem_iUnion.1 hq
    exact j.pos

end BandSystem

section Thickened

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- In a band system of a thickened surface lying at one height, no rectangle has both its ends
over the same point of the surface. -/
theorem false_of_ends_over_point {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ}
    {a : Fin m → ℝ × ℝ → F × ℝ} (hsys : IsBandSystem (I.prod 𝓘(ℝ, ℝ)) c a) {b : F}
    (j : Fin m) (hend : ∀ t ∈ ({0, 1} : Set ℝ), ∃ p, p ∈ bandRect ∧ p.1 = t ∧ (a j p).1 = b)
    {h0 : ℝ} (hflat : ∀ q ∈ bandSystemSet c a, q.2 = h0) : False := by
  obtain ⟨p0, hp0, hp0t, hp0b⟩ := hend 0 (by simp)
  obtain ⟨p1, hp1, hp1t, hp1b⟩ := hend 1 (by simp)
  have e : a j p0 = a j p1 :=
    Prod.ext (hp0b.trans hp1b.symm)
      ((hflat _ (arc_mem_bandSystemSet c a j hp0)).trans
        (hflat _ (arc_mem_bandSystemSet c a j hp1)).symm)
  have h := (hsys.2.2.2.1 j j p0 hp0 p1 hp1 e).2
  rw [h, hp1t] at hp0t
  exact one_ne_zero hp0t

end Thickened

section HalfPlane

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- A map into the closed half-plane is smooth within a set exactly when its underlying map into
the plane is. -/
theorem contMDiffWithinAt_halfSpace_iff {n : WithTop ℕ∞} {f : E' → EuclideanHalfSpace 2}
    {T : Set E'} {p : E'} :
    ContMDiffWithinAt 𝓘(ℝ, E') (𝓡∂ 2) n f T p ↔
      ContDiffWithinAt ℝ n (fun q => (f q).val) T p := by
  rw [contMDiffWithinAt_iff]
  simp only [extChartAt_self_eq, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, Function.comp_id, modelWithCornersEuclideanHalfSpace_toFun,
    preimage_id, modelWithCornersSelf_coe, range_id, inter_univ, id]
  constructor
  · intro h
    exact h.2
  · intro h
    refine ⟨?_, h⟩
    exact Topology.IsEmbedding.subtypeVal.continuousWithinAt_iff.2 h.continuousWithinAt

/-- A map into the closed half-plane has the manifold derivative `f'` within a set exactly when its
underlying map into the plane has the derivative `f'` within that set. -/
theorem hasMFDerivWithinAt_halfSpace_iff {f : E' → EuclideanHalfSpace 2} {T : Set E'} {p : E'}
    {f' : E' →L[ℝ] EuclideanSpace ℝ (Fin 2)} :
    HasMFDerivWithinAt 𝓘(ℝ, E') (𝓡∂ 2) f T p f' ↔
      HasFDerivWithinAt (fun q => (f q).val) f' T p := by
  unfold HasMFDerivWithinAt
  simp only [writtenInExtChartAt, extChartAt_self_eq, extChartAt_model_space_eq_id,
    PartialEquiv.refl_symm, PartialEquiv.refl_coe, Function.comp_id,
    modelWithCornersEuclideanHalfSpace_toFun, preimage_id, modelWithCornersSelf_coe, range_id,
    inter_univ, id]
  constructor
  · intro h
    exact h.2
  · intro h
    refine ⟨?_, h⟩
    exact Topology.IsEmbedding.subtypeVal.continuousWithinAt_iff.2 h.continuousWithinAt

/-- The point of the closed half-plane with coordinates `(max a 0, b)`. -/
noncomputable def pt (a b : ℝ) : EuclideanHalfSpace 2 :=
  (𝓡∂ 2).symm !₂[a, b]

/-- The underlying point of the plane of `pt a b` is `(max a 0, b)`. -/
theorem pt_val (a b : ℝ) : (pt a b).val = !₂[max a 0, b] := by
  rw [pt, modelWithCornersEuclideanHalfSpace_symm_apply]
  ext i
  fin_cases i <;> simp

/-- The first coordinate of `pt a b` is `max a 0`. -/
theorem pt_val_zero (a b : ℝ) : (pt a b).val 0 = max a 0 := by
  rw [pt_val]; rfl

/-- The second coordinate of `pt a b` is `b`. -/
theorem pt_val_one (a b : ℝ) : (pt a b).val 1 = b := by
  rw [pt_val]; rfl

/-- Two points `pt a b` and `pt a' b'` are equal exactly when `max a 0 = max a' 0` and `b = b'`. -/
theorem pt_eq_iff {a b a' b' : ℝ} : pt a b = pt a' b' ↔ max a 0 = max a' 0 ∧ b = b' := by
  constructor
  · intro h
    exact ⟨by rw [← pt_val_zero a b, h, pt_val_zero], by rw [← pt_val_one a b, h, pt_val_one]⟩
  · rintro ⟨h1, h2⟩
    apply EuclideanHalfSpace.ext
    rw [pt_val, pt_val, h1, h2]

/-- The point `pt a b` lies on the boundary line of the closed half-plane exactly when `a ≤ 0`. -/
theorem pt_mem_boundary_iff {a b : ℝ} :
    pt a b ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ↔ a ≤ 0 := by
  rw [ModelWithCorners.boundary, mem_ofPred_eq, ModelWithCorners.isBoundaryPoint_iff,
    extChartAt_self_apply, frontier_range_modelWithCornersEuclideanHalfSpace, mem_ofPred_eq,
    modelWithCornersEuclideanHalfSpace_toFun, pt_val_zero]
  constructor
  · intro h
    exact le_of_max_le_left h.ge
  · intro h
    rw [max_eq_right h]

/-- The continuous linear map into the plane with components `x'` and `y'`. -/
noncomputable def planeMap (x' y' : E' →L[ℝ] ℝ) : E' →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![x', y'])

/-- The first component of `planeMap x' y'` is `x'`. -/
theorem planeMap_apply_zero (x' y' : E' →L[ℝ] ℝ) (v : E') : planeMap x' y' v 0 = x' v := rfl

/-- The second component of `planeMap x' y'` is `y'`. -/
theorem planeMap_apply_one (x' y' : E' →L[ℝ] ℝ) (v : E') : planeMap x' y' v 1 = y' v := rfl

/-- The map `planeMap x' y'` is injective when `x'` and `y'` have no common nonzero zero. -/
theorem injective_planeMap {x' y' : E' →L[ℝ] ℝ} (hinj : ∀ v, x' v = 0 → y' v = 0 → v = 0) :
    Function.Injective (planeMap x' y') := by
  intro v w hvw
  have h : planeMap x' y' (v - w) = 0 := by rw [map_sub, hvw, sub_self]
  have h1 : x' (v - w) = 0 := by rw [← planeMap_apply_zero x' y', h]; rfl
  have h2 : y' (v - w) = 0 := by rw [← planeMap_apply_one x' y', h]; rfl
  exact sub_eq_zero.1 (hinj _ h1 h2)

/-- The map with components `planeMap x' y'` and `z'` is injective when `x'`, `y'` and `z'` have no
common nonzero zero. -/
theorem injective_planeMap_prod {x' y' z' : E' →L[ℝ] ℝ}
    (hinj : ∀ v, x' v = 0 → y' v = 0 → z' v = 0 → v = 0) :
    Function.Injective ((planeMap x' y').prod z') := by
  intro v w hvw
  have e : (planeMap x' y').prod z' (v - w) = 0 := by rw [map_sub, hvw, sub_self]
  have e1 : planeMap x' y' (v - w) = 0 := congrArg Prod.fst e
  have e2 : z' (v - w) = 0 := congrArg Prod.snd e
  have h1 : x' (v - w) = 0 := by rw [← planeMap_apply_zero x' y', e1]; rfl
  have h2 : y' (v - w) = 0 := by rw [← planeMap_apply_one x' y', e1]; rfl
  exact sub_eq_zero.1 (hinj _ h1 h2 e2)

section Smooth

variable {x y z : E' → ℝ} {T : Set E'} {n : WithTop ℕ∞}

/-- The map `q ↦ pt (x q) (y q)` into the closed half-plane is as smooth on a set as `x` and `y`
are, when `x` is nonnegative there. -/
theorem contMDiffOn_pt (hx : ContDiffOn ℝ n x T) (hy : ContDiffOn ℝ n y T)
    (h0 : ∀ q ∈ T, 0 ≤ x q) :
    ContMDiffOn 𝓘(ℝ, E') (𝓡∂ 2) n (fun q => pt (x q) (y q)) T := by
  intro p hp
  rw [contMDiffWithinAt_halfSpace_iff]
  have h : ContDiffWithinAt ℝ n (fun q => (!₂[x q, y q] : EuclideanSpace ℝ (Fin 2))) T p := by
    rw [contDiffWithinAt_euclidean]
    intro i
    fin_cases i
    · exact hx p hp
    · exact hy p hp
  refine h.congr (fun q hq => ?_) ?_
  · rw [pt_val, max_eq_left (h0 q hq)]
  · rw [pt_val, max_eq_left (h0 p hp)]

/-- Within a set on which `x` is nonnegative, the map `q ↦ pt (x q) (y q)` has the manifold
derivative `planeMap x' y'`, where `x'` and `y'` are the derivatives of `x` and `y`. -/
theorem hasMFDerivWithinAt_pt {p : E'} (hp : p ∈ T) {x' y' : E' →L[ℝ] ℝ}
    (hx : HasFDerivWithinAt x x' T p) (hy : HasFDerivWithinAt y y' T p)
    (h0 : ∀ q ∈ T, 0 ≤ x q) :
    HasMFDerivWithinAt 𝓘(ℝ, E') (𝓡∂ 2) (fun q => pt (x q) (y q)) T p
      (planeMap (E' := E') x' y') := by
  rw [hasMFDerivWithinAt_halfSpace_iff]
  have h : HasFDerivWithinAt (fun q => (!₂[x q, y q] : EuclideanSpace ℝ (Fin 2)))
      (planeMap x' y') T p := by
    rw [hasFDerivWithinAt_euclidean]
    intro i
    fin_cases i
    · exact hx
    · exact hy
  refine h.congr (fun q hq => ?_) ?_
  · rw [pt_val, max_eq_left (h0 q hq)]
  · rw [pt_val, max_eq_left (h0 p hp)]

/-- The band in the thickened closed half-plane with coordinate functions `x`, `y` and height
`z`. -/
noncomputable def band (x y z : E' → ℝ) (q : E') : EuclideanHalfSpace 2 × ℝ :=
  (pt (x q) (y q), z q)

/-- The band with coordinate functions `x`, `y` and height `z` is as smooth on a set as the three
functions are, when `x` is nonnegative there. -/
theorem contMDiffOn_band (hx : ContDiffOn ℝ n x T) (hy : ContDiffOn ℝ n y T)
    (hz : ContDiffOn ℝ n z T) (h0 : ∀ q ∈ T, 0 ≤ x q) :
    ContMDiffOn 𝓘(ℝ, E') ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) n (band x y z) T :=
  (contMDiffOn_pt hx hy h0).prodMk hz.contMDiffOn

/-- Within a set on which `x` is nonnegative, the manifold derivative of `q ↦ pt (x q) (y q)` is
injective when the derivatives of `x` and `y` have no common nonzero zero. -/
theorem injective_mfderivWithin_pt {p : E'} (hp : p ∈ T) (hT : UniqueMDiffWithinAt 𝓘(ℝ, E') T p)
    {x' y' : E' →L[ℝ] ℝ} (hx : HasFDerivWithinAt x x' T p) (hy : HasFDerivWithinAt y y' T p)
    (h0 : ∀ q ∈ T, 0 ≤ x q) (hinj : ∀ v, x' v = 0 → y' v = 0 → v = 0) :
    Function.Injective (mfderivWithin 𝓘(ℝ, E') (𝓡∂ 2) (fun q => pt (x q) (y q)) T p) := by
  rw [(hasMFDerivWithinAt_pt hp hx hy h0).mfderivWithin hT]
  exact injective_planeMap (E' := E') hinj

/-- Within a set on which `x` is nonnegative, the manifold derivative of the band with coordinate
functions `x`, `y` and height `z` is injective when the derivatives of the three functions have
no common nonzero zero. -/
theorem injective_mfderivWithin_band {p : E'} (hp : p ∈ T)
    (hT : UniqueMDiffWithinAt 𝓘(ℝ, E') T p) {x' y' z' : E' →L[ℝ] ℝ}
    (hx : HasFDerivWithinAt x x' T p) (hy : HasFDerivWithinAt y y' T p)
    (hz : HasFDerivWithinAt z z' T p) (h0 : ∀ q ∈ T, 0 ≤ x q)
    (hinj : ∀ v, x' v = 0 → y' v = 0 → z' v = 0 → v = 0) :
    Function.Injective
      (mfderivWithin 𝓘(ℝ, E') ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (band x y z) T p) := by
  have h := (hasMFDerivWithinAt_pt hp hx hy h0).prodMk hz.hasMFDerivWithinAt
  have h' : mfderivWithin 𝓘(ℝ, E') ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (band x y z) T p = _ :=
    h.mfderivWithin hT
  rw [h']
  exact injective_planeMap_prod (E' := E') hinj

omit [NormedAddCommGroup E'] [NormedSpace ℝ E'] in
/-- A point of a band lies on the boundary of the thickened closed half-plane exactly when its first
coordinate function is not positive there. -/
theorem band_mem_boundary_iff {q : E'} :
    band x y z q ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (EuclideanHalfSpace 2 × ℝ) ↔ x q ≤ 0 := by
  rw [ModelWithCorners.boundary_of_boundaryless_right]
  exact ⟨fun h => pt_mem_boundary_iff.1 h.1, fun h => ⟨pt_mem_boundary_iff.2 h, mem_univ _⟩⟩

omit [NormedAddCommGroup E'] [NormedSpace ℝ E'] in
/-- Where the first coordinate function is nonnegative, two points of a band are equal exactly when
the two coordinate functions and the height agree. -/
theorem band_eq_iff {q q' : E'} (hq : 0 ≤ x q) (hq' : 0 ≤ x q') :
    band x y z q = band x y z q' ↔ x q = x q' ∧ y q = y q' ∧ z q = z q' := by
  rw [band, band, Prod.mk.injEq, pt_eq_iff, max_eq_left hq, max_eq_left hq', and_assoc]

end Smooth

end HalfPlane

/-! ### The semicircular band -/

section Semicircle

/-- The derivative of a product `a(t) b(s)` of a function of the first variable and a function
of the second variable. -/
theorem hasFDerivAt_mul_fst_snd {a b : ℝ → ℝ} {a' b' : ℝ} {p : ℝ × ℝ}
    (ha : HasDerivAt a a' p.1) (hb : HasDerivAt b b' p.2) :
    HasFDerivAt (fun q : ℝ × ℝ => a q.1 * b q.2)
      ((a' * b p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (a p.1 * b') • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => a q.1) (a' • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    ha.comp_hasFDerivAt p hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => b q.2) (b' • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    hb.comp_hasFDerivAt p hasFDerivAt_snd
  refine (h1.mul h2).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  ring

/-- The polar radius of the point of parameter `s` across the semicircular band of scale `1`:
it grows from `5 / 8` at `s = -1` to `9 / 8` at `s = 1` and is `1` at `s = 1 / 2`. -/
noncomputable def rho (s : ℝ) : ℝ := 7 / 8 + s / 4

/-- The polar radius `rho s` is positive for `-1 ≤ s`. -/
theorem rho_pos {s : ℝ} (hs : -1 ≤ s) : 0 < rho s := by
  unfold rho; linarith

/-- The derivative of `rho` is `1/4`. -/
theorem hasDerivAt_rho (s : ℝ) : HasDerivAt rho (1 / 4) s := by
  unfold rho
  simpa using ((hasDerivAt_id s).div_const 4).const_add (7 / 8)

/-- The first coordinate of the semicircular band of scale `lam`. -/
noncomputable def arcX (lam : ℝ) (p : ℝ × ℝ) : ℝ := lam * Real.sin (Real.pi * p.1) * rho p.2

/-- The second coordinate of the semicircular band of scale `lam`. -/
noncomputable def arcY (lam : ℝ) (p : ℝ × ℝ) : ℝ := -(lam * Real.cos (Real.pi * p.1)) * rho p.2

/-- The derivative of `lam sin (π t)` is `lam π cos (π t)`. -/
theorem hasDerivAt_sin_pi (lam t : ℝ) :
    HasDerivAt (fun t => lam * Real.sin (Real.pi * t))
      (lam * (Real.pi * Real.cos (Real.pi * t))) t := by
  have h := ((hasDerivAt_id t).const_mul Real.pi)
  have h2 := (Real.hasDerivAt_sin (Real.pi * t)).comp t h
  simpa [mul_comm] using h2.const_mul lam

/-- The derivative of `-lam cos (π t)` is `lam π sin (π t)`. -/
theorem hasDerivAt_neg_cos_pi (lam t : ℝ) :
    HasDerivAt (fun t => -(lam * Real.cos (Real.pi * t)))
      (lam * (Real.pi * Real.sin (Real.pi * t))) t := by
  have h := ((hasDerivAt_id t).const_mul Real.pi)
  have h2 := (Real.hasDerivAt_cos (Real.pi * t)).comp t h
  have h3 := (h2.const_mul lam).neg
  refine h3.congr_deriv ?_
  ring

/-- The derivative of the first coordinate of the semicircular band. -/
noncomputable def arcX' (lam : ℝ) (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  (lam * (Real.pi * Real.cos (Real.pi * p.1)) * rho p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (lam * Real.sin (Real.pi * p.1) * (1 / 4)) • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- The derivative of the second coordinate of the semicircular band. -/
noncomputable def arcY' (lam : ℝ) (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  (lam * (Real.pi * Real.sin (Real.pi * p.1)) * rho p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (-(lam * Real.cos (Real.pi * p.1)) * (1 / 4)) • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- The first coordinate of the semicircular band has the derivative `arcX'`. -/
theorem hasFDerivAt_arcX (lam : ℝ) (p : ℝ × ℝ) : HasFDerivAt (arcX lam) (arcX' lam p) p :=
  hasFDerivAt_mul_fst_snd (hasDerivAt_sin_pi lam p.1) (hasDerivAt_rho p.2)

/-- The second coordinate of the semicircular band has the derivative `arcY'`. -/
theorem hasFDerivAt_arcY (lam : ℝ) (p : ℝ × ℝ) : HasFDerivAt (arcY lam) (arcY' lam p) p :=
  hasFDerivAt_mul_fst_snd (hasDerivAt_neg_cos_pi lam p.1) (hasDerivAt_rho p.2)

/-- The projection of the semicircular band of a nonzero scale to the half-plane is an immersion
wherever the polar radius does not vanish: only the zero vector is killed by the derivatives of
both coordinates. -/
theorem arc_deriv_injective {lam : ℝ} (hlam : lam ≠ 0) {p : ℝ × ℝ} (hp : rho p.2 ≠ 0)
    (v : ℝ × ℝ) (h1 : arcX' lam p v = 0) (h2 : arcY' lam p v = 0) : v = 0 := by
  simp only [arcX', arcY', add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul] at h1 h2
  have hsc := Real.sin_sq_add_cos_sq (Real.pi * p.1)
  have e1 : lam * Real.pi * rho p.2 * v.1 = 0 := by
    linear_combination Real.cos (Real.pi * p.1) * h1 + Real.sin (Real.pi * p.1) * h2 +
      -(lam * Real.pi * rho p.2 * v.1) * hsc
  have e2 : lam * (1 / 4) * v.2 = 0 := by
    linear_combination Real.sin (Real.pi * p.1) * h1 - Real.cos (Real.pi * p.1) * h2 +
      -(lam * (1 / 4) * v.2) * hsc
  have hv1 : v.1 = 0 := by
    have : lam * Real.pi * rho p.2 ≠ 0 := mul_ne_zero (mul_ne_zero hlam Real.pi_ne_zero) hp
    exact (mul_eq_zero.1 e1).resolve_left this
  have hv2 : v.2 = 0 := by
    have : lam * (1 / 4) ≠ 0 := mul_ne_zero hlam (by norm_num)
    exact (mul_eq_zero.1 e2).resolve_left this
  exact Prod.ext hv1 hv2

/-- The first coordinate of the semicircular band is smooth. -/
theorem contDiff_arcX (lam : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (arcX lam) := by
  unfold arcX rho
  fun_prop

/-- The second coordinate of the semicircular band is smooth. -/
theorem contDiff_arcY (lam : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (arcY lam) := by
  unfold arcY rho
  fun_prop

/-- For `t` in `[0, 1]` the number `sin (π t)` is nonnegative. -/
theorem sin_pi_mul_nonneg {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ Real.sin (Real.pi * t) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le ht.1)
    (by nlinarith [Real.pi_pos, ht.2])

/-- For `t` in `[0, 1]` the number `sin (π t)` vanishes exactly when `t = 0` or `t = 1`. -/
theorem sin_pi_mul_eq_zero_iff {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Real.sin (Real.pi * t) = 0 ↔ t = 0 ∨ t = 1 := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    have h0 : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm hne.1)
    have h1 : t < 1 := lt_of_le_of_ne ht.2 hne.2
    have := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h0)
      (by nlinarith [Real.pi_pos])
    linarith
  · rintro (rfl | rfl) <;> simp

/-- The first coordinate of the semicircular band of a nonnegative scale is nonnegative for
`t` in `[0, 1]` and `-1 ≤ s`. -/
theorem arcX_nonneg {lam : ℝ} (hlam : 0 ≤ lam) {p : ℝ × ℝ} (h1 : p.1 ∈ Icc (0 : ℝ) 1)
    (h2 : -1 ≤ p.2) : 0 ≤ arcX lam p :=
  mul_nonneg (mul_nonneg hlam (sin_pi_mul_nonneg h1)) (rho_pos h2).le

/-- For `t` in `[0, 1]` and `-1 ≤ s` the first coordinate of the semicircular band of a nonzero
scale vanishes exactly at the two ends `t = 0` and `t = 1`. -/
theorem arcX_eq_zero_iff {lam : ℝ} (hlam : lam ≠ 0) {p : ℝ × ℝ} (h1 : p.1 ∈ Icc (0 : ℝ) 1)
    (h2 : -1 ≤ p.2) : arcX lam p = 0 ↔ p.1 = 0 ∨ p.1 = 1 := by
  rw [arcX, mul_eq_zero, mul_eq_zero, sin_pi_mul_eq_zero_iff h1]
  have := (rho_pos h2).ne'
  tauto

/-- For `t` in `[0, 1]` and `-1 ≤ s` the projection of the semicircular band of a nonzero scale to
the half-plane is injective. -/
theorem arc_injective {lam : ℝ} (hlam : lam ≠ 0) {p q : ℝ × ℝ} (hp1 : p.1 ∈ Icc (0 : ℝ) 1)
    (hp2 : -1 ≤ p.2) (hq1 : q.1 ∈ Icc (0 : ℝ) 1) (hq2 : -1 ≤ q.2)
    (hx : arcX lam p = arcX lam q) (hy : arcY lam p = arcY lam q) : p = q := by
  have hr := rho_pos hp2
  have hr' := rho_pos hq2
  simp only [arcX, arcY] at hx hy
  have hx' : Real.sin (Real.pi * p.1) * rho p.2 = Real.sin (Real.pi * q.1) * rho q.2 := by
    have := mul_left_cancel₀ hlam (by linear_combination hx :
      lam * (Real.sin (Real.pi * p.1) * rho p.2) = lam * (Real.sin (Real.pi * q.1) * rho q.2))
    exact this
  have hy' : Real.cos (Real.pi * p.1) * rho p.2 = Real.cos (Real.pi * q.1) * rho q.2 := by
    have := mul_left_cancel₀ hlam (by linear_combination -hy :
      lam * (Real.cos (Real.pi * p.1) * rho p.2) = lam * (Real.cos (Real.pi * q.1) * rho q.2))
    exact this
  have hsq : rho p.2 ^ 2 = rho q.2 ^ 2 := by
    have e1 := Real.sin_sq_add_cos_sq (Real.pi * p.1)
    have e2 := Real.sin_sq_add_cos_sq (Real.pi * q.1)
    have : (Real.sin (Real.pi * p.1) * rho p.2) ^ 2 + (Real.cos (Real.pi * p.1) * rho p.2) ^ 2 =
        (Real.sin (Real.pi * q.1) * rho q.2) ^ 2 + (Real.cos (Real.pi * q.1) * rho q.2) ^ 2 := by
      rw [hx', hy']
    nlinarith [this, e1, e2]
  have hrr : rho p.2 = rho q.2 := by
    nlinarith [hsq, hr, hr']
  have hs : p.2 = q.2 := by
    unfold rho at hrr; linarith
  have hcos : Real.cos (Real.pi * p.1) = Real.cos (Real.pi * q.1) := by
    rw [hrr] at hy'
    exact mul_right_cancel₀ hr'.ne' hy'
  have ht : Real.pi * p.1 = Real.pi * q.1 := by
    apply Real.injOn_cos _ _ hcos
    · exact ⟨mul_nonneg Real.pi_pos.le hp1.1, by nlinarith [Real.pi_pos, hp1.2]⟩
    · exact ⟨mul_nonneg Real.pi_pos.le hq1.1, by nlinarith [Real.pi_pos, hq1.2]⟩
  exact Prod.ext (mul_left_cancel₀ Real.pi_ne_zero ht) hs

/-- The semicircular band of scale `lam` with height function `ζ` in the thickened closed
half-plane: the point of parameter `(t, s)` lies over the point of the half-plane with polar
radius `lam * rho s` and polar angle `π * t - π / 2`, at height `ζ (t, s)`. -/
noncomputable def arcBand (lam : ℝ) (ζ : ℝ × ℝ → ℝ) : ℝ × ℝ → EuclideanHalfSpace 2 × ℝ :=
  band (arcX lam) (arcY lam) ζ

/-- The height of the semicircular band with height function `ζ` is `ζ`. -/
theorem arcBand_snd (lam : ℝ) (ζ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : (arcBand lam ζ p).2 = ζ p := rfl

/-- The point of the half-plane under a point of the semicircular band has the coordinates `arcX`
and `arcY`. -/
theorem arcBand_fst (lam : ℝ) (ζ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (arcBand lam ζ p).1 = pt (arcX lam p) (arcY lam p) := rfl

/-- The end `t = 0` of the semicircular band of scale `lam` lies over the points `(0, -lam rho s)`
of the boundary line. -/
theorem arcBand_zero_fst (lam : ℝ) (ζ : ℝ × ℝ → ℝ) (s : ℝ) :
    (arcBand lam ζ (0, s)).1 = pt 0 (-(lam * rho s)) := by
  rw [arcBand_fst, arcX, arcY]
  simp

/-- The end `t = 1` of the semicircular band of scale `lam` lies over the points `(0, lam rho s)` of
the boundary line. -/
theorem arcBand_one_fst (lam : ℝ) (ζ : ℝ × ℝ → ℝ) (s : ℝ) :
    (arcBand lam ζ (1, s)).1 = pt 0 (lam * rho s) := by
  rw [arcBand_fst, arcX, arcY]
  simp

/-- The first coordinate of the semicircular band of a positive scale is nonnegative on the
rectangle. -/
theorem arcX_nonneg_of_mem {lam : ℝ} (hlam : 0 < lam) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    0 ≤ arcX lam p :=
  arcX_nonneg hlam.le (bandRect_fst hp) (bandRect_snd hp).1

/-- The semicircular band is smooth on the rectangle. -/
theorem contMDiffOn_arcBand {lam : ℝ} (hlam : 0 < lam) {ζ : ℝ × ℝ → ℝ}
    (hζ : ContDiffOn ℝ ∞ ζ bandRect) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (arcBand lam ζ) bandRect :=
  contMDiffOn_band (contDiff_arcX lam).contDiffOn (contDiff_arcY lam).contDiffOn hζ
    fun _ hq => arcX_nonneg_of_mem hlam hq

/-- The semicircular band is an embedded rectangle meeting the boundary in its two ends. -/
theorem isBandSystem_arcBand {lam : ℝ} (hlam : 0 < lam) {ζ : ℝ × ℝ → ℝ}
    (hζ : ContDiffOn ℝ ∞ ζ bandRect) :
    IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ)
      (fun _ : Fin 1 => arcBand lam ζ) := by
  refine isBandSystem_single (contMDiffOn_arcBand hlam hζ) (fun p hp => ?_) (fun p hp q hq h => ?_)
    (fun p hp => ?_)
  · exact injective_mfderivWithin_band hp (uniqueMDiffOn_bandRect p hp)
      (hasFDerivAt_arcX lam p).hasFDerivWithinAt (hasFDerivAt_arcY lam p).hasFDerivWithinAt
      ((hζ.differentiableOn (by simp) p hp).hasFDerivWithinAt)
      (fun _ hq => arcX_nonneg_of_mem hlam hq)
      (fun v h1 h2 _ => arc_deriv_injective hlam.ne' (rho_pos (bandRect_snd hp).1).ne' v h1 h2)
  · obtain ⟨h1, h2, -⟩ := (band_eq_iff (arcX_nonneg_of_mem hlam hp)
      (arcX_nonneg_of_mem hlam hq)).1 h
    exact arc_injective hlam.ne' (bandRect_fst hp) (bandRect_snd hp).1 (bandRect_fst hq)
      (bandRect_snd hq).1 h1 h2
  · rw [arcBand, band_mem_boundary_iff, ← arcX_eq_zero_iff hlam.ne' (bandRect_fst hp)
      (bandRect_snd hp).1]
    exact ⟨fun h => le_antisymm h (arcX_nonneg_of_mem hlam hp), fun h => h.le⟩

/-- The value of `rho` at `1/2` is `1`. -/
theorem rho_half : rho (1 / 2) = 1 := by
  unfold rho; norm_num

/-- The value of `rho` at `1` is `9/8`. -/
theorem rho_one : rho 1 = 9 / 8 := by
  unfold rho; norm_num

/-- The polar radius `rho s` is `1` exactly for `s = 1/2`. -/
theorem rho_eq_one_iff {s : ℝ} : rho s = 1 ↔ s = 1 / 2 := by
  unfold rho
  constructor <;> intro h <;> linarith

/-- The polar radius `rho s` is at most `9/8` for `s ≤ 1`. -/
theorem rho_le {s : ℝ} (hs : s ≤ 1) : rho s ≤ 9 / 8 := by
  unfold rho; linarith

/-- The polar radius `rho s` is at least `5/8` for `-1 ≤ s`. -/
theorem rho_ge {s : ℝ} (hs : -1 ≤ s) : 5 / 8 ≤ rho s := by
  unfold rho; linarith

/-- Two points `pt 0 b` and `pt 0 b'` of the boundary line are equal exactly when `b = b'`. -/
theorem pt_zero_eq_iff {b b' : ℝ} : pt 0 b = pt 0 b' ↔ b = b' := by
  rw [pt_eq_iff]
  simp

/-- Each end of the semicircular band of scale `lam` has exactly one point over a set `B` of
points of the half-plane, when `B` contains the two points at distance `lam` from the origin on
the boundary line and no other point under the two ends. -/
theorem existsUnique_arcBand_end {lam : ℝ} (ζ : ℝ × ℝ → ℝ) {B : Set (EuclideanHalfSpace 2)}
    (h0 : pt 0 (-lam) ∈ B) (h1 : pt 0 lam ∈ B)
    (hB : ∀ s : ℝ, -1 ≤ s → s ≤ 1 →
      pt 0 (-(lam * rho s)) ∈ B ∨ pt 0 (lam * rho s) ∈ B → s = 1 / 2)
    {t : ℝ} (ht : t ∈ ({0, 1} : Set ℝ)) :
    ∃! p, p ∈ bandRect ∧ p.1 = t ∧ (arcBand lam ζ p).1 ∈ B := by
  have ht' : t ∈ Icc (0 : ℝ) 1 := by
    rcases ht with rfl | rfl <;> norm_num
  refine ⟨(t, 1 / 2), ⟨mk_half_mem_bandRect ht', rfl, ?_⟩, ?_⟩
  · rcases ht with rfl | rfl
    · rw [arcBand_zero_fst, rho_half, mul_one]
      exact h0
    · rw [arcBand_one_fst, rho_half, mul_one]
      exact h1
  · rintro ⟨t', s⟩ ⟨hq, rfl, hqB⟩
    have hs := bandRect_snd hq
    have : s = 1 / 2 := by
      rcases ht with h | h
      · have h' : t' = 0 := h
        subst h'
        rw [arcBand_zero_fst] at hqB
        exact hB s hs.1 hs.2 (Or.inl hqB)
      · have h' : t' = 1 := h
        subst h'
        rw [arcBand_one_fst] at hqB
        exact hB s hs.1 hs.2 (Or.inr hqB)
    rw [this]

/-- The two marked points `(0, -1)` and `(0, 1)` on the boundary line of the half-plane. -/
noncomputable def markedPair : Set (EuclideanHalfSpace 2) :=
  {pt 0 (-1), pt 0 1}

/-- Each end of the semicircular band of scale `1` has exactly one point over the marked
points `(0, -1)` and `(0, 1)`. -/
theorem existsUnique_arcBand_end_markedPair (ζ : ℝ × ℝ → ℝ) {t : ℝ} (ht : t ∈ ({0, 1} : Set ℝ)) :
    ∃! p, p ∈ bandRect ∧ p.1 = t ∧ (arcBand 1 ζ p).1 ∈ markedPair := by
  refine existsUnique_arcBand_end ζ (Or.inl rfl) (Or.inr rfl) (fun s hs _ h => ?_) ht
  have hr := rho_pos hs
  simp only [markedPair, one_mul, mem_insert_iff, mem_singleton_iff, pt_zero_eq_iff] at h
  rcases h with (h | h) | (h | h)
  · exact rho_eq_one_iff.1 (by linarith)
  · linarith
  · linarith
  · exact rho_eq_one_iff.1 h

/-- The semicircular band can be deformed, with its ends fixed, into a rectangle whose projection
to the half-plane is an immersion: the constant deformation does it. -/
theorem exists_flat_deformation_arcBand {lam : ℝ} (hlam : 0 < lam) {ζ : ℝ × ℝ → ℝ}
    (hζ : ContDiffOn ℝ ∞ ζ bandRect) :
    ∃ G : ℝ → Fin 1 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ,
      IsSmoothBandDeformation ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (fun _ => (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ)) G ∧
      (∀ u ∈ Icc (0 : ℝ) 1, IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ) (G u)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → G u 0 p = arcBand lam ζ p) ∧
      (∀ p ∈ bandRect, G 0 0 p = arcBand lam ζ p) ∧
      ∀ p ∈ bandRect, Function.Injective
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => (G 1 0 q).1) bandRect p) := by
  refine ⟨fun _ _ => arcBand lam ζ,
    isSmoothBandDeformation_const (fun i => i.elim0) (fun _ => contMDiffOn_arcBand hlam hζ),
    fun _ _ => isBandSystem_arcBand hlam hζ, fun _ _ _ _ _ => rfl, fun _ _ => rfl, fun p hp => ?_⟩
  exact injective_mfderivWithin_pt hp (uniqueMDiffOn_bandRect p hp)
    (hasFDerivAt_arcX lam p).hasFDerivWithinAt (hasFDerivAt_arcY lam p).hasFDerivWithinAt
    (fun _ hq => arcX_nonneg_of_mem hlam hq)
    (fun v h1 h2 => arc_deriv_injective hlam.ne' (rho_pos (bandRect_snd hp).1).ne' v h1 h2)

/-- A family of semicircular bands whose scale and height function depend smoothly on a
parameter is a smooth deformation. -/
theorem isSmoothBandDeformation_arcBand {Λ : ℝ → ℝ} (hΛ : ContDiff ℝ ∞ Λ) (hpos : ∀ u, 0 < Λ u)
    {Z : ℝ × ℝ × ℝ → ℝ} (hZ : ContDiffOn ℝ ∞ Z (univ ×ˢ bandRect)) :
    IsSmoothBandDeformation ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (fun _ => (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ))
      (fun u (_ : Fin 1) => arcBand (Λ u) fun q => Z (u, q)) := by
  refine ⟨fun i => i.elim0, fun _ => ?_⟩
  have hX : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => arcX (Λ p.1) p.2) := by
    unfold arcX rho
    fun_prop
  have hY : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => arcY (Λ p.1) p.2) := by
    unfold arcY rho
    fun_prop
  exact contMDiffOn_band hX.contDiffOn hY.contDiffOn hZ
    fun p hp => arcX_nonneg_of_mem (hpos p.1) hp.2

end Semicircle

/-! ### Marked points under the ends of a band system -/

section MarkedEnds

variable {F : Type*} [TopologicalSpace F]

/-- Let `B` be a finite set of closed points, and let `φ (u, p)` depend continuously on the
parameter `u` and the point `p` of the rectangle.  If for every `u ∈ [0, 1]` exactly one point
of the end `p.1 = t` of the rectangle is sent into `B`, then the point of `B` so obtained does
not depend on `u`: if the end lies over `b ∈ B` for one parameter, it does so for all. -/
theorem exists_end_over_of_deformation [T1Space F] {B : Set F} (hB : B.Finite)
    {φ : ℝ × ℝ × ℝ → F} {t : ℝ} (hφ : ContinuousOn φ (univ ×ˢ bandRect))
    (hex : ∀ u ∈ Icc (0 : ℝ) 1, ∃! p, p ∈ bandRect ∧ p.1 = t ∧ φ (u, p) ∈ B)
    {b : F} (hb : b ∈ B) {u₀ : ℝ} (hu₀ : u₀ ∈ Icc (0 : ℝ) 1)
    (h₀ : ∃ p ∈ bandRect, p.1 = t ∧ φ (u₀, p) = b) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ∃ p ∈ bandRect, p.1 = t ∧ φ (u, p) = b := by
  -- the parameters at which the end lies over `b'` form a closed set
  have hrect : IsCompact bandRect := isCompact_Icc.prod isCompact_Icc
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ (bandRect ∩ {p : ℝ × ℝ | p.1 = t})) :=
    isCompact_Icc.prod (hrect.inter_right (isClosed_eq continuous_fst continuous_const))
  have hKsub : Icc (0 : ℝ) 1 ×ˢ (bandRect ∩ {p : ℝ × ℝ | p.1 = t}) ⊆ univ ×ˢ bandRect :=
    fun x hx => ⟨mem_univ _, hx.2.1⟩
  set U : F → Set ℝ := fun b' =>
    Prod.fst '' ((Icc (0 : ℝ) 1 ×ˢ (bandRect ∩ {p : ℝ × ℝ | p.1 = t})) ∩ φ ⁻¹' {b'}) with hU
  have hclosed : ∀ b', IsClosed (U b') := fun b' =>
    ((hK.of_isClosed_subset ((hφ.mono hKsub).preimage_isClosed_of_isClosed hK.isClosed
      isClosed_singleton) inter_subset_left).image continuous_fst).isClosed
  have hmem : ∀ b' v, v ∈ U b' ↔ v ∈ Icc (0 : ℝ) 1 ∧ ∃ p ∈ bandRect, p.1 = t ∧ φ (v, p) = b' := by
    intro b' v
    constructor
    · rintro ⟨⟨v', p⟩, ⟨⟨hv, hp, hpt⟩, e⟩, rfl⟩
      exact ⟨hv, p, hp, hpt, e⟩
    · rintro ⟨hv, p, hp, hpt, e⟩
      exact ⟨(v, p), ⟨⟨hv, hp, hpt⟩, e⟩, rfl⟩
  by_contra hne
  have hcover : Icc (0 : ℝ) 1 ⊆ U b ∪ ⋃ b' ∈ B \ {b}, U b' := by
    intro v hv
    obtain ⟨p, ⟨hp, hpt, hpB⟩, -⟩ := hex v hv
    by_cases e : φ (v, p) = b
    · exact Or.inl ((hmem b v).2 ⟨hv, p, hp, hpt, e⟩)
    · exact Or.inr (mem_biUnion (x := φ (v, p)) ⟨hpB, e⟩ ((hmem _ v).2 ⟨hv, p, hp, hpt, rfl⟩))
  have hT : IsClosed (⋃ b' ∈ B \ {b}, U b') :=
    (hB.subset sdiff_subset).isClosed_biUnion fun b' _ => hclosed b'
  have hu' : u ∈ ⋃ b' ∈ B \ {b}, U b' := by
    rcases hcover hu with h | h
    · exact absurd ((hmem b u).1 h).2 hne
    · exact h
  obtain ⟨v, hv, hvS, hvT⟩ := isPreconnected_closed_iff.1 isPreconnected_Icc _ _ (hclosed b) hT
    hcover ⟨u₀, hu₀, (hmem b u₀).2 ⟨hu₀, h₀⟩⟩ ⟨u, hu, hu'⟩
  obtain ⟨b', hb', hvb'⟩ := mem_iUnion₂.1 hvT
  obtain ⟨-, p, hp, hpt, e⟩ := (hmem b v).1 hvS
  obtain ⟨-, p', hp', hpt', e'⟩ := (hmem b' v).1 hvb'
  have hpp := (hex v hv).unique ⟨hp, hpt, e ▸ hb⟩ ⟨hp', hpt', e' ▸ hb'.1⟩
  subst hpp
  exact hb'.2 (e'.symm.trans e)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H F]

/-- The marked points under the boundary points of a subset `L` of the thickened surface
`F × ℝ`: the points `b` of `B` such that some point of `L` on the boundary of `F × ℝ` lies over
`b`.  For a system of bands these are the points of `B` under the ends of the rectangles. -/
def markedEnds (B : Set F) (L : Set (F × ℝ)) : Set F :=
  {b | b ∈ B ∧ ∃ q ∈ L, q ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (F × ℝ) ∧ q.1 = b}

variable {I}

/-- The marked ends of a band system are the points of `B` under the ends of its rectangles. -/
theorem mem_markedEnds_bandSystemSet {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ}
    {a : Fin m → ℝ × ℝ → F × ℝ} (h : IsBandSystem (I.prod 𝓘(ℝ, ℝ)) c a) {B : Set F} {b : F} :
    b ∈ markedEnds I B (bandSystemSet c a) ↔
      b ∈ B ∧ ∃ j, ∃ t ∈ ({0, 1} : Set ℝ), ∃ p ∈ bandRect, p.1 = t ∧ (a j p).1 = b := by
  constructor
  · rintro ⟨hb, q, hq, hbd, rfl⟩
    refine ⟨hb, ?_⟩
    rcases hq with hq | hq
    · exact absurd hbd (((I.prod 𝓘(ℝ, ℝ)).isInteriorPoint_iff_not_isBoundaryPoint q).1
        (bandSet_subset_interior h.1 hq))
    · obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hq
      exact ⟨j, p.1, (h.2.2.2.2.1 j p hp).1 hbd, p, hp, rfl, rfl⟩
  · rintro ⟨hb, j, t, ht, p, hp, rfl, rfl⟩
    exact ⟨hb, a j p, arc_mem_bandSystemSet c a j hp, (h.2.2.2.2.1 j p hp).2 ht, rfl⟩

/-- The marked ends of a band system do not change under a deformation through band systems
each of whose ends has exactly one point over the finite set `B`. -/
theorem markedEnds_eq_of_deformation [T1Space F] {B : Set F} (hB : B.Finite) {n m : ℕ}
    {c : ℝ → Fin n → ℝ × ℝ → F × ℝ} {a : ℝ → Fin m → ℝ × ℝ → F × ℝ}
    (hsm : IsSmoothBandDeformation (I.prod 𝓘(ℝ, ℝ)) c a)
    (hsys : ∀ u ∈ Icc (0 : ℝ) 1, IsBandSystem (I.prod 𝓘(ℝ, ℝ)) (c u) (a u))
    (hend : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ t ∈ ({0, 1} : Set ℝ),
      ∃! p, p ∈ bandRect ∧ p.1 = t ∧ (a u j p).1 ∈ B) :
    markedEnds I B (bandSystemSet (c 0) (a 0)) = markedEnds I B (bandSystemSet (c 1) (a 1)) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hcont : ∀ j, ContinuousOn (fun x : ℝ × ℝ × ℝ => (a x.1 j x.2).1) (univ ×ˢ bandRect) :=
    fun j => continuous_fst.comp_continuousOn (hsm.2 j).continuousOn
  ext b
  rw [mem_markedEnds_bandSystemSet (hsys 0 h0), mem_markedEnds_bandSystemSet (hsys 1 h1)]
  constructor
  · rintro ⟨hb, j, t, ht, hp⟩
    exact ⟨hb, j, t, ht, exists_end_over_of_deformation hB (hcont j)
      (fun u hu => hend u hu j t ht) hb h0 hp h1⟩
  · rintro ⟨hb, j, t, ht, hp⟩
    exact ⟨hb, j, t, ht, exists_end_over_of_deformation hB (hcont j)
      (fun u hu => hend u hu j t ht) hb h1 hp h0⟩

end MarkedEnds

section MarkedFour

/-- The closed half-plane is a Hausdorff space. -/
theorem t2Space_euclideanHalfSpace (n : ℕ) [NeZero n] : T2Space (EuclideanHalfSpace n) :=
  inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin n) // 0 ≤ x 0})

/-- Four marked points on the boundary line of the closed half-plane: `(0, -1)`, `(0, 1)`,
`(0, -2)` and `(0, 2)`. -/
noncomputable def markedFour : Set (EuclideanHalfSpace 2) :=
  {pt 0 (-1), pt 0 1, pt 0 (-2), pt 0 2}

/-- The set of the four marked points is finite. -/
theorem finite_markedFour : markedFour.Finite := by
  unfold markedFour
  exact toFinite _

/-- Each end of the semicircular band of scale `1` has exactly one point over the four marked
points. -/
theorem existsUnique_arcBand_one_end_markedFour (ζ : ℝ × ℝ → ℝ) {t : ℝ}
    (ht : t ∈ ({0, 1} : Set ℝ)) :
    ∃! p, p ∈ bandRect ∧ p.1 = t ∧ (arcBand 1 ζ p).1 ∈ markedFour := by
  refine existsUnique_arcBand_end ζ (Or.inl rfl) (Or.inr (Or.inl rfl)) (fun s hs hs' h => ?_) ht
  have hr := rho_ge hs
  have hr' := rho_le hs'
  simp only [markedFour, one_mul, mem_insert_iff, mem_singleton_iff, pt_zero_eq_iff] at h
  rw [← rho_eq_one_iff]
  rcases h with (h | h | h | h) | (h | h | h | h) <;> linarith

/-- Each end of the semicircular band of scale `2` has exactly one point over the four marked
points. -/
theorem existsUnique_arcBand_two_end_markedFour (ζ : ℝ × ℝ → ℝ) {t : ℝ}
    (ht : t ∈ ({0, 1} : Set ℝ)) :
    ∃! p, p ∈ bandRect ∧ p.1 = t ∧ (arcBand 2 ζ p).1 ∈ markedFour := by
  refine existsUnique_arcBand_end ζ (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl)))
    (fun s hs hs' h => ?_) ht
  have hr := rho_ge hs
  have hr' := rho_le hs'
  simp only [markedFour, mem_insert_iff, mem_singleton_iff, pt_zero_eq_iff] at h
  rw [← rho_eq_one_iff]
  rcases h with (h | h | h | h) | (h | h | h | h) <;> linarith

/-- The end `t = 1` of the semicircular band of scale `1` lies over the marked point
`(0, 1)`. -/
theorem arcBand_one_fst_half (ζ : ℝ × ℝ → ℝ) : (arcBand 1 ζ (1, 1 / 2)).1 = pt 0 1 := by
  rw [arcBand_one_fst, rho_half, mul_one]

/-- No point of the semicircular band of scale `2` lies over the marked point `(0, 1)`. -/
theorem arcBand_two_fst_ne (ζ : ℝ × ℝ → ℝ) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    (arcBand 2 ζ p).1 ≠ pt 0 1 := by
  intro h
  rw [arcBand_fst, pt_eq_iff, max_eq_left (arcX_nonneg_of_mem two_pos hp), max_self] at h
  obtain ⟨h1, h2⟩ := h
  have hr := rho_ge (bandRect_snd hp).1
  have hsc := Real.sin_sq_add_cos_sq (Real.pi * p.1)
  simp only [arcX, arcY] at h1 h2
  have e : (2 * rho p.2) ^ 2 = 1 := by
    have : (2 * Real.sin (Real.pi * p.1) * rho p.2) ^ 2 +
        (-(2 * Real.cos (Real.pi * p.1)) * rho p.2) ^ 2 = 1 := by rw [h1, h2]; norm_num
    nlinarith [this, hsc]
  nlinarith [e, hr]

end MarkedFour

/-! ### The half-twisted band -/

section Immersion

/-- The rectangle has unique derivatives at each of its points. -/
theorem uniqueDiffOn_bandRect : UniqueDiffOn ℝ bandRect :=
  (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))

/-- The rectangle is convex. -/
theorem convex_bandRect : Convex ℝ bandRect :=
  (convex_Icc (0 : ℝ) 1).prod (convex_Icc _ _)

/-- The unit square is contained in the rectangle. -/
theorem mk_mem_bandRect {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    (t, s) ∈ bandRect :=
  ⟨ht, by linarith [hs.1], hs.2⟩

/-- The value of a continuous linear functional on the plane in terms of its values on the two
basis vectors. -/
theorem clm_apply_eq (l : ℝ × ℝ →L[ℝ] ℝ) (v : ℝ × ℝ) : l v = v.1 * l (1, 0) + v.2 * l (0, 1) := by
  have e : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [e]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- Two linear functionals on the plane with vanishing determinant have a common nonzero
zero. -/
theorem exists_ne_zero_of_det_eq_zero {x' y' : ℝ × ℝ →L[ℝ] ℝ}
    (h : x' (1, 0) * y' (0, 1) - x' (0, 1) * y' (1, 0) = 0) :
    ∃ v : ℝ × ℝ, v ≠ 0 ∧ x' v = 0 ∧ y' v = 0 := by
  by_cases hx : x' (1, 0) = 0 ∧ x' (0, 1) = 0
  · by_cases hy : y' (1, 0) = 0 ∧ y' (0, 1) = 0
    · exact ⟨(1, 0), by simp, hx.1, hy.1⟩
    · refine ⟨(y' (0, 1), -y' (1, 0)), fun e => hy ?_, ?_, ?_⟩
      · have e1 := congrArg Prod.fst e
        have e2 := congrArg Prod.snd e
        simp only [Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at e1 e2
        exact ⟨e2, e1⟩
      · rw [clm_apply_eq x', hx.1, hx.2]; ring
      · rw [clm_apply_eq y']; ring
  · refine ⟨(x' (0, 1), -x' (1, 0)), fun e => hx ?_, ?_, ?_⟩
    · have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      simp only [Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at e1 e2
      exact ⟨e2, e1⟩
    · rw [clm_apply_eq x']; ring
    · rw [clm_apply_eq y']; simp only; linear_combination -h

/-- A map of the rectangle to the plane whose first coordinate is nonnegative and vanishes on
the two ends `t = 0` and `t = 1`, and whose second coordinate runs along the two ends in the
same direction, has a point where its Jacobian determinant vanishes. -/
theorem exists_det_eq_zero_of_codirected_ends {X Y : ℝ × ℝ → ℝ}
    (hX : ContDiffOn ℝ 1 X bandRect) (hY : ContDiffOn ℝ 1 Y bandRect)
    (hX0 : ∀ p ∈ bandRect, 0 ≤ X p)
    (hXe : ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → X p = 0)
    {y0 y1 d : ℝ} (hd : d ≠ 0)
    (hY0 : ∀ p ∈ bandRect, p.1 = 0 → Y p = y0 + d * p.2)
    (hY1 : ∀ p ∈ bandRect, p.1 = 1 → Y p = y1 + d * p.2) :
    ∃ p ∈ bandRect,
      fderivWithin ℝ X bandRect p (1, 0) * fderivWithin ℝ Y bandRect p (0, 1) -
        fderivWithin ℝ X bandRect p (0, 1) * fderivWithin ℝ Y bandRect p (1, 0) = 0 := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  -- derivatives at the points of the rectangle
  have hXd : ∀ p ∈ bandRect, HasFDerivWithinAt X (fderivWithin ℝ X bandRect p) bandRect p :=
    fun p hp => (hX.differentiableOn one_ne_zero p hp).hasFDerivWithinAt
  have hYd : ∀ p ∈ bandRect, HasFDerivWithinAt Y (fderivWithin ℝ Y bandRect p) bandRect p :=
    fun p hp => (hY.differentiableOn one_ne_zero p hp).hasFDerivWithinAt
  -- the first coordinate has a minimum at every point of the two ends
  have hmin : ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → ∀ q ∈ bandRect,
      0 ≤ fderivWithin ℝ X bandRect p (q - p) := by
    intro p hp hpe q hq
    have hloc : IsLocalMinOn X bandRect p := by
      have : IsMinOn X bandRect p := fun r hr => by
        rw [mem_ofPred_eq, hXe p hp hpe]; exact hX0 r hr
      exact this.localize
    refine hloc.hasFDerivWithinAt_nonneg (hXd p hp) (mem_posTangentConeAt_of_segment_subset ?_)
    rw [add_sub_cancel]
    exact convex_bandRect.segment_subset hp hq
  -- the derivative of the second coordinate along the two ends
  have hYs : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → ∀ y : ℝ,
      (∀ p ∈ bandRect, p.1 = t → Y p = y + d * p.2) →
      fderivWithin ℝ Y bandRect (t, 1 / 2) (0, 1) = d := by
    intro t ht y hy
    have hι : HasDerivWithinAt (fun s : ℝ => (t, s)) ((0 : ℝ), (1 : ℝ)) (Icc (0 : ℝ) 1) (1 / 2) :=
      ((hasDerivAt_const (1 / 2 : ℝ) t).prodMk (hasDerivAt_id (1 / 2 : ℝ))).hasDerivWithinAt
    have hmaps : MapsTo (fun s : ℝ => (t, s)) (Icc (0 : ℝ) 1) bandRect :=
      fun s hs => mk_mem_bandRect ht hs
    have h1 := (hYd (t, 1 / 2) (mk_mem_bandRect ht hh)).comp_hasDerivWithinAt (1 / 2 : ℝ) hι hmaps
    have h2 : HasDerivWithinAt (Y ∘ fun s : ℝ => (t, s)) d (Icc (0 : ℝ) 1) (1 / 2) := by
      have h3 : HasDerivWithinAt (fun s : ℝ => y + d * s) d (Icc (0 : ℝ) 1) (1 / 2) := by
        simpa using (((hasDerivAt_id (1 / 2 : ℝ)).const_mul d).const_add y).hasDerivWithinAt
      exact h3.congr (fun s hs => hy _ (mk_mem_bandRect ht hs) rfl)
        (hy _ (mk_mem_bandRect ht hh) rfl)
    exact (uniqueDiffOn_Icc zero_lt_one (1 / 2) hh).eq_deriv _ h1 h2
  -- the Jacobian determinant along the middle line
  set J : ℝ → ℝ := fun t =>
    fderivWithin ℝ X bandRect (t, 1 / 2) (1, 0) * fderivWithin ℝ Y bandRect (t, 1 / 2) (0, 1) -
      fderivWithin ℝ X bandRect (t, 1 / 2) (0, 1) * fderivWithin ℝ Y bandRect (t, 1 / 2) (1, 0)
    with hJ
  have hline : ContinuousOn (fun t : ℝ => (t, (1 / 2 : ℝ))) (Icc (0 : ℝ) 1) :=
    (continuous_id.prodMk continuous_const).continuousOn
  have hlinemaps : MapsTo (fun t : ℝ => (t, (1 / 2 : ℝ))) (Icc (0 : ℝ) 1) bandRect :=
    fun t ht => mk_mem_bandRect ht hh
  have hcX : ∀ v : ℝ × ℝ, ContinuousOn (fun t : ℝ => fderivWithin ℝ X bandRect (t, 1 / 2) v)
      (Icc (0 : ℝ) 1) := fun v =>
    (((hX.continuousOn_fderivWithin uniqueDiffOn_bandRect le_rfl).clm_apply
      continuousOn_const).comp hline hlinemaps)
  have hcY : ∀ v : ℝ × ℝ, ContinuousOn (fun t : ℝ => fderivWithin ℝ Y bandRect (t, 1 / 2) v)
      (Icc (0 : ℝ) 1) := fun v =>
    (((hY.continuousOn_fderivWithin uniqueDiffOn_bandRect le_rfl).clm_apply
      continuousOn_const).comp hline hlinemaps)
  have hJc : ContinuousOn J (Icc (0 : ℝ) 1) :=
    ((hcX _).mul (hcY _)).sub ((hcX _).mul (hcY _))
  -- values at the two ends
  have hp0 : ((0 : ℝ), (1 / 2 : ℝ)) ∈ bandRect := mk_mem_bandRect h01 hh
  have hp1 : ((1 : ℝ), (1 / 2 : ℝ)) ∈ bandRect := mk_mem_bandRect h11 hh
  have hs0 : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → t = 0 ∨ t = 1 →
      fderivWithin ℝ X bandRect (t, 1 / 2) (0, 1) = 0 := by
    intro t ht hte
    have ha := hmin (t, 1 / 2) (mk_mem_bandRect ht hh) hte (t, 1) (mk_mem_bandRect ht h11)
    have hb := hmin (t, 1 / 2) (mk_mem_bandRect ht hh) hte (t, 0) (mk_mem_bandRect ht h01)
    rw [clm_apply_eq] at ha hb
    simp only [Prod.fst_sub, Prod.snd_sub, sub_self, zero_mul, zero_add] at ha hb
    linarith
  have hA : 0 ≤ fderivWithin ℝ X bandRect (0, 1 / 2) (1, 0) := by
    have ha := hmin (0, 1 / 2) hp0 (Or.inl rfl) (1, 1 / 2) hp1
    rw [clm_apply_eq] at ha
    simp only [Prod.fst_sub, Prod.snd_sub, sub_self, zero_mul, add_zero, sub_zero, one_mul] at ha
    exact ha
  have hB : fderivWithin ℝ X bandRect (1, 1 / 2) (1, 0) ≤ 0 := by
    have ha := hmin (1, 1 / 2) hp1 (Or.inr rfl) (0, 1 / 2) hp0
    rw [clm_apply_eq] at ha
    simp only [Prod.fst_sub, Prod.snd_sub, sub_self, zero_mul, add_zero, zero_sub] at ha
    linarith
  have hJ0 : J 0 = fderivWithin ℝ X bandRect (0, 1 / 2) (1, 0) * d := by
    simp only [hJ]
    rw [hYs 0 h01 y0 hY0, hs0 0 h01 (Or.inl rfl), zero_mul, sub_zero]
  have hJ1 : J 1 = fderivWithin ℝ X bandRect (1, 1 / 2) (1, 0) * d := by
    simp only [hJ]
    rw [hYs 1 h11 y1 hY1, hs0 1 h11 (Or.inr rfl), zero_mul, sub_zero]
  have hzero : ∃ t ∈ Icc (0 : ℝ) 1, J t = 0 := by
    rcases lt_or_gt_of_ne hd with hneg | hpos
    · have hmem : (0 : ℝ) ∈ Icc (J 0) (J 1) := by
        rw [hJ0, hJ1]
        exact ⟨mul_nonpos_of_nonneg_of_nonpos hA hneg.le, mul_nonneg_of_nonpos_of_nonpos hB hneg.le⟩
      exact intermediate_value_Icc zero_le_one hJc hmem
    · have hmem : (0 : ℝ) ∈ Icc (J 1) (J 0) := by
        rw [hJ0, hJ1]
        exact ⟨mul_nonpos_of_nonpos_of_nonneg hB hpos.le, mul_nonneg hA hpos.le⟩
      exact intermediate_value_Icc' zero_le_one hJc hmem
  obtain ⟨t, ht, hJt⟩ := hzero
  exact ⟨(t, 1 / 2), mk_mem_bandRect ht hh, hJt⟩

/-- A smooth map of the rectangle to the closed half-plane which sends the two ends `t = 0` and
`t = 1` into the boundary line, running along it in the same direction on both ends, is not an
immersion: its differential fails to be injective at some point of the rectangle. -/
theorem exists_not_injective_mfderivWithin_of_codirected_ends {f : ℝ × ℝ → EuclideanHalfSpace 2}
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) 1 f bandRect) {y0 y1 d : ℝ} (hd : d ≠ 0)
    (h0 : ∀ p ∈ bandRect, p.1 = 0 → f p = pt 0 (y0 + d * p.2))
    (h1 : ∀ p ∈ bandRect, p.1 = 1 → f p = pt 0 (y1 + d * p.2)) :
    ∃ p ∈ bandRect, ¬ Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) f bandRect p) := by
  have hφ : ContDiffOn ℝ 1 (fun q => (f q).val) bandRect := fun p hp =>
    contMDiffWithinAt_halfSpace_iff.1 (hf p hp)
  have hX : ContDiffOn ℝ 1 (fun q => (f q).val 0) bandRect := contDiffOn_euclidean.1 hφ 0
  have hY : ContDiffOn ℝ 1 (fun q => (f q).val 1) bandRect := contDiffOn_euclidean.1 hφ 1
  obtain ⟨p, hp, hdet⟩ := exists_det_eq_zero_of_codirected_ends hX hY (fun q _ => (f q).property)
    (fun q hq hqe => by
      rcases hqe with e | e
      · simp only [h0 q hq e, pt_val_zero, max_self]
      · simp only [h1 q hq e, pt_val_zero, max_self]) hd (y0 := y0) (y1 := y1)
    (fun q hq e => by simp only [h0 q hq e, pt_val_one])
    (fun q hq e => by simp only [h1 q hq e, pt_val_one])
  obtain ⟨v, hv, hv0, hv1⟩ := exists_ne_zero_of_det_eq_zero hdet
  refine ⟨p, hp, fun hinj => hv ?_⟩
  set L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) f bandRect p with hL
  have hdiff : HasFDerivWithinAt (fun q => (f q).val) L bandRect p :=
    hasMFDerivWithinAt_halfSpace_iff.1
      ((hf p hp).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt
  have hu := uniqueDiffOn_bandRect p hp
  have hproj : ∀ i : Fin 2, HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) => x i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) (f p).val := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have d0 := ((hproj 0).comp_hasFDerivWithinAt p hdiff).fderivWithin hu
  have d1 := ((hproj 1).comp_hasFDerivWithinAt p hdiff).fderivWithin hu
  have e0 : fderivWithin ℝ (fun q => (f q).val 0) bandRect p =
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp L := d0
  have e1 : fderivWithin ℝ (fun q => (f q).val 1) bandRect p =
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp L := d1
  rw [e0] at hv0
  rw [e1] at hv1
  have hLv : L v = 0 := by
    ext i
    fin_cases i
    · exact hv0
    · exact hv1
  have hL0 : L v = L 0 := by rw [hLv, map_zero]
  exact hinj hL0

end Immersion

section Twist

/-- The derivative of `a₀(t) + a(t) b(s)`. -/
theorem hasFDerivAt_add_mul_fst_snd {a₀ a b : ℝ → ℝ} {a₀' a' b' : ℝ} {p : ℝ × ℝ}
    (ha₀ : HasDerivAt a₀ a₀' p.1) (ha : HasDerivAt a a' p.1) (hb : HasDerivAt b b' p.2) :
    HasFDerivAt (fun q : ℝ × ℝ => a₀ q.1 + a q.1 * b q.2)
      ((a₀' + a' * b p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (a p.1 * b') • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => a₀ q.1) (a₀' • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    ha₀.comp_hasFDerivAt p hasFDerivAt_fst
  refine (h1.add (hasFDerivAt_mul_fst_snd ha hb)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  ring

/-- A point of the plane with positive polar radius determines its radius and its angle
`π t - π / 2`, `0 ≤ t ≤ 1`. -/
theorem polar_injective {R R' t t' : ℝ} (hR : 0 < R) (hR' : 0 < R') (ht : t ∈ Icc (0 : ℝ) 1)
    (ht' : t' ∈ Icc (0 : ℝ) 1)
    (hx : R * Real.sin (Real.pi * t) = R' * Real.sin (Real.pi * t'))
    (hy : R * Real.cos (Real.pi * t) = R' * Real.cos (Real.pi * t')) : R = R' ∧ t = t' := by
  have e1 := Real.sin_sq_add_cos_sq (Real.pi * t)
  have e2 := Real.sin_sq_add_cos_sq (Real.pi * t')
  have hsq : R ^ 2 = R' ^ 2 := by
    have : (R * Real.sin (Real.pi * t)) ^ 2 + (R * Real.cos (Real.pi * t)) ^ 2 =
        (R' * Real.sin (Real.pi * t')) ^ 2 + (R' * Real.cos (Real.pi * t')) ^ 2 := by
      rw [hx, hy]
    nlinarith [this, e1, e2]
  have hRR : R = R' := by nlinarith [hsq, hR, hR']
  refine ⟨hRR, ?_⟩
  have hcos : Real.cos (Real.pi * t) = Real.cos (Real.pi * t') := by
    rw [hRR] at hy
    exact mul_left_cancel₀ hR'.ne' hy
  have hπ : Real.pi * t = Real.pi * t' := by
    apply Real.injOn_cos _ _ hcos
    · exact ⟨mul_nonneg Real.pi_pos.le ht.1, by nlinarith [Real.pi_pos, ht.2]⟩
    · exact ⟨mul_nonneg Real.pi_pos.le ht'.1, by nlinarith [Real.pi_pos, ht'.2]⟩
  exact mul_left_cancel₀ Real.pi_ne_zero hπ

/-- The first coordinate of the half-twisted band. -/
noncomputable def twX (p : ℝ × ℝ) : ℝ :=
  Real.sin (Real.pi * p.1) + Real.cos (Real.pi * p.1) * Real.sin (Real.pi * p.1) * (rho p.2 - 1)

/-- The second coordinate of the half-twisted band. -/
noncomputable def twY (p : ℝ × ℝ) : ℝ :=
  -Real.cos (Real.pi * p.1) + -Real.cos (Real.pi * p.1) * Real.cos (Real.pi * p.1) * (rho p.2 - 1)

/-- The height of the half-twisted band. -/
noncomputable def twZ (p : ℝ × ℝ) : ℝ :=
  Real.sin (Real.pi * p.1) * (rho p.2 - 1)

/-- The first coordinate is the polar radius times the sine of the angle. -/
theorem twX_eq (p : ℝ × ℝ) :
    twX p = (1 + (rho p.2 - 1) * Real.cos (Real.pi * p.1)) * Real.sin (Real.pi * p.1) := by
  unfold twX; ring

/-- The second coordinate is minus the polar radius times the cosine of the angle. -/
theorem twY_eq (p : ℝ × ℝ) :
    twY p = -((1 + (rho p.2 - 1) * Real.cos (Real.pi * p.1)) * Real.cos (Real.pi * p.1)) := by
  unfold twY; ring

/-- The polar radius of the projection of the half-twisted band is positive on the rectangle. -/
theorem tw_radius_pos {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    0 < 1 + (rho p.2 - 1) * Real.cos (Real.pi * p.1) := by
  have h1 := rho_ge (bandRect_snd hp).1
  have h2 := rho_le (bandRect_snd hp).2
  have h3 := Real.cos_le_one (Real.pi * p.1)
  have h4 := Real.neg_one_le_cos (Real.pi * p.1)
  nlinarith [mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h2),
    mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h1),
    mul_nonneg (by linarith : (0:ℝ) ≤ Real.cos (Real.pi * p.1) + 1) (sub_nonneg.2 h2),
    mul_nonneg (by linarith : (0:ℝ) ≤ Real.cos (Real.pi * p.1) + 1) (sub_nonneg.2 h1)]

/-- The half-twisted band lies over the closed half-plane. -/
theorem twX_nonneg {p : ℝ × ℝ} (hp : p ∈ bandRect) : 0 ≤ twX p := by
  rw [twX_eq]
  exact mul_nonneg (tw_radius_pos hp).le (sin_pi_mul_nonneg (bandRect_fst hp))

/-- The half-twisted band lies over the boundary line exactly at its two ends. -/
theorem twX_eq_zero_iff {p : ℝ × ℝ} (hp : p ∈ bandRect) : twX p = 0 ↔ p.1 = 0 ∨ p.1 = 1 := by
  rw [twX_eq, mul_eq_zero, sin_pi_mul_eq_zero_iff (bandRect_fst hp)]
  have := (tw_radius_pos hp).ne'
  tauto

/-- The derivative of `π t` is `π`. -/
theorem hasDerivAt_pi_mul (t : ℝ) : HasDerivAt (fun t : ℝ => Real.pi * t) Real.pi t := by
  simpa using (hasDerivAt_id t).const_mul Real.pi

/-- The derivative of `cos (π t)` is `-π sin (π t)`. -/
theorem hasDerivAt_cos_pi (t : ℝ) :
    HasDerivAt (fun t => Real.cos (Real.pi * t)) (-(Real.pi * Real.sin (Real.pi * t))) t := by
  have := (hasDerivAt_pi_mul t).cos
  convert this using 1
  ring

/-- The derivative of `sin (π t)` is `π cos (π t)`. -/
theorem hasDerivAt_sin_pi' (t : ℝ) :
    HasDerivAt (fun t => Real.sin (Real.pi * t)) (Real.pi * Real.cos (Real.pi * t)) t := by
  simpa using hasDerivAt_sin_pi 1 t

/-- The derivative of `rho s - 1` is `1/4`. -/
theorem hasDerivAt_rho_sub_one (s : ℝ) : HasDerivAt (fun s => rho s - 1) (1 / 4) s :=
  (hasDerivAt_rho s).sub_const 1

/-- The derivative of the first coordinate of the half-twisted band. -/
noncomputable def twX' (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  (Real.pi * Real.cos (Real.pi * p.1) +
      (-(Real.pi * Real.sin (Real.pi * p.1)) * Real.sin (Real.pi * p.1) +
        Real.cos (Real.pi * p.1) * (Real.pi * Real.cos (Real.pi * p.1))) * (rho p.2 - 1)) •
      ContinuousLinearMap.fst ℝ ℝ ℝ +
    (Real.cos (Real.pi * p.1) * Real.sin (Real.pi * p.1) * (1 / 4)) • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- The derivative of the second coordinate of the half-twisted band. -/
noncomputable def twY' (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  (Real.pi * Real.sin (Real.pi * p.1) +
      (Real.pi * Real.sin (Real.pi * p.1) * Real.cos (Real.pi * p.1) +
        -Real.cos (Real.pi * p.1) * -(Real.pi * Real.sin (Real.pi * p.1))) * (rho p.2 - 1)) •
      ContinuousLinearMap.fst ℝ ℝ ℝ +
    (-Real.cos (Real.pi * p.1) * Real.cos (Real.pi * p.1) * (1 / 4)) •
      ContinuousLinearMap.snd ℝ ℝ ℝ

/-- The derivative of the height of the half-twisted band. -/
noncomputable def twZ' (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  (Real.pi * Real.cos (Real.pi * p.1) * (rho p.2 - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (Real.sin (Real.pi * p.1) * (1 / 4)) • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- The first coordinate of the half-twisted band has the derivative `twX'`. -/
theorem hasFDerivAt_twX (p : ℝ × ℝ) : HasFDerivAt twX (twX' p) p :=
  hasFDerivAt_add_mul_fst_snd (hasDerivAt_sin_pi' p.1)
    ((hasDerivAt_cos_pi p.1).mul (hasDerivAt_sin_pi' p.1)) (hasDerivAt_rho_sub_one p.2)

/-- The second coordinate of the half-twisted band has the derivative `twY'`. -/
theorem hasFDerivAt_twY (p : ℝ × ℝ) : HasFDerivAt twY (twY' p) p := by
  have h1 : HasDerivAt (fun t => -Real.cos (Real.pi * t)) (Real.pi * Real.sin (Real.pi * p.1))
      p.1 := by simpa using hasDerivAt_neg_cos_pi 1 p.1
  exact hasFDerivAt_add_mul_fst_snd h1 (h1.mul (hasDerivAt_cos_pi p.1))
    (hasDerivAt_rho_sub_one p.2)

/-- The height of the half-twisted band has the derivative `twZ'`. -/
theorem hasFDerivAt_twZ (p : ℝ × ℝ) : HasFDerivAt twZ (twZ' p) p :=
  hasFDerivAt_mul_fst_snd (hasDerivAt_sin_pi' p.1) (hasDerivAt_rho_sub_one p.2)

/-- The first coordinate of the half-twisted band is smooth. -/
theorem contDiff_twX {n : WithTop ℕ∞} : ContDiff ℝ n twX := by
  unfold twX rho
  fun_prop

/-- The second coordinate of the half-twisted band is smooth. -/
theorem contDiff_twY {n : WithTop ℕ∞} : ContDiff ℝ n twY := by
  unfold twY rho
  fun_prop

/-- The height of the half-twisted band is smooth. -/
theorem contDiff_twZ {n : WithTop ℕ∞} : ContDiff ℝ n twZ := by
  unfold twZ rho
  fun_prop

/-- The differential of the half-twisted band is injective wherever its polar radius does not
vanish. -/
theorem tw_deriv_injective {p : ℝ × ℝ}
    (hp : 1 + (rho p.2 - 1) * Real.cos (Real.pi * p.1) ≠ 0) (v : ℝ × ℝ)
    (h1 : twX' p v = 0) (h2 : twY' p v = 0) (h3 : twZ' p v = 0) : v = 0 := by
  simp only [twX', twY', twZ', add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul] at h1 h2 h3
  have hsc := Real.sin_sq_add_cos_sq (Real.pi * p.1)
  have key : Real.pi * v.1 * (1 + (rho p.2 - 1) * Real.cos (Real.pi * p.1)) = 0 := by
    linear_combination Real.cos (Real.pi * p.1) * h1 + Real.sin (Real.pi * p.1) * h2 -
      Real.pi * v.1 * (1 + (rho p.2 - 1) * Real.cos (Real.pi * p.1)) * hsc
  have hv1 : v.1 = 0 := by
    rcases mul_eq_zero.1 key with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h Real.pi_ne_zero
      · exact h
    · exact absurd h hp
  rw [hv1] at h2 h3
  have hv2 : v.2 = 0 := by
    linear_combination (-4) * h2 + 4 * Real.sin (Real.pi * p.1) * h3 - v.2 * hsc
  exact Prod.ext hv1 hv2

/-- The half-twisted band in the thickened closed half-plane.  Its core is the semicircle of
radius `1` about the origin at height `0`, from the point `(0, -1)` to the point `(0, 1)` of the
boundary line.  Across the core, the band runs in a direction that turns by half a turn about
the core as one goes along it: at the end `t = 0` it points away from the origin along the
boundary line, in the middle it is vertical, and at the end `t = 1` it points towards the
origin. -/
noncomputable def twistBand : ℝ × ℝ → EuclideanHalfSpace 2 × ℝ :=
  band twX twY twZ

/-- The point of the half-plane under a point of the half-twisted band has the coordinates `twX` and
`twY`. -/
theorem twistBand_fst (p : ℝ × ℝ) : (twistBand p).1 = pt (twX p) (twY p) := rfl

/-- The height of the half-twisted band is `twZ`. -/
theorem twistBand_snd (p : ℝ × ℝ) : (twistBand p).2 = twZ p := rfl

/-- The end `t = 0` of the half-twisted band. -/
theorem twistBand_zero (s : ℝ) : twistBand (0, s) = (pt 0 (-(7 / 8) + -(1 / 4) * s), 0) := by
  have hx : twX (0, s) = 0 := by simp [twX]
  have hy : twY (0, s) = -(7 / 8) + -(1 / 4) * s := by simp [twY, rho]; ring
  have hz : twZ (0, s) = 0 := by simp [twZ]
  rw [twistBand, band, hx, hy, hz]

/-- The end `t = 1` of the half-twisted band. -/
theorem twistBand_one (s : ℝ) : twistBand (1, s) = (pt 0 (9 / 8 + -(1 / 4) * s), 0) := by
  have hx : twX (1, s) = 0 := by simp [twX]
  have hy : twY (1, s) = 9 / 8 + -(1 / 4) * s := by simp [twY, rho]; ring
  have hz : twZ (1, s) = 0 := by simp [twZ]
  rw [twistBand, band, hx, hy, hz]

/-- The two ends of the half-twisted band are horizontal, at height `0`. -/
theorem twistBand_snd_of_end {p : ℝ × ℝ} (hp : p.1 = 0 ∨ p.1 = 1) : (twistBand p).2 = 0 := by
  obtain ⟨t, s⟩ := p
  rcases hp with h | h
  · obtain rfl : t = 0 := h
    rw [twistBand_zero]
  · obtain rfl : t = 1 := h
    rw [twistBand_one]

/-- The half-twisted band is smooth on the rectangle. -/
theorem contMDiffOn_twistBand :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ twistBand bandRect :=
  contMDiffOn_band contDiff_twX.contDiffOn contDiff_twY.contDiffOn contDiff_twZ.contDiffOn
    fun _ hq => twX_nonneg hq

/-- The half-twisted band is an embedded rectangle meeting the boundary in its two ends. -/
theorem isBandSystem_twistBand :
    IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ)
      (fun _ : Fin 1 => twistBand) := by
  refine isBandSystem_single contMDiffOn_twistBand (fun p hp => ?_) (fun p hp q hq h => ?_)
    (fun p hp => ?_)
  · exact injective_mfderivWithin_band hp (uniqueMDiffOn_bandRect p hp)
      (hasFDerivAt_twX p).hasFDerivWithinAt (hasFDerivAt_twY p).hasFDerivWithinAt
      (hasFDerivAt_twZ p).hasFDerivWithinAt (fun _ hq => twX_nonneg hq)
      (fun v h1 h2 h3 => tw_deriv_injective (tw_radius_pos hp).ne' v h1 h2 h3)
  · obtain ⟨h1, h2, h3⟩ := (band_eq_iff (twX_nonneg hp) (twX_nonneg hq)).1 h
    rw [twX_eq, twX_eq] at h1
    rw [twY_eq, twY_eq, neg_inj] at h2
    obtain ⟨hR, ht⟩ := polar_injective (tw_radius_pos hp) (tw_radius_pos hq) (bandRect_fst hp)
      (bandRect_fst hq) h1 h2
    refine Prod.ext ht ?_
    simp only [twZ] at h3
    rw [← ht] at hR h3
    have hsc := Real.sin_sq_add_cos_sq (Real.pi * p.1)
    have hδ : rho p.2 - 1 = rho q.2 - 1 := by
      linear_combination Real.cos (Real.pi * p.1) * hR + Real.sin (Real.pi * p.1) * h3 -
        (rho p.2 - rho q.2) * hsc
    unfold rho at hδ
    linarith
  · rw [twistBand, band_mem_boundary_iff, ← twX_eq_zero_iff hp]
    exact ⟨fun h => le_antisymm h (twX_nonneg hp), fun h => h.le⟩

/-- Each end of the half-twisted band has exactly one point over the marked points `(0, -1)`
and `(0, 1)`. -/
theorem existsUnique_twistBand_end_markedPair {t : ℝ} (ht : t ∈ ({0, 1} : Set ℝ)) :
    ∃! p, p ∈ bandRect ∧ p.1 = t ∧ (twistBand p).1 ∈ markedPair := by
  have ht' : t ∈ Icc (0 : ℝ) 1 := by
    rcases ht with rfl | rfl <;> norm_num
  refine ⟨(t, 1 / 2), ⟨mk_half_mem_bandRect ht', rfl, ?_⟩, ?_⟩
  · rcases ht with rfl | rfl
    · rw [twistBand_zero]
      exact Or.inl (by norm_num)
    · rw [twistBand_one]
      exact Or.inr (by norm_num)
  · rintro ⟨t', s⟩ ⟨hq, rfl, hqB⟩
    have hs := bandRect_snd hq
    have : s = 1 / 2 := by
      rcases ht with h | h
      · obtain rfl : t' = 0 := h
        rw [twistBand_zero] at hqB
        simp only [markedPair, mem_insert_iff, mem_singleton_iff, pt_zero_eq_iff] at hqB
        rcases hqB with h | h <;> linarith
      · obtain rfl : t' = 1 := h
        rw [twistBand_one] at hqB
        simp only [markedPair, mem_insert_iff, mem_singleton_iff, pt_zero_eq_iff] at hqB
        rcases hqB with h | h <;> linarith
    rw [this]

/-- No smooth rectangle in the thickened closed half-plane with the two ends of the half-twisted
band projects to the half-plane by an immersion: the half twist cannot be removed by a
deformation which fixes the ends. -/
theorem exists_not_injective_of_ends_twistBand {g : ℝ × ℝ → EuclideanHalfSpace 2 × ℝ}
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ g bandRect)
    (hends : ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → g p = twistBand p) :
    ∃ p ∈ bandRect, ¬ Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => (g q).1) bandRect p) := by
  have hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) 1 (fun q => (g q).1) bandRect := fun p hp =>
    ((hg p hp).fst).of_le (by simp)
  refine exists_not_injective_mfderivWithin_of_codirected_ends hf (y0 := -(7 / 8)) (y1 := 9 / 8)
    (d := -(1 / 4)) (by norm_num) (fun p hp e => ?_) (fun p hp e => ?_)
  · rw [hends p hp (Or.inl e)]
    obtain ⟨t, s⟩ := p
    obtain rfl : t = 0 := e
    rw [twistBand_zero]
  · rw [hends p hp (Or.inr e)]
    obtain ⟨t, s⟩ := p
    obtain rfl : t = 1 := e
    rw [twistBand_one]

end Twist

end Skein.HalfPlaneBand
