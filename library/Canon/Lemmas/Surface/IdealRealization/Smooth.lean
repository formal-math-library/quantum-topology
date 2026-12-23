/-
The smooth structure of the glued space of ideal triangles.
-/
import Canon.Lemmas.Surface.IdealRealization.Atlas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The smooth structure of the glued space of ideal triangles

The changes of coordinates between the charts of `Surface.IdealRealization side` are, near every
point, affine maps of the plane whose linear part has positive determinant
(`Surface.IsPosAffine`).  Hence the glued space is a manifold with boundary of every class of
differentiability, modelled on the half-plane, and its charts define an orientation (see
`Canon.Lemmas.Surface.IdealRealization.Orientation`).

## Main results

* `Surface.IdealRealization.exists_isPosAffine_chart`: two charts of the atlas differ, near a
  common point of their sources, by an affine map with linear part of positive determinant.
* `Surface.IdealRealization.exists_isPosAffine_transition`: the same for the change of
  coordinates read in the plane.
* the instance `IsManifold (𝓡∂ 2) n (Surface.IdealRealization side)` for every `n`, under the
  assumption `Fact (Surface.SideLeTwo side)`.
-/

open Topology Set
open scoped Manifold ContDiff

noncomputable section

namespace Surface

/-- An affine map of the plane whose linear part has positive determinant: `φ u = A u + b` for a
matrix `A` with `0 < det A`. -/
def IsPosAffine (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : EuclideanSpace ℝ (Fin 2)), 0 < A.det ∧
    ∀ u, φ u = Matrix.toEuclideanLin A u + b

namespace IsPosAffine

variable {φ ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}

/-- The identity is affine with linear part of positive determinant. -/
theorem id : IsPosAffine fun u => u :=
  ⟨1, 0, by simp, fun u => by simp⟩

/-- Affine maps with linear part of positive determinant are closed under composition. -/
theorem comp (h : IsPosAffine φ) (h' : IsPosAffine ψ) : IsPosAffine fun u => φ (ψ u) := by
  obtain ⟨A, b, hA, hφ⟩ := h
  obtain ⟨A', b', hA', hψ⟩ := h'
  refine ⟨A * A', Matrix.toEuclideanLin A b' + b, ?_, fun u => ?_⟩
  · rw [Matrix.det_mul]
    exact mul_pos hA hA'
  · beta_reduce
    rw [hφ, hψ, map_add, add_assoc, Matrix.toLpLin_mul_same]
    rfl

/-- Adding a constant preserves affine maps with linear part of positive determinant. -/
theorem add_const (h : IsPosAffine φ) (c : EuclideanSpace ℝ (Fin 2)) :
    IsPosAffine fun u => φ u + c := by
  obtain ⟨A, b, hA, hφ⟩ := h
  exact ⟨A, b + c, hA, fun u => by beta_reduce; rw [hφ, add_assoc]⟩

/-- Translating the variable preserves affine maps with linear part of positive determinant. -/
theorem comp_sub_const (h : IsPosAffine φ) (c : EuclideanSpace ℝ (Fin 2)) :
    IsPosAffine fun u => φ (u - c) := by
  obtain ⟨A, b, hA, hφ⟩ := h
  exact ⟨A, b - Matrix.toEuclideanLin A c, hA, fun u => by beta_reduce; rw [hφ, map_sub]; abel⟩

/-- An affine map with linear part of positive determinant has a left inverse of the same
kind. -/
theorem exists_leftInverse (h : IsPosAffine φ) : ∃ ψ, IsPosAffine ψ ∧ ∀ u, ψ (φ u) = u := by
  obtain ⟨A, b, hA, hφ⟩ := h
  have hu : IsUnit A.det := isUnit_iff_ne_zero.2 hA.ne'
  have hinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hu
  have hdet : 0 < A⁻¹.det := by
    have h1 : A⁻¹.det * A.det = 1 := by rw [← Matrix.det_mul, hinv, Matrix.det_one]
    exact pos_of_mul_pos_left (by rw [h1]; exact one_pos) hA.le
  refine ⟨fun u => Matrix.toEuclideanLin A⁻¹ u - Matrix.toEuclideanLin A⁻¹ b,
    ⟨A⁻¹, -Matrix.toEuclideanLin A⁻¹ b, hdet, fun u => sub_eq_add_neg _ _⟩, fun u => ?_⟩
  beta_reduce
  rw [hφ, map_add, add_sub_cancel_right]
  have : Matrix.toEuclideanLin A⁻¹ (Matrix.toEuclideanLin A u)
      = Matrix.toEuclideanLin (A⁻¹ * A) u := by
    rw [Matrix.toLpLin_mul_same]
    rfl
  rw [this, hinv]
  simp

/-- An affine map is of every class of differentiability. -/
theorem contDiff (h : IsPosAffine φ) (n : WithTop ℕ∞) : ContDiff ℝ n φ := by
  obtain ⟨A, b, -, hφ⟩ := h
  have : φ = fun u => LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A) u + b :=
    funext hφ
  rw [this]
  exact (ContinuousLinearMap.contDiff _).add contDiff_const

/-- The derivative of an affine map with linear part of positive determinant is a fixed linear
map of positive determinant. -/
theorem hasFDerivAt (h : IsPosAffine φ) :
    ∃ L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      0 < LinearMap.det (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ∧
        ∀ u, HasFDerivAt φ L u := by
  obtain ⟨A, b, hA, hφ⟩ := h
  refine ⟨LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A), ?_, fun u => ?_⟩
  · rw [LinearMap.coe_toContinuousLinearMap, LinearMap.det_toLpLin]
    exact hA
  · have : φ = fun u => LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A) u + b :=
      funext hφ
    rw [this]
    exact (ContinuousLinearMap.hasFDerivAt _).add_const b

end IsPosAffine

/-- The half-turn `Surface.edgeFlip` is affine with linear part of positive determinant. -/
theorem isPosAffine_edgeFlip : IsPosAffine edgeFlip := by
  refine ⟨!![-1, 0; 0, -1], !₂[0, -1], by simp [Matrix.det_fin_two_of], fun u => ?_⟩
  ext i
  fin_cases i
  · simp [Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
  · simp [Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
    ring

/-- The change between the coordinates adapted to two sides of the triangle is affine with linear
part of positive determinant: it is a rotation of order three of the triangle. -/
theorem isPosAffine_sideCoord_sidePoint (i j : Fin 3) :
    IsPosAffine fun u => sideCoord i (sidePoint j u) := by
  have key : i = j ∨ i = j + 1 ∨ i = j + 2 := by
    fin_cases i <;> fin_cases j <;> simp
  rcases key with rfl | rfl | rfl
  · simpa using IsPosAffine.id
  · refine ⟨!![-1, 1; -1, 0], !₂[1, 0], by simp [Matrix.det_fin_two_of], fun u => ?_⟩
    have e : j + 1 + 2 = j := by fin_cases j <;> rfl
    have e' : j + 1 + 1 = j + 2 := by fin_cases j <;> rfl
    ext k
    fin_cases k
    · simp [Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two, e]
      ring
    · simp [Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two, e']
  · refine ⟨!![0, -1; 1, -1], !₂[0, -1], by simp [Matrix.det_fin_two_of], fun u => ?_⟩
    have e : j + 2 + 2 = j + 1 := by fin_cases j <;> rfl
    have e' : j + 2 + 1 = j := by fin_cases j <;> rfl
    ext k
    fin_cases k
    · simp [Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two, e]
    · simp [Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two, e']
      ring

namespace IdealRealization

variable {F E : Type*} {side : F → Fin 3 → E}

/-! ### The charts read in the plane -/

/-- The chart around a side, read in the plane, on the neighbourhood of the edge. -/
theorem edgeChart_coe (hs : SideLeTwo side) (f : F) (k : Fin 3) {z : IdealRealization side}
    (hz : z ∈ edgeNhd side (side f k)) : (edgeChart hs f k z).1 = edgeChartMap hs f k z :=
  coe_modelSymm (edgeChartMap_mem hs f k hz).2

/-- The chart of the interior of a face, read in the plane, at an interior point of that face. -/
theorem faceChart_coe (hs : SideLeTwo side) (f : F) {x : idealTriangle}
    (hpos : ∀ i, 0 < (x : Fin 3 → ℝ) i) : (faceChart hs f (mk side f x)).1 = sideCoord 0 x := by
  have h := sideCoord_mem_faceRegion x.2 hpos
  change ((𝓡∂ 2).symm (faceChartMap side f (mk side f x))).1 = _
  rw [faceChartMap_mk, faceChartFun_of_pos hpos, coe_modelSymm h.1.le]

/-- The chart maps around the two sides of an edge differ by the half-turn about the image of the
middle of the edge. -/
theorem edgeChartMap_partner (hs : SideLeTwo side) {f g : F} {k j : Fin 3}
    (hne : (g, j) ≠ (f, k)) (he : side g j = side f k) {z : IdealRealization side}
    (hz : z ∈ edgeNhd side (side f k)) :
    edgeChartMap hs g j z = edgeFlip (edgeChartMap hs f k z - !₂[1, 0]) + !₂[1, 0] := by
  obtain ⟨h, x, i, rfl, hi, hie⟩ := hz
  rw [edgeChartMap_mk, edgeChartMap_mk]
  rcases hs (f, k) (h, i) (g, j) hie.symm (hie.trans he.symm) with e | e | e
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    rw [edgeChartFun_self hi, edgeShift_of_ne hne he, add_sub_cancel_right,
      edgeChartFun_of_ne hi he.symm (Ne.symm hne)]
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    rw [edgeChartFun_self hi, edgeChartFun_of_ne hi he hne, add_sub_cancel_right,
      edgeFlip_edgeFlip, edgeShift_of_ne (Ne.symm hne) he.symm]
  · exact absurd e.symm hne

/-- The set of points of the plane whose image under `Surface.sidePoint 0` is near the side `i`
is open. -/
theorem isOpen_nearSide_sidePoint (i : Fin 3) :
    IsOpen {v : EuclideanSpace ℝ (Fin 2) | NearSide (sidePoint 0 v) i} := by
  have h : ∀ l : Fin 3, Continuous fun v : EuclideanSpace ℝ (Fin 2) => sidePoint 0 v l :=
    fun l => (continuous_apply l).comp (continuous_sidePoint 0)
  exact (isOpen_lt (h _) (h _)).inter (isOpen_lt (h _) (h _))

open Classical in
/-- The chart around a side and the chart of the interior of a face differ, near a common point
of their sources, by an affine map with linear part of positive determinant. -/
theorem exists_isPosAffine_face_edge (hs : SideLeTwo side) (f g : F) (j : Fin 3)
    {z : IdealRealization side} (hz : z ∈ faceNhd side f)
    (hz' : z ∈ edgeNhd side (side g j)) :
    ∃ φ, IsPosAffine φ ∧
      ∀ᶠ z' in 𝓝 z, (edgeChart hs g j z').1 = φ (faceChart hs f z').1 := by
  obtain ⟨x, rfl, hpos⟩ := hz
  obtain ⟨i, hi, hie⟩ := (mk_mem_edgeNhd_iff hs).1 hz'
  have key : ∃ φ, IsPosAffine φ ∧ ∀ u, φ u =
      (if (f, i) = (g, j) then sideCoord i (sidePoint 0 u)
        else edgeFlip (sideCoord i (sidePoint 0 u))) + edgeShift side g j := by
    by_cases h : (f, i) = (g, j)
    · exact ⟨_, (isPosAffine_sideCoord_sidePoint i 0).add_const _, fun u => by rw [if_pos h]⟩
    · exact ⟨_, (isPosAffine_edgeFlip.comp (isPosAffine_sideCoord_sidePoint i 0)).add_const _,
        fun u => by rw [if_neg h]⟩
  obtain ⟨φ, hφ, hφu⟩ := key
  refine ⟨φ, hφ, ?_⟩
  have hopen : IsOpen (faceNhd side f ∩
      faceChartMap side f ⁻¹' {v | NearSide (sidePoint 0 v) i}) :=
    (continuousOn_faceChartMap hs f).isOpen_inter_preimage (isOpen_faceNhd hs f)
      (isOpen_nearSide_sidePoint i)
  have hmem : mk side f x ∈ faceNhd side f ∩
      faceChartMap side f ⁻¹' {v | NearSide (sidePoint 0 v) i} := by
    refine ⟨⟨x, rfl, hpos⟩, ?_⟩
    change NearSide (sidePoint 0 (faceChartMap side f (mk side f x))) i
    rw [faceChartMap_mk, faceChartFun_of_pos hpos,
      sidePoint_sideCoord 0 (idealTriangle_sum x.2 0)]
    exact hi
  filter_upwards [hopen.mem_nhds hmem] with z' hz'
  obtain ⟨⟨x', rfl, hpos'⟩, hnear⟩ := hz'
  change NearSide (sidePoint 0 (faceChartMap side f (mk side f x'))) i at hnear
  rw [faceChartMap_mk, faceChartFun_of_pos hpos',
    sidePoint_sideCoord 0 (idealTriangle_sum x'.2 0)] at hnear
  rw [edgeChart_coe hs g j ⟨f, x', i, rfl, hnear, hie⟩, faceChart_coe hs f hpos', hφu,
    edgeChartMap_mk, edgeChartFun_of_nearSide hnear hie,
    sidePoint_sideCoord 0 (idealTriangle_sum x'.2 0)]

/-- Two charts of the atlas differ, near a common point of their sources, by an affine map of the
plane with linear part of positive determinant. -/
theorem exists_isPosAffine_chart (hs : SideLeTwo side)
    {c c' : OpenPartialHomeomorph (IdealRealization side) (EuclideanHalfSpace 2)}
    (hc : c ∈ atlasSet hs) (hc' : c' ∈ atlasSet hs) {z : IdealRealization side}
    (hz : z ∈ c.source) (hz' : z ∈ c'.source) :
    ∃ φ, IsPosAffine φ ∧ ∀ᶠ z' in 𝓝 z, (c' z').1 = φ (c z').1 := by
  rcases hc with ⟨f, rfl⟩ | ⟨f, k, rfl⟩ <;> rcases hc' with ⟨f', rfl⟩ | ⟨f', k', rfl⟩
  · have hff : f' = f := by
      obtain ⟨x, rfl, hpos⟩ := hz'
      exact eq_of_mk_mem_faceNhd hs hz
    subst hff
    exact ⟨fun u => u, IsPosAffine.id, Filter.Eventually.of_forall fun z' => rfl⟩
  · exact exists_isPosAffine_face_edge hs f f' k' hz hz'
  · obtain ⟨φ, hφ, hev⟩ := exists_isPosAffine_face_edge hs f' f k hz' hz
    obtain ⟨ψ, hψ, hinv⟩ := hφ.exists_leftInverse
    exact ⟨ψ, hψ, hev.mono fun z' h => by rw [h, hinv]⟩
  · have he : side f' k' = side f k := edgeNhd_disjoint hs hz' hz
    by_cases hne : (f', k') = (f, k)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hne
      exact ⟨fun u => u, IsPosAffine.id, Filter.Eventually.of_forall fun z' => rfl⟩
    · refine ⟨fun u => edgeFlip (u - !₂[1, 0]) + !₂[1, 0],
        (isPosAffine_edgeFlip.comp_sub_const _).add_const _, ?_⟩
      filter_upwards [(isOpen_edgeNhd hs (side f k)).mem_nhds hz] with z' hz1
      have hz2 : z' ∈ edgeNhd side (side f' k') := by rw [he]; exact hz1
      rw [edgeChart_coe hs f' k' hz2, edgeChart_coe hs f k hz1, edgeChartMap_partner hs hne he hz1]

/-- The change of coordinates between two charts of the atlas, read in the plane, agrees near
every point of its domain, within the half-plane, with an affine map with linear part of positive
determinant. -/
theorem exists_isPosAffine_transition (hs : SideLeTwo side)
    {c c' : OpenPartialHomeomorph (IdealRealization side) (EuclideanHalfSpace 2)}
    (hc : c ∈ atlasSet hs) (hc' : c' ∈ atlasSet hs) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ (𝓡∂ 2).symm ⁻¹' (c.symm ≫ₕ c').source ∩ range (𝓡∂ 2)) :
    ∃ φ, IsPosAffine φ ∧
      ∀ᶠ u in 𝓝[range (𝓡∂ 2)] v, ((𝓡∂ 2) ∘ (c.symm ≫ₕ c') ∘ (𝓡∂ 2).symm) u = φ u := by
  obtain ⟨hv1, hv2⟩ := hv
  rw [mem_preimage, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hv1
  obtain ⟨hy, hz'⟩ := hv1
  have hz : c.symm ((𝓡∂ 2).symm v) ∈ c.source := c.map_target hy
  obtain ⟨φ, hφ, hev⟩ := exists_isPosAffine_chart hs hc hc' hz hz'
  refine ⟨φ, hφ, ?_⟩
  have hcont : ContinuousAt (fun u => c.symm ((𝓡∂ 2).symm u)) v :=
    (c.continuousAt_symm hy).comp (𝓡∂ 2).continuous_symm.continuousAt
  have h1 : ∀ᶠ u in 𝓝 v, (c' (c.symm ((𝓡∂ 2).symm u))).1 = φ (c (c.symm ((𝓡∂ 2).symm u))).1 :=
    hcont.eventually hev
  have h2 : ∀ᶠ u in 𝓝 v, (𝓡∂ 2).symm u ∈ c.target :=
    (𝓡∂ 2).continuous_symm.continuousAt.eventually (c.open_target.mem_nhds hy)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds h1,
    eventually_nhdsWithin_of_eventually_nhds h2, self_mem_nhdsWithin] with u hu1 hu2 hu3
  have h3 : ((𝓡∂ 2).symm u).1 = u := (𝓡∂ 2).right_inv hu3
  change (c' (c.symm ((𝓡∂ 2).symm u))).1 = φ u
  rw [hu1, c.right_inv hu2, h3]

/-- The glued space of ideal triangles, for a labelling in which no edge is a side three times,
is a manifold with boundary of every class of differentiability, modelled on the half-plane. -/
instance instIsManifold [hs : Fact (SideLeTwo side)] (n : WithTop ℕ∞) :
    IsManifold (𝓡∂ 2) n (IdealRealization side) := by
  refine isManifold_of_contDiffOn (𝓡∂ 2) n _ fun c c' hc hc' v hv => ?_
  obtain ⟨φ, hφ, hev⟩ := exists_isPosAffine_transition hs.out hc hc' hv
  have h : ContDiffWithinAt ℝ n φ (range (𝓡∂ 2)) v := (hφ.contDiff n).contDiffAt.contDiffWithinAt
  exact (h.congr_of_eventuallyEq hev (hev.self_of_nhdsWithin hv.2)).mono inter_subset_right

end IdealRealization

end Surface
