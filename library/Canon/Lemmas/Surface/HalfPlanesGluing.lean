/-
Two closed half-planes glued along their boundary lines to a plane.
-/
import Canon.Manifold.Orientation.Sum
import Canon.Manifold.ModelChange
import Canon.Lemmas.Manifold.DoubleModels
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.OrientationPreserves
import Mathlib.Analysis.Convex.Topology
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.Connected.Clopen

/-!
# Two half-planes glued to a plane

The plane is obtained from two copies of the closed half-plane by gluing their boundary lines:
the first copy is included in the plane, the second one is included and then rotated by a half
turn about the origin, so that the point `(0, t)` of the first boundary line is identified with
the point `(0, -t)` of the second one.  This file collects the facts about this map, about the
inclusion of a closed half-space into Euclidean space and about connected components in a
disjoint union that tests of gluing constructions need.  Nothing here depends on a notion of
gluing.

## Main definitions and results

* `Surface.HalfPlanes.incl`: the inclusion of the closed half-space into Euclidean space; it is
  smooth (`contMDiff_incl`), its differential is the identity (`hasMFDerivAt_incl`) and it
  carries each constant orientation to the same constant orientation (`preserves_incl`).
* `Surface.HalfPlanes.glue`: the gluing map from two closed half-planes onto the plane.  It is
  smooth (`contMDiff_glue`), a closed quotient map (`isClosedMap_glue`, `isQuotientMap_glue`), it
  preserves the constant orientations (`preserves_glue`), and its fibres are described by
  `glue_inl_eq_inl_iff`, `glue_inr_eq_inr_iff` and `glue_inl_eq_inr_iff`.
* `Surface.HalfPlanes.connectedComponentIn_boundary_inl`,
  `Surface.HalfPlanes.connectedComponentIn_boundary_inr`: the two boundary lines are the
  connected components of the boundary of the disjoint union of two closed half-planes.
-/

open scoped Manifold ContDiff
open Set Module

noncomputable section

namespace Surface.HalfPlanes

section Components

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- In a disjoint union, the connected component of a point of the first summand in the union of
a connected subset `A` of the first summand and any subset of the second one is `A`. -/
theorem connectedComponentIn_inl {A : Set X} {B : Set Y} (hA : IsPreconnected A) {x : X}
    (hx : x ∈ A) :
    connectedComponentIn (Sum.inl '' A ∪ Sum.inr '' B : Set (X ⊕ Y)) (Sum.inl x) =
      Sum.inl '' A := by
  have hxF : (Sum.inl x : X ⊕ Y) ∈ (Sum.inl '' A ∪ Sum.inr '' B : Set (X ⊕ Y)) :=
    Or.inl (mem_image_of_mem _ hx)
  refine Subset.antisymm ?_ ?_
  · have h1 : connectedComponentIn (Sum.inl '' A ∪ Sum.inr '' B : Set (X ⊕ Y)) (Sum.inl x) ⊆
        range Sum.inl :=
      isPreconnected_connectedComponentIn.subset_isClopen isClopen_range_inl
        ⟨Sum.inl x, mem_connectedComponentIn hxF, mem_range_self x⟩
    intro z hz
    rcases connectedComponentIn_subset _ _ hz with h | ⟨y, -, rfl⟩
    · exact h
    · obtain ⟨x', hx'⟩ := h1 hz
      exact absurd hx' Sum.inl_ne_inr
  · exact (hA.image _ continuous_inl.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ hx) subset_union_left

/-- In a disjoint union, the connected component of a point of the second summand in the union
of any subset of the first summand and a connected subset `B` of the second one is `B`. -/
theorem connectedComponentIn_inr {A : Set X} {B : Set Y} (hB : IsPreconnected B) {y : Y}
    (hy : y ∈ B) :
    connectedComponentIn (Sum.inl '' A ∪ Sum.inr '' B : Set (X ⊕ Y)) (Sum.inr y) =
      Sum.inr '' B := by
  have hyF : (Sum.inr y : X ⊕ Y) ∈ (Sum.inl '' A ∪ Sum.inr '' B : Set (X ⊕ Y)) :=
    Or.inr (mem_image_of_mem _ hy)
  refine Subset.antisymm ?_ ?_
  · have h1 : connectedComponentIn (Sum.inl '' A ∪ Sum.inr '' B : Set (X ⊕ Y)) (Sum.inr y) ⊆
        range Sum.inr :=
      isPreconnected_connectedComponentIn.subset_isClopen isClopen_range_inr
        ⟨Sum.inr y, mem_connectedComponentIn hyF, mem_range_self y⟩
    intro z hz
    rcases connectedComponentIn_subset _ _ hz with ⟨x, -, rfl⟩ | h
    · obtain ⟨y', hy'⟩ := h1 hz
      exact absurd hy' Sum.inr_ne_inl
    · exact h
  · exact (hB.image _ continuous_inr.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ hy) subset_union_right

/-- A connected component of a closed set is closed. -/
theorem isClosed_connectedComponentIn {F : Set X} (hF : IsClosed F) (x : X) :
    IsClosed (connectedComponentIn F x) := by
  by_cases hx : x ∈ F
  · rw [connectedComponentIn_eq_image hx]
    exact hF.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  · rw [connectedComponentIn_eq_empty hx]
    exact isClosed_empty

end Components

section Inclusion

variable (n : ℕ) [NeZero n]

/-- The inclusion of the closed half-space into Euclidean space. -/
def incl (x : EuclideanHalfSpace n) : EuclideanSpace ℝ (Fin n) := x.val

/-- The inclusion of the closed half-space into Euclidean space is smooth. -/
theorem contMDiff_incl : ContMDiff (𝓡∂ n) (𝓡 n) ∞ (incl n) := by
  rw [← contMDiffOn_univ]
  refine Manifold.contMDiffOn_of_model_eq (Φ := id) (U := univ)
    continuous_subtype_val.continuousOn contDiffOn_id (subset_univ _) fun x _ => rfl

/-- The differential of the inclusion of the closed half-space into Euclidean space is the
identity at every point, boundary points included. -/
theorem hasMFDerivAt_incl (x : EuclideanHalfSpace n) :
    HasMFDerivAt (𝓡∂ n) (𝓡 n) (incl n) x
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) := by
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  have h : HasFDerivWithinAt (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) (range (𝓡∂ n)) ((𝓡∂ n) x) :=
    hasFDerivWithinAt_id _ _
  have key : ∀ z : EuclideanHalfSpace n, incl n ((𝓡∂ n).symm ((𝓡∂ n) z)) = (𝓡∂ n) z := by
    intro z
    rw [(𝓡∂ n).left_inv z]
    rfl
  refine h.congr ?_ ?_
  · rintro y ⟨z, rfl⟩
    simpa [writtenInExtChartAt, chartAt_self_eq] using key z
  · simpa [writtenInExtChartAt, chartAt_self_eq] using key x

/-- The inclusion of the closed half-space into Euclidean space carries each constant orientation
to the same constant orientation. -/
theorem preserves_incl (w : Orientation ℝ (EuclideanSpace ℝ (Fin n))
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))))) :
    (Manifold.Orientation.ofModel (𝓡∂ n) w).Preserves (Manifold.Orientation.ofModel (𝓡 n) w)
      (incl n) := by
  intro x
  refine ⟨LinearEquiv.refl ℝ _, fun v => ?_, ?_⟩
  · rw [(hasMFDerivAt_incl n x).mfderiv]
    rfl
  · refine (Manifold.Orientation.reindex_finCongr_self _ _).trans ?_
    exact DFunLike.congr_fun (_root_.Orientation.map_refl (R := ℝ)
      (M := EuclideanSpace ℝ (Fin n)) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))))) w

/-- The inclusion of the closed half-space into Euclidean space is a closed map. -/
theorem isClosedMap_incl : IsClosedMap (incl n) :=
  (DoubleModels.isClosedEmbedding_halfSpace_val n).isClosedMap

/-- The boundary of the closed half-space is connected: it is a hyperplane. -/
theorem isPreconnected_boundary :
    IsPreconnected ((𝓡∂ n).boundary (EuclideanHalfSpace n)) := by
  rw [DoubleModels.boundary_euclideanHalfSpace,
    ← (DoubleModels.isClosedEmbedding_halfSpace_val n).isInducing.isPreconnected_image]
  have h : ((fun x : EuclideanHalfSpace n => (x.val : EuclideanSpace ℝ (Fin n))) ''
      {x : EuclideanHalfSpace n | x.val 0 = 0}) = {z | z 0 = 0} := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hz
      exact ⟨⟨z, le_of_eq (Eq.symm hz)⟩, hz, rfl⟩
  rw [h]
  have hlin : IsLinearMap ℝ fun z : EuclideanSpace ℝ (Fin n) => z 0 :=
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  exact (convex_hyperplane hlin 0).isPreconnected

end Inclusion

section HalfTurn

/-- The half turn of the plane fixes both orientations of the plane. -/
theorem map_neg_orientation (w : Orientation ℝ (EuclideanSpace ℝ (Fin 2))
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))) :
    Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))
      (LinearEquiv.neg ℝ : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) w = w := by
  rw [Orientation.map_eq_iff_det_pos _ _ (by simp)]
  have h : ((LinearEquiv.neg ℝ : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      (-1 : ℝ) • LinearMap.id := by
    ext v
    simp
  rw [h, LinearMap.det_smul]
  simp

/-- The half turn of the plane carries each constant orientation to itself. -/
theorem preserves_neg (w : Orientation ℝ (EuclideanSpace ℝ (Fin 2))
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))) :
    (Manifold.Orientation.ofModel (𝓡 2) w).Preserves (Manifold.Orientation.ofModel (𝓡 2) w)
      (fun x : EuclideanSpace ℝ (Fin 2) => -x) := by
  have h := Manifold.Orientation.preserves_ofModel_continuousLinearEquiv
    (ContinuousLinearEquiv.neg ℝ : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) w
  have h2 : Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))
      (ContinuousLinearEquiv.neg ℝ :
        EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)).toLinearEquiv w = w :=
    map_neg_orientation w
  rw [h2] at h
  exact h

end HalfTurn

section Glue

/-- The map gluing two closed half-planes to the plane: the first half-plane is included in the
plane, the second one is included and then rotated by a half turn. -/
def glue : EuclideanHalfSpace 2 ⊕ EuclideanHalfSpace 2 → EuclideanSpace ℝ (Fin 2) :=
  Sum.elim (incl 2) (fun x => -incl 2 x)

/-- On the first half-plane the gluing map is the inclusion. -/
theorem glue_inl (x : EuclideanHalfSpace 2) : glue (Sum.inl x) = x.val := rfl

/-- On the second half-plane the gluing map is the inclusion followed by the half turn. -/
theorem glue_inr (x : EuclideanHalfSpace 2) : glue (Sum.inr x) = -x.val := rfl

/-- The gluing map is smooth. -/
theorem contMDiff_glue : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ glue :=
  ContMDiff.sumElim (contMDiff_incl 2) ((contDiff_neg.contMDiff).comp (contMDiff_incl 2))

/-- The second half of the gluing map carries the constant orientation `w` of the half-plane to
the constant orientation `w` of the plane. -/
theorem preserves_neg_incl (w : Orientation ℝ (EuclideanSpace ℝ (Fin 2))
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))) :
    (Manifold.Orientation.ofModel (𝓡∂ 2) w).Preserves (Manifold.Orientation.ofModel (𝓡 2) w)
      (fun x => -incl 2 x) := by
  intro x
  have h1 : MDifferentiable (𝓡 2) (𝓡 2) (fun x : EuclideanSpace ℝ (Fin 2) => -x) :=
    (contDiff_neg (n := ∞)).contMDiff.mdifferentiable (by simp)
  have h2 : MDifferentiable (𝓡∂ 2) (𝓡 2) (incl 2) := (contMDiff_incl 2).mdifferentiable (by simp)
  exact Manifold.Orientation.PreservesAt.comp (g := fun x : EuclideanSpace ℝ (Fin 2) => -x)
    (preserves_neg w _) (preserves_incl 2 w x) (h1 _) (h2 x)

/-- The gluing map carries the constant orientation `w` of both half-planes to the constant
orientation `w` of the plane. -/
theorem preserves_glue (w : Orientation ℝ (EuclideanSpace ℝ (Fin 2))
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))) :
    ((Manifold.Orientation.ofModel (𝓡∂ 2) w).sum
      (Manifold.Orientation.ofModel (𝓡∂ 2) w)).Preserves
        (Manifold.Orientation.ofModel (𝓡 2) w) glue := by
  rw [Manifold.Orientation.preserves_sum_iff]
  exact ⟨preserves_incl 2 w, preserves_neg_incl w⟩

/-- The gluing map is closed. -/
theorem isClosedMap_glue : IsClosedMap glue :=
  IsClosedMap.sumElim (isClosedMap_incl 2)
    ((Homeomorph.neg (EuclideanSpace ℝ (Fin 2))).isClosedMap.comp (isClosedMap_incl 2))

/-- The gluing map is onto. -/
theorem surjective_glue : Function.Surjective glue := by
  intro z
  rcases le_total 0 (z 0) with h | h
  · exact ⟨Sum.inl ⟨z, h⟩, glue_inl _⟩
  · refine ⟨Sum.inr ⟨-z, ?_⟩, ?_⟩
    · simpa using h
    · rw [glue_inr]; simp

/-- The gluing map is a quotient map. -/
theorem isQuotientMap_glue : Topology.IsQuotientMap glue :=
  isClosedMap_glue.isQuotientMap contMDiff_glue.continuous surjective_glue

/-- Two points of the first half-plane have the same image only if they are equal. -/
theorem glue_inl_eq_inl_iff (x y : EuclideanHalfSpace 2) :
    glue (Sum.inl x) = glue (Sum.inl y) ↔ x = y := by
  rw [glue_inl, glue_inl]
  exact Subtype.ext_iff.symm

/-- Two points of the second half-plane have the same image only if they are equal. -/
theorem glue_inr_eq_inr_iff (x y : EuclideanHalfSpace 2) :
    glue (Sum.inr x) = glue (Sum.inr y) ↔ x = y := by
  rw [glue_inr, glue_inr, neg_inj]
  exact Subtype.ext_iff.symm

/-- A point of the first half-plane and a point of the second one have the same image exactly
when both lie on the boundary line and are opposite to each other. -/
theorem glue_inl_eq_inr_iff (x y : EuclideanHalfSpace 2) :
    glue (Sum.inl x) = glue (Sum.inr y) ↔ x.val 0 = 0 ∧ y.val 0 = 0 ∧ y.val 1 = -x.val 1 := by
  rw [glue_inl, glue_inr]
  have hx : 0 ≤ x.val 0 := x.2
  have hy : 0 ≤ y.val 0 := y.2
  constructor
  · intro h
    have h0 : x.val 0 = -y.val 0 := by rw [h]; rfl
    have h1 : x.val 1 = -y.val 1 := by rw [h]; rfl
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h0', h1⟩
    ext i
    fin_cases i
    · change x.val 0 = -y.val 0
      rw [h0, h0', neg_zero]
    · change x.val 1 = -y.val 1
      rw [h1, neg_neg]

end Glue

section Boundary

/-- A point of the closed half-plane is a boundary point exactly when its first coordinate
vanishes. -/
theorem mem_boundary_iff (x : EuclideanHalfSpace 2) :
    x ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ↔ x.val 0 = 0 := by
  rw [DoubleModels.boundary_euclideanHalfSpace]
  rfl

/-- The first boundary line is a connected component of the boundary of the disjoint union of
two closed half-planes. -/
theorem connectedComponentIn_boundary_inl {x : EuclideanHalfSpace 2}
    (hx : x ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) :
    connectedComponentIn ((𝓡∂ 2).boundary (EuclideanHalfSpace 2 ⊕ EuclideanHalfSpace 2))
      (Sum.inl x) = Sum.inl '' (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
  rw [ModelWithCorners.boundary_disjointUnion]
  exact connectedComponentIn_inl (isPreconnected_boundary 2) hx

/-- The second boundary line is a connected component of the boundary of the disjoint union of
two closed half-planes. -/
theorem connectedComponentIn_boundary_inr {x : EuclideanHalfSpace 2}
    (hx : x ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) :
    connectedComponentIn ((𝓡∂ 2).boundary (EuclideanHalfSpace 2 ⊕ EuclideanHalfSpace 2))
      (Sum.inr x) = Sum.inr '' (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
  rw [ModelWithCorners.boundary_disjointUnion]
  exact connectedComponentIn_inr (isPreconnected_boundary 2) hx

/-- The origin of the closed half-plane. -/
def origin : EuclideanHalfSpace 2 := ⟨0, le_refl _⟩

/-- The origin is a boundary point of the closed half-plane. -/
theorem origin_mem_boundary : origin ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) :=
  (mem_boundary_iff origin).2 rfl

/-- The gluing map sends the first boundary line onto the line `x₀ = 0` of the plane. -/
theorem image_glue_inl_boundary :
    glue '' (Sum.inl '' (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) = {z | z 0 = 0} := by
  ext z
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact (mem_boundary_iff x).1 hx
  · intro hz
    exact ⟨_, ⟨⟨z, le_of_eq (Eq.symm hz)⟩, (mem_boundary_iff _).2 hz, rfl⟩, rfl⟩

/-- The gluing map sends the second boundary line onto the line `x₀ = 0` of the plane. -/
theorem image_glue_inr_boundary :
    glue '' (Sum.inr '' (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) = {z | z 0 = 0} := by
  ext z
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have h0 : x.val 0 = 0 := (mem_boundary_iff x).1 hx
    change -x.val 0 = 0
    rw [h0, neg_zero]
  · intro hz
    have hz' : (-z) 0 = 0 := by
      change -z 0 = 0
      rw [hz, neg_zero]
    refine ⟨_, ⟨⟨-z, le_of_eq (Eq.symm hz')⟩, (mem_boundary_iff _).2 hz', rfl⟩, ?_⟩
    rw [glue_inr]
    exact neg_neg z

/-- The gluing map is injective on the first boundary line. -/
theorem injOn_glue_inl : InjOn glue (Sum.inl '' (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) := by
  rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ h
  rw [(glue_inl_eq_inl_iff x y).1 h]

/-- The gluing map is injective on the second boundary line. -/
theorem injOn_glue_inr : InjOn glue (Sum.inr '' (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) := by
  rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ h
  rw [(glue_inr_eq_inr_iff x y).1 h]

/-- Two points with the same image under the gluing map are equal, or one of them lies on the
first boundary line and the other one on the second. -/
theorem eq_or_mem_of_glue_eq {p q : EuclideanHalfSpace 2 ⊕ EuclideanHalfSpace 2}
    (h : glue p = glue q) :
    p = q ∨
      (p ∈ Sum.inl '' (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ∧
        q ∈ Sum.inr '' (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) ∨
      (p ∈ Sum.inr '' (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ∧
        q ∈ Sum.inl '' (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) := by
  rcases p with x | x <;> rcases q with y | y
  · exact Or.inl (congrArg Sum.inl ((glue_inl_eq_inl_iff x y).1 h))
  · obtain ⟨hx, hy, -⟩ := (glue_inl_eq_inr_iff x y).1 h
    exact Or.inr (Or.inl ⟨⟨x, (mem_boundary_iff x).2 hx, rfl⟩, ⟨y, (mem_boundary_iff y).2 hy, rfl⟩⟩)
  · obtain ⟨hy, hx, -⟩ := (glue_inl_eq_inr_iff y x).1 h.symm
    exact Or.inr (Or.inr ⟨⟨x, (mem_boundary_iff x).2 hx, rfl⟩, ⟨y, (mem_boundary_iff y).2 hy, rfl⟩⟩)
  · exact Or.inl (congrArg Sum.inr ((glue_inr_eq_inr_iff x y).1 h))

/-- The origin of the first half-plane is a boundary point of the disjoint union. -/
theorem inl_origin_mem_boundary :
    (Sum.inl origin : EuclideanHalfSpace 2 ⊕ EuclideanHalfSpace 2) ∈
      (𝓡∂ 2).boundary (EuclideanHalfSpace 2 ⊕ EuclideanHalfSpace 2) := by
  rw [ModelWithCorners.boundary_disjointUnion]
  exact Or.inl ⟨origin, origin_mem_boundary, rfl⟩

/-- The origin of the second half-plane is a boundary point of the disjoint union. -/
theorem inr_origin_mem_boundary :
    (Sum.inr origin : EuclideanHalfSpace 2 ⊕ EuclideanHalfSpace 2) ∈
      (𝓡∂ 2).boundary (EuclideanHalfSpace 2 ⊕ EuclideanHalfSpace 2) := by
  rw [ModelWithCorners.boundary_disjointUnion]
  exact Or.inr ⟨origin, origin_mem_boundary, rfl⟩

/-- The two boundary lines of the disjoint union of two closed half-planes are different. -/
theorem inl_boundary_ne_inr_boundary :
    (Sum.inl '' (𝓡∂ 2).boundary (EuclideanHalfSpace 2) :
      Set (EuclideanHalfSpace 2 ⊕ EuclideanHalfSpace 2)) ≠
      Sum.inr '' (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
  intro h
  have h1 : (Sum.inl origin : EuclideanHalfSpace 2 ⊕ EuclideanHalfSpace 2) ∈
      Sum.inl '' (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := ⟨origin, origin_mem_boundary, rfl⟩
  rw [h] at h1
  obtain ⟨y, -, hy⟩ := h1
  exact Sum.inr_ne_inl hy

end Boundary

end Surface.HalfPlanes
