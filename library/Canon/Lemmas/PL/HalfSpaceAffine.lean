/-
Coordinatewise affine homeomorphisms of Euclidean half-spaces.
-/
import Canon.PL.Groupoid
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Determinant

/-!
# Coordinatewise affine maps of Euclidean space and of the half-space

The affine map `x ↦ (d i * x i + v i)ᵢ` of `EuclideanSpace ℝ (Fin n)`, its determinant
`∏ i, d i`, and, when `d 0 = 1`, `v 0 = 0` and no `d i` vanishes, the homeomorphism that it
induces on the closed half-space `EuclideanHalfSpace n`.  These homeomorphisms (translations along
the boundary, reflections in coordinate hyperplanes that cross the boundary) belong to the
piecewise-linear groupoid and serve as explicit charts in tests: a chart of a maximal atlas
followed by a member of the structure groupoid is again a chart of the maximal atlas
(`PL.trans_mem_maximalAtlas`).
-/

namespace PL

open scoped Manifold
open Set Filter Topology

section Diag

variable {n : ℕ}

/-- The affine map of Euclidean space that multiplies the `i`-th coordinate by `d i` and then
translates by `v`. -/
noncomputable def diagAffine (d : Fin n → ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (Matrix.toLpLin 2 2 (Matrix.diagonal d)).toAffineMap + AffineMap.const ℝ _ v

/-- The coordinates of the image of a point under a coordinatewise affine map. -/
theorem diagAffine_apply (d : Fin n → ℝ) (v x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    diagAffine d v x i = d i * x i + v i := by
  simp [diagAffine, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]

/-- The linear part of a coordinatewise affine map is the diagonal linear map. -/
theorem diagAffine_linear (d : Fin n → ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    (diagAffine d v).linear = Matrix.toLpLin 2 2 (Matrix.diagonal d) := by
  simp [diagAffine]

/-- The determinant of a coordinatewise affine map is the product of its factors. -/
theorem det_diagAffine_linear (d : Fin n → ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    LinearMap.det (diagAffine d v).linear = ∏ i, d i := by
  rw [diagAffine_linear, Matrix.toLpLin_eq_toLin, LinearMap.det_toLin, Matrix.det_diagonal]

/-- Coordinatewise affine maps are continuous. -/
theorem continuous_diagAffine (d : Fin n → ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    Continuous (diagAffine d v) :=
  (diagAffine d v).continuous_of_finiteDimensional

/-- The coordinatewise affine map with the inverse factors that undoes `diagAffine d v`. -/
noncomputable def diagAffineInv (d : Fin n → ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n) :=
  diagAffine (fun i => (d i)⁻¹) (WithLp.toLp 2 fun i => -((d i)⁻¹ * v i))

/-- The coordinates of the image of a point under the inverse map. -/
theorem diagAffineInv_apply (d : Fin n → ℝ) (v y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    diagAffineInv d v y i = (d i)⁻¹ * (y i - v i) := by
  rw [diagAffineInv, diagAffine_apply]
  simp
  ring

/-- The inverse map undoes the coordinatewise affine map when no factor vanishes. -/
theorem diagAffineInv_diagAffine (d : Fin n → ℝ) (v x : EuclideanSpace ℝ (Fin n))
    (hd : ∀ i, d i ≠ 0) : diagAffineInv d v (diagAffine d v x) = x := by
  ext i
  rw [diagAffineInv_apply, diagAffine_apply]
  field_simp [hd i]
  ring

/-- The coordinatewise affine map undoes its inverse map when no factor vanishes. -/
theorem diagAffine_diagAffineInv (d : Fin n → ℝ) (v y : EuclideanSpace ℝ (Fin n))
    (hd : ∀ i, d i ≠ 0) : diagAffine d v (diagAffineInv d v y) = y := by
  ext i
  rw [diagAffine_apply, diagAffineInv_apply]
  field_simp [hd i]
  ring

variable [NeZero n]

/-- A coordinatewise affine map with `d 0 = 1` and `v 0 = 0` keeps the coordinate `x 0`. -/
theorem diagAffine_apply_zero (d : Fin n → ℝ) (v x : EuclideanSpace ℝ (Fin n)) (hd0 : d 0 = 1)
    (hv0 : v 0 = 0) : diagAffine d v x 0 = x 0 := by
  rw [diagAffine_apply, hd0, hv0, one_mul, add_zero]

/-- The inverse of a coordinatewise affine map with `d 0 = 1` and `v 0 = 0` keeps the coordinate
`x 0`. -/
theorem diagAffineInv_apply_zero (d : Fin n → ℝ) (v y : EuclideanSpace ℝ (Fin n)) (hd0 : d 0 = 1)
    (hv0 : v 0 = 0) : diagAffineInv d v y 0 = y 0 := by
  rw [diagAffineInv_apply, hd0, hv0]
  simp

/-- The homeomorphism of the closed half-space `x 0 ≥ 0` that multiplies the `i`-th coordinate by
`d i` and then translates by `v`, for nonzero factors with `d 0 = 1` and a translation vector with
`v 0 = 0`. -/
noncomputable def halfSpaceDiag (d : Fin n → ℝ) (v : EuclideanSpace ℝ (Fin n)) (hd0 : d 0 = 1)
    (hv0 : v 0 = 0) (hd : ∀ i, d i ≠ 0) : EuclideanHalfSpace n ≃ₜ EuclideanHalfSpace n where
  toFun x := ⟨diagAffine d v x.1, (diagAffine_apply_zero d v x.1 hd0 hv0).symm ▸ x.2⟩
  invFun y := ⟨diagAffineInv d v y.1, (diagAffineInv_apply_zero d v y.1 hd0 hv0).symm ▸ y.2⟩
  left_inv x := Subtype.ext (diagAffineInv_diagAffine d v x.1 hd)
  right_inv y := Subtype.ext (diagAffine_diagAffineInv d v y.1 hd)
  continuous_toFun :=
    ((continuous_diagAffine d v).comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((continuous_diagAffine _ _).comp continuous_subtype_val).subtype_mk _

/-- The coordinates of the image of a point of the half-space. -/
theorem halfSpaceDiag_apply (d : Fin n → ℝ) (v : EuclideanSpace ℝ (Fin n)) (hd0 : d 0 = 1)
    (hv0 : v 0 = 0) (hd : ∀ i, d i ≠ 0) (x : EuclideanHalfSpace n) (i : Fin n) :
    (halfSpaceDiag d v hd0 hv0 hd x).1 i = d i * x.1 i + v i :=
  diagAffine_apply d v x.1 i

/-- The coordinatewise affine homeomorphisms of the half-space are piecewise linear. -/
theorem halfSpaceDiag_mem_plGroupoid (d : Fin n → ℝ) (v : EuclideanSpace ℝ (Fin n))
    (hd0 : d 0 = 1) (hv0 : v 0 = 0) (hd : ∀ i, d i ≠ 0) :
    (halfSpaceDiag d v hd0 hv0 hd).toOpenPartialHomeomorph ∈ plGroupoid (𝓡∂ n) := by
  refine ⟨fun x _ => ?_, fun x _ => ?_⟩
  · exact isAffineSelectionAt_of_eventually_eq_affine (diagAffine d v)
      (Eventually.of_forall fun y => rfl)
  · exact isAffineSelectionAt_of_eventually_eq_affine (diagAffineInv d v)
      (Eventually.of_forall fun y => rfl)

end Diag

section Charts

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]

/-- A chart of the maximal atlas of a structure groupoid, followed by a member of the groupoid,
is a chart of the maximal atlas. -/
theorem trans_mem_maximalAtlas {G : StructureGroupoid H} {e : OpenPartialHomeomorph M H}
    (he : e ∈ G.maximalAtlas M) {φ : OpenPartialHomeomorph H H} (hφ : φ ∈ G) :
    e ≫ₕ φ ∈ G.maximalAtlas M := by
  rw [mem_maximalAtlas_iff]
  intro e' he'
  obtain ⟨h1, h2⟩ := mem_maximalAtlas_iff.1 he e' he'
  constructor
  · rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc]
    exact G.trans (G.symm hφ) h1
  · rw [← OpenPartialHomeomorph.trans_assoc]
    exact G.trans h2 hφ

end Charts

end PL
