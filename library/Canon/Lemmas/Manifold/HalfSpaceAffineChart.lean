/-
Charts of a manifold with boundary followed by an affine change of the coordinates of the open
half-space.
-/
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Affine changes of coordinates in the interior of a manifold with boundary

A chart of a manifold with boundary takes its values in the half-space of the points of `ℝⁿ`
whose first coordinate is not negative.  Around an interior point the coordinates can be changed
by an affine map of `ℝⁿ`, for instance a permutation of the coordinates followed by a
translation, as long as the new first coordinate is positive: the affine map, restricted to the
points of the open half-space that it sends to the open half-space, is a transformation of the
half-space that belongs to the groupoid of smooth transformations, and a chart of the maximal
atlas followed by a transformation of the groupoid is a chart of the maximal atlas.

## Main results

* `Manifold.trans_mem_maximalAtlas_of_mem_groupoid`: a chart of the maximal atlas followed by a
  transformation of the structure groupoid belongs to the maximal atlas.
* `Manifold.halfSpaceAffine R v`: the map `x ↦ R x + v` as a transformation of the half-space,
  and `Manifold.halfSpaceAffine_mem_contDiffGroupoid`.
* `Manifold.exists_chart_affine`: around a point where a chart `ψ` of the maximal atlas and
  `R ∘ ψ + v` have positive first coordinate there is a chart of the maximal atlas, defined
  inside the domain of `ψ`, with the values `R (ψ y) + v`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- A chart of the maximal atlas followed by a transformation of the structure groupoid belongs
to the maximal atlas. -/
theorem trans_mem_maximalAtlas_of_mem_groupoid {H M : Type*} [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] {G : StructureGroupoid H}
    {φ : OpenPartialHomeomorph M H} (hφ : φ ∈ G.maximalAtlas M) {e : OpenPartialHomeomorph H H}
    (he : e ∈ G) : φ.trans e ∈ G.maximalAtlas M := by
  intro e' he'
  obtain ⟨h1, h2⟩ := hφ e' he'
  constructor
  · rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc]
    exact G.trans (G.symm he) h1
  · rw [← OpenPartialHomeomorph.trans_assoc]
    exact G.trans h2 he

variable {n : ℕ} [NeZero n]

/-- The affine map `x ↦ R x + v` of `ℝⁿ`, for a linear equivalence `R` and a vector `v`,
restricted to the points with positive first coordinate whose image has positive first
coordinate, as a transformation of the half-space. -/
def halfSpaceAffine (R : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) :
    OpenPartialHomeomorph (EuclideanHalfSpace n) (EuclideanHalfSpace n) where
  toFun z := (𝓡∂ n).symm (R z.1 + v)
  invFun w := (𝓡∂ n).symm (R.symm (w.1 - v))
  source := {z | 0 < z.1 0 ∧ 0 < (R z.1 + v) 0}
  target := {w | 0 < w.1 0 ∧ 0 < (R.symm (w.1 - v)) 0}
  map_source' z hz := by
    have h : ((𝓡∂ n).symm (R z.1 + v)).1 = R z.1 + v :=
      (𝓡∂ n).right_inv (by rw [range_modelWithCornersEuclideanHalfSpace]; exact hz.2.le)
    change 0 < ((𝓡∂ n).symm (R z.1 + v)).1 0 ∧
      0 < (R.symm (((𝓡∂ n).symm (R z.1 + v)).1 - v)) 0
    rw [h, add_sub_cancel_right, R.symm_apply_apply]
    exact ⟨hz.2, hz.1⟩
  map_target' w hw := by
    have h : ((𝓡∂ n).symm (R.symm (w.1 - v))).1 = R.symm (w.1 - v) :=
      (𝓡∂ n).right_inv (by rw [range_modelWithCornersEuclideanHalfSpace]; exact hw.2.le)
    change 0 < ((𝓡∂ n).symm (R.symm (w.1 - v))).1 0 ∧
      0 < (R ((𝓡∂ n).symm (R.symm (w.1 - v))).1 + v) 0
    rw [h, R.apply_symm_apply, sub_add_cancel]
    exact ⟨hw.2, hw.1⟩
  left_inv' z hz := by
    have h : ((𝓡∂ n).symm (R z.1 + v)).1 = R z.1 + v :=
      (𝓡∂ n).right_inv (by rw [range_modelWithCornersEuclideanHalfSpace]; exact hz.2.le)
    change (𝓡∂ n).symm (R.symm (((𝓡∂ n).symm (R z.1 + v)).1 - v)) = z
    rw [h, add_sub_cancel_right, R.symm_apply_apply]
    exact (𝓡∂ n).left_inv z
  right_inv' w hw := by
    have h : ((𝓡∂ n).symm (R.symm (w.1 - v))).1 = R.symm (w.1 - v) :=
      (𝓡∂ n).right_inv (by rw [range_modelWithCornersEuclideanHalfSpace]; exact hw.2.le)
    change (𝓡∂ n).symm (R ((𝓡∂ n).symm (R.symm (w.1 - v))).1 + v) = w
    rw [h, R.apply_symm_apply, sub_add_cancel]
    exact (𝓡∂ n).left_inv w
  open_source := by
    have h1 : Continuous fun z : EuclideanHalfSpace n => z.1 0 :=
      (continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)
    have h2 : Continuous fun z : EuclideanHalfSpace n => (R z.1 + v) 0 :=
      (continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp
        ((R.continuous.comp continuous_subtype_val).add continuous_const))
    exact (isOpen_lt continuous_const h1).inter (isOpen_lt continuous_const h2)
  open_target := by
    have h1 : Continuous fun w : EuclideanHalfSpace n => w.1 0 :=
      (continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)
    have h2 : Continuous fun w : EuclideanHalfSpace n => (R.symm (w.1 - v)) 0 :=
      (continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp
        (R.symm.continuous.comp (continuous_subtype_val.sub continuous_const)))
    exact (isOpen_lt continuous_const h1).inter (isOpen_lt continuous_const h2)
  continuousOn_toFun := ((𝓡∂ n).continuous_symm.comp
    ((R.continuous.comp continuous_subtype_val).add continuous_const)).continuousOn
  continuousOn_invFun := ((𝓡∂ n).continuous_symm.comp
    (R.symm.continuous.comp (continuous_subtype_val.sub continuous_const))).continuousOn

/-- A point of the half-space lies in the domain of `halfSpaceAffine R v` exactly when its first
coordinate and the first coordinate of its image under `x ↦ R x + v` are positive. -/
theorem mem_halfSpaceAffine_source {R : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n)} {z : EuclideanHalfSpace n} :
    z ∈ (halfSpaceAffine R v).source ↔ 0 < z.1 0 ∧ 0 < (R z.1 + v) 0 :=
  Iff.rfl

/-- On its domain, `halfSpaceAffine R v` is the map `x ↦ R x + v`. -/
theorem coe_halfSpaceAffine_apply {R : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n)} {z : EuclideanHalfSpace n}
    (hz : z ∈ (halfSpaceAffine R v).source) : (halfSpaceAffine R v z).1 = R z.1 + v :=
  (𝓡∂ n).right_inv (by rw [range_modelWithCornersEuclideanHalfSpace]; exact hz.2.le)

/-- The inverse of `halfSpaceAffine R v` is `halfSpaceAffine R⁻¹ (-R⁻¹ v)`. -/
theorem halfSpaceAffine_symm (R : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) :
    (halfSpaceAffine R v).symm = halfSpaceAffine R.symm (-R.symm v) := by
  have h1 : ∀ w : EuclideanSpace ℝ (Fin n), R.symm (w - v) = R.symm w + -R.symm v := fun w => by
    rw [map_sub, sub_eq_add_neg]
  have h2 : ∀ z : EuclideanSpace ℝ (Fin n), R.symm.symm (z - -R.symm v) = R z + v := fun z => by
    rw [sub_neg_eq_add, ContinuousLinearEquiv.symm_symm, map_add, R.apply_symm_apply]
  refine OpenPartialHomeomorph.ext _ _ (fun w => ?_) (fun z => ?_) ?_
  · change (𝓡∂ n).symm (R.symm (w.1 - v)) = (𝓡∂ n).symm (R.symm w.1 + -R.symm v)
    rw [h1]
  · change (𝓡∂ n).symm (R z.1 + v) = (𝓡∂ n).symm (R.symm.symm (z.1 - -R.symm v))
    rw [h2]
  · ext w
    change (0 < w.1 0 ∧ 0 < (R.symm (w.1 - v)) 0) ↔ (0 < w.1 0 ∧ 0 < (R.symm w.1 + -R.symm v) 0)
    rw [h1]

/-- The affine map `x ↦ R x + v` between parts of the open half-space is smooth on its
domain. -/
theorem contDiffOn_halfSpaceAffine (R : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) :
    ContDiffOn ℝ ∞ ((𝓡∂ n) ∘ halfSpaceAffine R v ∘ (𝓡∂ n).symm)
      ((𝓡∂ n).symm ⁻¹' (halfSpaceAffine R v).source ∩ range (𝓡∂ n)) := by
  have hA : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin n) => R x + v :=
    R.contDiff.add contDiff_const
  refine hA.contDiffOn.congr fun x hx => ?_
  have hx1 : ((𝓡∂ n).symm x).1 = x := (𝓡∂ n).right_inv hx.2
  change (halfSpaceAffine R v ((𝓡∂ n).symm x)).1 = R x + v
  rw [coe_halfSpaceAffine_apply hx.1, hx1]

/-- The affine map `x ↦ R x + v` between parts of the open half-space belongs to the groupoid
of smooth transformations of the half-space. -/
theorem halfSpaceAffine_mem_contDiffGroupoid
    (R : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) : halfSpaceAffine R v ∈ contDiffGroupoid ∞ (𝓡∂ n) := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  refine ⟨contDiffOn_halfSpaceAffine R v, ?_⟩
  have hs : (halfSpaceAffine R v).target = (halfSpaceAffine R.symm (-R.symm v)).source := by
    rw [← OpenPartialHomeomorph.symm_source, halfSpaceAffine_symm]
  rw [halfSpaceAffine_symm, hs]
  exact contDiffOn_halfSpaceAffine R.symm (-R.symm v)

/-- **Affine changes of coordinates at interior points.**  Let `ψ` be a chart of the maximal
atlas of a manifold with boundary, `R` a linear equivalence of `ℝⁿ` and `v` a vector.  Around a
point `x` of the domain of `ψ` where the first coordinates of `ψ x` and of `R (ψ x) + v` are
positive there is a chart of the maximal atlas, defined inside the domain of `ψ`, whose value at
a point `y` is `R (ψ y) + v`. -/
theorem exists_chart_affine {W : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace n) W]
    {ψ : OpenPartialHomeomorph W (EuclideanHalfSpace n)}
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ n) ∞ W)
    (R : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) {x : W} (hx : x ∈ ψ.source) (h0 : 0 < (ψ x).1 0)
    (h1 : 0 < (R (ψ x).1 + v) 0) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡∂ n) ∞ W, x ∈ φ.source ∧ φ.source ⊆ ψ.source ∧
      ∀ y ∈ φ.source, (φ y).1 = R (ψ y).1 + v := by
  refine ⟨ψ.trans (halfSpaceAffine R v),
    trans_mem_maximalAtlas_of_mem_groupoid hψ (halfSpaceAffine_mem_contDiffGroupoid R v),
    ⟨hx, h0, h1⟩, fun y hy => hy.1, fun y hy => ?_⟩
  exact coe_halfSpaceAffine_apply hy.2

end Manifold
