/-
Piecewise-linear atlases: a criterion, and the unit interval.
-/
import Canon.PL.Groupoid
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Piecewise-linear atlases and the unit interval

A charted space is a piecewise-linear manifold as soon as each coordinate change of its atlas is
near every point a selection among finitely many affine maps: the condition on the inverse of a
coordinate change is the same condition for the reversed pair of charts.

Mathlib charts the interval `[0, 1]` by two charts into the half-line `EuclideanHalfSpace 1`:
`z ↦ z` near the left end point and `z ↦ 1 - z` near the right one.  Their coordinate change
`t ↦ 1 - t` is affine, of determinant `-1`, so the interval is a piecewise-linear manifold with
boundary whose two charts are oppositely oriented.
-/

namespace PL

open Set Filter Topology
open scoped Manifold

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {M : Type*} [TopologicalSpace M]

/-- The coordinate change from a chart to itself is the identity on its domain, hence an affine
selection. -/
theorem isAffineSelectionAt_symm_trans_self (I : ModelWithCorners ℝ E H)
    (e : OpenPartialHomeomorph M H) {p : H} (hp : p ∈ (e.symm ≫ₕ e).source) :
    IsAffineSelectionAt I (I ∘ (e.symm ≫ₕ e)) p := by
  refine isAffineSelectionAt_of_eventually_eq_affine (AffineMap.id ℝ E) ?_
  filter_upwards [(e.symm ≫ₕ e).open_source.mem_nhds hp] with q hq
  have hq' : q ∈ e.target := by
    rw [OpenPartialHomeomorph.trans_source] at hq
    exact hq.1
  simp [e.right_inv hq']

/-- A charted space is a piecewise-linear manifold as soon as every coordinate change is, near
every point of its domain, a selection among finitely many affine maps: the condition on the
inverses is the same condition for the reversed pair of charts. -/
theorem hasGroupoid_plGroupoid_of_forall [ChartedSpace H M] (I : ModelWithCorners ℝ E H)
    (h : ∀ e ∈ atlas H M, ∀ e' ∈ atlas H M, ∀ p ∈ (e.symm ≫ₕ e').source,
      IsAffineSelectionAt I (I ∘ (e.symm ≫ₕ e')) p) :
    HasGroupoid M (plGroupoid I) := by
  constructor
  intro e e' he he'
  refine ⟨h e he e' he', fun p hp => ?_⟩
  have hs : (e.symm ≫ₕ e').symm = e'.symm ≫ₕ e := by
    rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
  rw [hs]
  apply h e' he' e he
  rw [← hs]
  exact hp

end General

section Icc

/-- The affine map `v ↦ c - v` of the line `EuclideanSpace ℝ (Fin 1)`, with `c` the constant
vector `1`: the coordinate change between the two charts of the unit interval. -/
noncomputable def flipAffine : EuclideanSpace ℝ (Fin 1) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 1) :=
  AffineMap.const ℝ (EuclideanSpace ℝ (Fin 1)) (WithLp.toLp 2 fun _ => (1 : ℝ)) -
    AffineMap.id ℝ (EuclideanSpace ℝ (Fin 1))

/-- The coordinate of `flipAffine v` is `1 - v i`. -/
theorem flipAffine_apply (v : EuclideanSpace ℝ (Fin 1)) (i : Fin 1) : flipAffine v i = 1 - v i := by
  simp [flipAffine]

/-- The reflection `v ↦ c - v` of the line has determinant `-1`. -/
theorem det_flipAffine_linear : LinearMap.det flipAffine.linear = -1 := by
  have : flipAffine.linear = (-1 : ℝ) • LinearMap.id := by
    ext v
    simp [flipAffine]
  rw [this, LinearMap.det_smul, LinearMap.det_id]
  simp

/-- The two charts of the unit interval are different: only the left one is defined at `0`. -/
theorem IccLeftChart_ne_IccRightChart : IccLeftChart (0 : ℝ) 1 ≠ IccRightChart (0 : ℝ) 1 := by
  intro h
  have h0 : (⟨0, by simp⟩ : Icc (0 : ℝ) 1) ∈ (IccLeftChart (0 : ℝ) 1).source := by
    simp [IccLeftChart]
  rw [h] at h0
  simp [IccRightChart] at h0

/-- Near every point of its domain, the coordinate change from the left chart of the unit interval
to the right one is the reflection `flipAffine`. -/
theorem eventually_IccLeftChart_symm_trans_IccRightChart {p : EuclideanHalfSpace 1}
    (hp : p ∈ ((IccLeftChart (0 : ℝ) 1).symm ≫ₕ IccRightChart (0 : ℝ) 1).source) :
    ∀ᶠ q in 𝓝 p, ((𝓡∂ 1) ∘ ((IccLeftChart (0 : ℝ) 1).symm ≫ₕ IccRightChart (0 : ℝ) 1)) q =
      flipAffine ((𝓡∂ 1) q) := by
  filter_upwards [((IccLeftChart (0 : ℝ) 1).symm ≫ₕ
    IccRightChart (0 : ℝ) 1).open_source.mem_nhds hp] with q hq
  simp only [IccLeftChart, IccRightChart, mfld_simps, mem_ofPred_eq] at hq
  ext i
  rw [flipAffine_apply, Subsingleton.elim i 0]
  simp only [Function.comp_apply, modelWithCornersEuclideanHalfSpace, IccLeftChart, IccRightChart,
    mfld_simps]
  rw [min_eq_left (by linarith [hq.1])]
  ring

/-- Near every point of its domain, the coordinate change from the right chart of the unit
interval to the left one is the reflection `flipAffine`. -/
theorem eventually_IccRightChart_symm_trans_IccLeftChart {p : EuclideanHalfSpace 1}
    (hp : p ∈ ((IccRightChart (0 : ℝ) 1).symm ≫ₕ IccLeftChart (0 : ℝ) 1).source) :
    ∀ᶠ q in 𝓝 p, ((𝓡∂ 1) ∘ ((IccRightChart (0 : ℝ) 1).symm ≫ₕ IccLeftChart (0 : ℝ) 1)) q =
      flipAffine ((𝓡∂ 1) q) := by
  filter_upwards [((IccRightChart (0 : ℝ) 1).symm ≫ₕ
    IccLeftChart (0 : ℝ) 1).open_source.mem_nhds hp] with q hq
  simp only [IccLeftChart, IccRightChart, mfld_simps, mem_ofPred_eq] at hq
  ext i
  rw [flipAffine_apply, Subsingleton.elim i 0]
  simp only [Function.comp_apply, modelWithCornersEuclideanHalfSpace, IccLeftChart, IccRightChart,
    mfld_simps]
  rw [max_eq_left (by linarith [hq.1])]
  ring

/-- The unit interval with Mathlib's two charts is a piecewise-linear manifold with boundary. -/
theorem hasGroupoid_Icc : HasGroupoid (Icc (0 : ℝ) 1) (plGroupoid (𝓡∂ 1)) := by
  refine hasGroupoid_plGroupoid_of_forall (𝓡∂ 1) ?_
  intro e he e' he' p hp
  simp only [atlas] at he he'
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl
  · exact isAffineSelectionAt_symm_trans_self _ _ hp
  · exact isAffineSelectionAt_of_eventually_eq_affine flipAffine
      (eventually_IccLeftChart_symm_trans_IccRightChart hp)
  · exact isAffineSelectionAt_of_eventually_eq_affine flipAffine
      (eventually_IccRightChart_symm_trans_IccLeftChart hp)
  · exact isAffineSelectionAt_symm_trans_self _ _ hp

end Icc

end PL
