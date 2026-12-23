/-
Planar charts of a surface: the preferred charts at interior points, read in the complex plane.
-/
import Canon.Lemmas.Manifold.Orientation.Sign
import Canon.Lemmas.Topology.PlanarChartSign
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Planar charts of a surface

Let `M` be a manifold whose model vector space is the plane `ℝ²`, with or without boundary.  The
preferred chart at a point `x`, restricted to the interior points of its domain and followed by
the identification of `ℝ²` with `ℂ`, is a homeomorphism between an open subset of `M` and an
open subset of `ℂ`: the planar chart at `x`.  The local sign (`Complex.localSign`) of the change
between two planar charts of a `C¹` surface is the sign of the determinant of the change of
coordinates of the tangent bundle.

## Main definitions and results

* `Manifold.planeToComplex`: the plane `ℝ²` as `ℂ`.
* `Manifold.planarChart I x`: the planar chart at `x`.
* `Manifold.mem_planarChart_source`: its domain consists of the interior points in the domain
  of the preferred chart at `x`.
* `Manifold.localSign_planarChart_mul_det_pos`: the local sign of the change of planar charts
  is the sign of the determinant of `tangentCoordChange`.
-/

open Set Topology
open scoped Manifold

noncomputable section

namespace Manifold

variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The plane `ℝ²` as the complex numbers: the point `(a, b)` is the number `a + b i`. -/
def planeToComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

/-- The planar chart at the point `x` of a surface: the preferred chart at `x`, restricted to
the points of its domain that it maps into the interior of its range, and read in `ℂ`. -/
def planarChart (x : M) : OpenPartialHomeomorph M ℂ where
  toFun y := planeToComplex (extChartAt I x y)
  invFun z := (extChartAt I x).symm (planeToComplex.symm z)
  source := (extChartAt I x).source ∩ extChartAt I x ⁻¹' interior (extChartAt I x).target
  target := planeToComplex.symm ⁻¹' interior (extChartAt I x).target
  map_source' y hy := by
    show planeToComplex.symm (planeToComplex (extChartAt I x y)) ∈
      interior (extChartAt I x).target
    rw [LinearIsometryEquiv.symm_apply_apply]
    exact hy.2
  map_target' z hz := by
    have hz' : planeToComplex.symm z ∈ (extChartAt I x).target := interior_subset hz
    refine ⟨(extChartAt I x).map_target hz', ?_⟩
    show extChartAt I x ((extChartAt I x).symm (planeToComplex.symm z)) ∈
      interior (extChartAt I x).target
    rw [(extChartAt I x).right_inv hz']
    exact hz
  left_inv' y hy := by
    show (extChartAt I x).symm (planeToComplex.symm (planeToComplex (extChartAt I x y))) = y
    rw [LinearIsometryEquiv.symm_apply_apply, (extChartAt I x).left_inv hy.1]
  right_inv' z hz := by
    show planeToComplex (extChartAt I x ((extChartAt I x).symm (planeToComplex.symm z))) = z
    rw [(extChartAt I x).right_inv (interior_subset hz), LinearIsometryEquiv.apply_symm_apply]
  open_source := (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x)
    isOpen_interior
  open_target := isOpen_interior.preimage planeToComplex.symm.continuous
  continuousOn_toFun := planeToComplex.continuous.comp_continuousOn
    ((continuousOn_extChartAt x).mono inter_subset_left)
  continuousOn_invFun := (continuousOn_extChartAt_symm x).comp
    planeToComplex.symm.continuous.continuousOn fun _ hz => interior_subset hz

/-- The planar chart at `x` is the preferred chart at `x` read in `ℂ`. -/
theorem planarChart_apply (x y : M) :
    planarChart I x y = planeToComplex (extChartAt I x y) := rfl

variable {I}

/-- The domain of the planar chart at `x` of a `C¹` surface consists of the interior points of
the surface in the domain of the preferred chart at `x`. -/
theorem mem_planarChart_source [IsManifold I 1 M] {x y : M} :
    y ∈ (planarChart I x).source ↔ y ∈ (chartAt H x).source ∧ I.IsInteriorPoint y := by
  show y ∈ (extChartAt I x).source ∩ extChartAt I x ⁻¹' interior (extChartAt I x).target ↔ _
  rw [extChartAt_source]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (n := 1) one_ne_zero
      (chart_mem_atlas H x) h1).2 h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (n := 1) one_ne_zero
      (chart_mem_atlas H x) h1).1 h2⟩

/-- **The Jacobian of a change of planar charts.**  On a `C¹` surface the local sign of the
change from the planar chart at `x` to the planar chart at `x₀` is, at each point `y` of both
domains, the sign of the determinant of the change of coordinates of the tangent bundle. -/
theorem localSign_planarChart_mul_det_pos [IsManifold I 1 M] {x x₀ y : M}
    (hy : y ∈ (planarChart I x).source) (hy₀ : y ∈ (planarChart I x₀).source) :
    0 < Complex.localSign (planarChart I x₀ ∘ (planarChart I x).symm) (planarChart I x y) *
      (tangentCoordChange I x x₀ y).det := by
  have hyc : y ∈ (chartAt H x).source := (mem_planarChart_source.1 hy).1
  have hyc₀ : y ∈ (chartAt H x₀).source := (mem_planarChart_source.1 hy₀).1
  set z : EuclideanSpace ℝ (Fin 2) := extChartAt I x y with hz
  have hzint : z ∈ interior (range I) :=
    interior_mono (extChartAt_target_subset_range x) hy.2
  -- the change of coordinates is differentiable at the point
  have hT : HasFDerivAt (extChartAt I x₀ ∘ (extChartAt I x).symm) (tangentCoordChange I x x₀ y)
      z :=
    (hasFDerivWithinAt_tangentCoordChange (I := I) (x := x) (y := x₀) (z := y)
      (by simp only [extChartAt_source]; exact ⟨hyc, hyc₀⟩)).hasFDerivAt
      (mem_interior_iff_mem_nhds.1 hzint)
  set L : ℂ →L[ℝ] ℂ :=
    (planeToComplex : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).comp
      ((tangentCoordChange I x x₀ y).comp
        (planeToComplex.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2))) with hL
  have hg : HasFDerivAt (planarChart I x₀ ∘ (planarChart I x).symm) L (planarChart I x y) := by
    have h1 : HasFDerivAt (fun w : ℂ => planeToComplex.symm w)
        (planeToComplex.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)) (planarChart I x y) :=
      (planeToComplex.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).hasFDerivAt
    have h2 : planeToComplex.symm (planarChart I x y) = z := by
      rw [planarChart_apply, LinearIsometryEquiv.symm_apply_apply]
    have hT' : HasFDerivAt (extChartAt I x₀ ∘ (extChartAt I x).symm)
        (tangentCoordChange I x x₀ y) (planeToComplex.symm (planarChart I x y)) := by
      rw [h2]
      exact hT
    have h3 : HasFDerivAt (fun w : ℂ =>
        (extChartAt I x₀ ∘ (extChartAt I x).symm) (planeToComplex.symm w))
        ((tangentCoordChange I x x₀ y).comp
          (planeToComplex.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2))) (planarChart I x y) :=
      hT'.comp (planarChart I x y) h1
    have h4 : HasFDerivAt (fun w : ℂ =>
        planeToComplex ((extChartAt I x₀ ∘ (extChartAt I x).symm) (planeToComplex.symm w)))
        L (planarChart I x y) :=
      (planeToComplex : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).hasFDerivAt.comp
        (planarChart I x y) h3
    exact h4
  have hdet : L.det = (tangentCoordChange I x x₀ y).det :=
    LinearMap.det_conj ((tangentCoordChange I x x₀ y : EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      planeToComplex.toLinearEquiv
  have hne : (tangentCoordChange I x x₀ y).det ≠ 0 :=
    right_ne_zero_of_mul_eq_one (det_tangentCoordChange_mul_det hyc hyc₀)
  -- the change of charts is continuous near the point
  have hmem : planarChart I x y ∈ ((planarChart I x).symm.trans (planarChart I x₀)).source :=
    ⟨(planarChart I x).map_source hy, by
      show (planarChart I x).symm (planarChart I x y) ∈ (planarChart I x₀).source
      rwa [(planarChart I x).left_inv hy]⟩
  have hc : ∀ᶠ w in 𝓝 (planarChart I x y),
      ContinuousAt (planarChart I x₀ ∘ (planarChart I x).symm) w := by
    filter_upwards [((planarChart I x).symm.trans (planarChart I x₀)).open_source.mem_nhds hmem]
      with w hw
    exact ((planarChart I x).symm.trans (planarChart I x₀)).continuousAt hw
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · rw [Complex.localSign_eq_neg_one_of_hasFDerivAt hg (by rwa [hdet])]
    linarith
  · rw [Complex.localSign_eq_one_of_hasFDerivAt hg hc (by rwa [hdet])]
    linarith

end Manifold
