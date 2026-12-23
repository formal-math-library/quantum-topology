/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Lead.SwapChartFace
import Canon.Lemmas.QuantumTrace.Unique.CollarJunction

/-!
# The collar chart of a boundary side of a smooth triangulation

Let the side `k` of the face `f` of a smooth ideal triangulation of an oriented surface lie on a
boundary edge.  About the point of the side at the parameter `t₀` there is an
orientation-preserving half-disc chart of the surface (`Skein.IsOrientedHalfDisc`) which on the
standard half-disc is affine in the collar coordinates of the side: the point `(x₀, x₁)` goes to
the point of the collar line over `t₀ - r * x₁` at the distance `r * x₀` from the side.  So the
segments orthogonal to the boundary in the chart are pieces of collar lines, and the direction of
decreasing `x₁` is the direction in which the side is read.

## Main definitions

* `Skein.planeAffine`, `Skein.planeLinear`: an affine map of the plane and its linear part.
* `Skein.sideChartPlane k t₀ r`: the affine map of the plane which reads the collar coordinates.

## Main statements

* `Skein.exists_isOrientedHalfDisc_collar`: the collar chart.
-/

open scoped Manifold ContDiff Topology
open Set Surface

noncomputable section

namespace Skein

/-! ### Affine maps of the plane -/

/-- The coordinate `i` of the plane, as a continuous linear form. -/
abbrev sideChartCoord (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) i

/-- The affine map `(x₀, x₁) ↦ (a₀ + b₀₀ x₀ + b₀₁ x₁, a₁ + b₁₀ x₀ + b₁₁ x₁)` of the plane. -/
def planeAffine (a₀ a₁ b₀₀ b₀₁ b₁₀ b₁₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[a₀ + b₀₀ * x 0 + b₀₁ * x 1, a₁ + b₁₀ * x 0 + b₁₁ * x 1]

/-- The linear map `(v₀, v₁) ↦ (b₀₀ v₀ + b₀₁ v₁, b₁₀ v₀ + b₁₁ v₁)` of the plane. -/
def planeLinear (b₀₀ b₀₁ b₁₀ b₁₁ : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearMap.smulRight (b₀₀ • sideChartCoord 0 + b₀₁ • sideChartCoord 1)
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
    ContinuousLinearMap.smulRight (b₁₀ • sideChartCoord 0 + b₁₁ • sideChartCoord 1)
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

/-- The derivative of an affine map of the plane is its linear part. -/
theorem hasFDerivAt_planeAffine (a₀ a₁ b₀₀ b₀₁ b₁₀ b₁₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (planeAffine a₀ a₁ b₀₀ b₀₁ b₁₀ b₁₁) (planeLinear b₀₀ b₀₁ b₁₀ b₁₁) x := by
  have hp : ∀ i : Fin 2, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => y i)
      (sideChartCoord i) x := fun i => (sideChartCoord i).hasFDerivAt
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => a₀ + b₀₀ * y 0 + b₀₁ * y 1)
      (b₀₀ • sideChartCoord 0 + b₀₁ • sideChartCoord 1) x :=
    (((hp 0).const_mul b₀₀).const_add a₀).add ((hp 1).const_mul b₀₁)
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => a₁ + b₁₀ * y 0 + b₁₁ * y 1)
      (b₁₀ • sideChartCoord 0 + b₁₁ • sideChartCoord 1) x :=
    (((hp 0).const_mul b₁₀).const_add a₁).add ((hp 1).const_mul b₁₁)
  have e : planeAffine a₀ a₁ b₀₀ b₀₁ b₁₀ b₁₁ = fun y =>
      (a₀ + b₀₀ * y 0 + b₀₁ * y 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (a₁ + b₁₀ * y 0 + b₁₁ * y 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    funext y
    ext i
    fin_cases i <;> simp [planeAffine]
  rw [e]
  exact (h0.smul_const _).add (h1.smul_const _)

/-- The determinant of a linear map of the plane. -/
theorem det_planeLinear (b₀₀ b₀₁ b₁₀ b₁₁ : ℝ) :
    LinearMap.det (planeLinear b₀₀ b₀₁ b₁₀ b₁₁ :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = b₀₀ * b₁₁ - b₀₁ * b₁₀ := by
  rw [HalfPlaneBoundary.det_eq]
  simp [planeLinear]

/-- An affine map of the plane is smooth. -/
theorem contDiff_planeAffine (a₀ a₁ b₀₀ b₀₁ b₁₀ b₁₁ : ℝ) :
    ContDiff ℝ ∞ (planeAffine a₀ a₁ b₀₀ b₀₁ b₁₀ b₁₁) := by
  have hp : ∀ i : Fin 2, ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 2) => y i :=
    fun i => (sideChartCoord i).contDiff
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact (contDiff_const.add (contDiff_const.mul (hp 0))).add (contDiff_const.mul (hp 1))
  · exact (contDiff_const.add (contDiff_const.mul (hp 0))).add (contDiff_const.mul (hp 1))

/-! ### The collar coordinates of a side -/

/-- The affine map of the plane which reads the collar coordinates of the side `k` of the plane
triangle about the point at the parameter `t₀`, at the scale `r`: the point `(x₀, x₁)` goes to
the plane coordinates of the point of the collar line over `t₀ - r * x₁` at the distance
`r * x₀` from the side. -/
def sideChartPlane (k : Fin 3) (t₀ r : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  triangleToPlane (collarPoint k (t₀ - r * x 1) (r * x 0))

/-- The barycentric coordinates of a point of the collar plane map. -/
theorem planeToTriangle_sideChartPlane (k : Fin 3) (t₀ r : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planeToTriangle (sideChartPlane k t₀ r x) = collarPoint k (t₀ - r * x 1) (r * x 0) := by
  funext i
  fin_cases k <;> fin_cases i <;>
    simp [sideChartPlane, planeToTriangle, collarPoint, triangleToPlane]
  all_goals ring

/-- The collar plane map is an affine map whose linear part has the determinant `r ^ 2`. -/
theorem exists_sideChartPlane_eq_planeAffine (k : Fin 3) (t₀ r : ℝ) :
    ∃ a₀ a₁ b₀₀ b₀₁ b₁₀ b₁₁ : ℝ, sideChartPlane k t₀ r = planeAffine a₀ a₁ b₀₀ b₀₁ b₁₀ b₁₁ ∧
      b₀₀ * b₁₁ - b₀₁ * b₁₀ = r ^ 2 := by
  fin_cases k
  · refine ⟨t₀, 0, -r, -r, r, 0, ?_, by ring⟩
    funext x
    ext i
    fin_cases i <;> simp [sideChartPlane, planeAffine, collarPoint, triangleToPlane]
    all_goals ring
  · refine ⟨1 - t₀, t₀, 0, r, -r, -r, ?_, by ring⟩
    funext x
    ext i
    fin_cases i <;> simp [sideChartPlane, planeAffine, collarPoint, triangleToPlane]
    all_goals ring
  · refine ⟨0, 1 - t₀, r, 0, 0, r, ?_, by ring⟩
    funext x
    ext i
    fin_cases i <;> simp [sideChartPlane, planeAffine, collarPoint, triangleToPlane]
    all_goals ring

/-- The collar plane map is injective. -/
theorem sideChartPlane_injective (k : Fin 3) (t₀ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    Function.Injective (sideChartPlane k t₀ r) := by
  intro x y hxy
  have h := congrArg planeToTriangle hxy
  rw [planeToTriangle_sideChartPlane, planeToTriangle_sideChartPlane] at h
  have h2 := congrFun h (k + 2)
  have h0 := congrFun h k
  rw [collarPoint_add_two, collarPoint_add_two] at h2
  rw [collarPoint_self, collarPoint_self] at h0
  have e0 : x 0 = y 0 := mul_left_cancel₀ hr h2
  have e1 : x 1 = y 1 := mul_left_cancel₀ hr (by linarith)
  ext i
  fin_cases i
  · exact e0
  · exact e1

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*}

/-- **The collar chart of a boundary side.**  Let the side `k` of the face `f` of a smooth ideal
triangulation lie on a boundary edge, and let `t₀` be a parameter of the side and `r > 0` a
scale with `8 * r < t₀` and `t₀ + 4 * r < 1`.  There is an orientation-preserving half-disc chart
of the surface which sends the point `(x₀, x₁)` of the standard half-disc to the point of the
face on the collar line over `t₀ - r * x₁`, at the distance `r * x₀` from the side. -/
theorem exists_isOrientedHalfDisc_collar {o : Manifold.Orientation (𝓡∂ 2) S}
    {lam : Surface.IdealTriangulation S F E} (h : lam.IsSmooth (𝓡∂ 2) o) (f : F) (k : Fin 3)
    (hb : lam.IsBoundaryEdge (lam.side f k)) {t₀ r : ℝ} (hr : 0 < r) (h0 : 8 * r < t₀)
    (h1 : t₀ + 4 * r < 1) :
    ∃ ψ : EuclideanHalfSpace 2 → S, IsOrientedHalfDisc o ψ ∧
      ∀ x ∈ standardHalfDisc,
        ∃ hx : collarPoint k (t₀ - r * x.1 1) (r * x.1 0) ∈ idealTriangle,
          ψ x = lam.faceMap f ⟨collarPoint k (t₀ - r * x.1 1) (r * x.1 0), hx⟩ := by
  obtain ⟨a₀, a₁, b₀₀, b₀₁, b₁₀, b₁₁, hΨ, hdet⟩ := exists_sideChartPlane_eq_planeAffine k t₀ r
  have key : ∀ k i : Fin 3, i = k ∨ i = k + 1 ∨ i = k + 2 := by decide
  -- the collar coordinates of the points of the half-square
  have hbd : ∀ x ∈ swapSquare, 0 < t₀ - r * x 1 ∧ t₀ - r * x 1 < 1 ∧ 0 ≤ r * x 0 ∧
      r * x 0 < t₀ - r * x 1 := by
    rintro x ⟨hx0, hx4, hx1⟩
    have h3 := abs_le.1 hx1
    have e1 : r * x 1 ≤ r * 4 := mul_le_mul_of_nonneg_left h3.2 hr.le
    have e2 : r * (-4) ≤ r * x 1 := mul_le_mul_of_nonneg_left h3.1 hr.le
    have e3 : r * x 0 ≤ r * 4 := mul_le_mul_of_nonneg_left hx4 hr.le
    exact ⟨by linarith, by linarith, mul_nonneg hr.le hx0, by linarith⟩
  have hmem : ∀ x ∈ swapSquare, planeToTriangle (sideChartPlane k t₀ r x) ∈ idealTriangle := by
    intro x hx
    obtain ⟨e1, e2, e3, e4⟩ := hbd x hx
    rw [planeToTriangle_sideChartPlane]
    exact collarPoint_mem_idealTriangle k e1 e2 e3 e4.le
  obtain ⟨ψ, hψ, hψf⟩ := exists_isOrientedHalfDisc_of_planeMap_of_isBoundaryEdge h f k hb
    (Ψ := sideChartPlane k t₀ r) (hΨ ▸ (contDiff_planeAffine _ _ _ _ _ _).contDiffOn)
    (fun x _ => ⟨planeLinear b₀₀ b₀₁ b₁₀ b₁₁,
      hΨ ▸ (hasFDerivAt_planeAffine _ _ _ _ _ _ x).hasFDerivWithinAt, by
        rw [det_planeLinear, hdet]
        positivity⟩)
    (sideChartPlane_injective k t₀ hr.ne').injOn hmem
    (fun x _ hx0 => by
      rw [planeToTriangle_sideChartPlane, collarPoint_add_two, hx0, mul_zero])
    (fun x hx hx0 i => by
      obtain ⟨e1, e2, e3, e4⟩ := hbd x hx
      rw [planeToTriangle_sideChartPlane]
      rcases key k i with rfl | rfl | rfl
      · rw [collarPoint_self]
        linarith
      · rw [collarPoint_add_one]
        linarith
      · rw [collarPoint_add_two]
        exact mul_pos hr hx0)
  refine ⟨ψ, hψ, fun x hx => ?_⟩
  obtain ⟨hx', e⟩ := hψf x hx
  have e' := planeToTriangle_sideChartPlane k t₀ r x.1
  exact ⟨e' ▸ hx', e.trans (congrArg (lam.faceMap f) (Subtype.ext e'))⟩

end Skein
