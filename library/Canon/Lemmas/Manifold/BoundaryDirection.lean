import Canon.Lemmas.Manifold.PointEmbedding
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.LinearAlgebra.Orientation

/-!
# Directions at the boundary of the half-space and of the unit interval

Which vectors leave a manifold with boundary, computed in coordinates for two models: the
half-space `Hⁿ = {x₁ ≥ 0}`, and the closed interval `[0, 1]` at its left end point `⊥ = 0`, read
in the chart `t ↦ t` at that point. The file also holds the orientations of bases of the line and
of the plane used to orient these models: a basis of the line is oriented like the coordinate
vector `e₁` exactly when its vector has a positive coordinate, and a basis of the plane like
`(e₁, e₂)` exactly when its determinant is positive.
-/

open scoped Manifold Topology
open Set Module

namespace Manifold.BoundaryDirection

/-- On the half-space `Hⁿ = {x₁ ≥ 0}`, the ray from `x` in the direction `w` leaves the model
half-space at once exactly when `x` lies on the boundary `x₁ = 0` and the first coordinate of `w`
is negative. -/
theorem eventually_notMem_range_halfSpace_iff {n : ℕ} [NeZero n] (x : EuclideanHalfSpace n)
    (w : EuclideanSpace ℝ (Fin n)) :
    (∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt (𝓡∂ n) x x + t • w ∉ range (𝓡∂ n)) ↔
      x.1 0 = 0 ∧ w 0 < 0 := by
  have hx : 0 ≤ x.1 0 := x.2
  show (∀ᶠ t in 𝓝[>] (0 : ℝ), x.1 + t • w ∉ range (𝓡∂ n)) ↔ _
  rw [range_modelWithCornersEuclideanHalfSpace]
  simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, not_le]
  constructor
  · intro h
    have h0 : x.1 0 = 0 := by
      by_contra hne
      have hpos : 0 < x.1 0 := lt_of_le_of_ne hx (Ne.symm hne)
      by_cases hw : 0 ≤ w 0
      · obtain ⟨t, ht, ht'⟩ := (h.and self_mem_nhdsWithin).exists
        have := mul_nonneg (le_of_lt ht') hw
        linarith
      · have hw' : 0 < -w 0 := by linarith
        obtain ⟨t, ht, ht'⟩ := (h.and (Ioo_mem_nhdsGT (div_pos hpos hw'))).exists
        have h1 : t * (-w 0) < x.1 0 := (lt_div_iff₀ hw').1 ht'.2
        linarith
    refine ⟨h0, ?_⟩
    by_contra hw
    obtain ⟨t, ht, ht'⟩ := (h.and self_mem_nhdsWithin).exists
    have := mul_nonneg (le_of_lt ht') (not_lt.1 hw)
    linarith
  · rintro ⟨h0, hw⟩
    refine eventually_nhdsWithin_of_forall fun t ht => ?_
    rw [h0, zero_add]
    exact mul_neg_of_pos_of_neg ht hw

/-- The connected component of the left end point in the boundary `{0, 1}` of `[0, 1]` is the end
point alone. -/
theorem connectedComponentIn_boundary_Icc_bot :
    connectedComponentIn ((𝓡∂ 1).boundary (Icc (0 : ℝ) 1)) ⊥ ⊆ {⊥} := by
  intro z hz
  have hsub : connectedComponentIn ((𝓡∂ 1).boundary (Icc (0 : ℝ) 1)) ⊥ ⊆ {⊥, ⊤} :=
    (connectedComponentIn_subset _ _).trans boundary_Icc.subset
  rcases hsub hz with h | h
  · exact h
  · exfalso
    have hbot : (⊥ : Icc (0 : ℝ) 1) ∈ connectedComponentIn ((𝓡∂ 1).boundary (Icc (0 : ℝ) 1)) ⊥ :=
      mem_connectedComponentIn (by rw [boundary_Icc]; exact mem_insert _ _)
    have hpre : IsPreconnected (connectedComponentIn ((𝓡∂ 1).boundary (Icc (0 : ℝ) 1)) ⊥) :=
      isPreconnected_connectedComponentIn
    have hmid := hpre.Icc_subset hbot hz
      (show (⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1) ∈ Icc ⊥ z from
        ⟨bot_le, h ▸ le_top⟩)
    rcases hsub hmid with h1 | h1
    · have := congrArg Subtype.val h1
      norm_num at this
    · have := congrArg Subtype.val h1
      norm_num at this

/-- In the chart at the left end point of `[0, 1]`, the ray from the end point in the direction
`w` leaves the model half-line at once exactly when the coordinate of `w` is negative. -/
theorem eventually_notMem_range_iff (w : EuclideanSpace ℝ (Fin 1)) :
    (∀ᶠ t in 𝓝[>] (0 : ℝ),
      extChartAt (𝓡∂ 1) (⊥ : Icc (0 : ℝ) 1) ⊥ + t • w ∉ range (𝓡∂ 1)) ↔ w 0 < 0 := by
  have h0 : extChartAt (𝓡∂ 1) (⊥ : Icc (0 : ℝ) 1) ⊥ = 0 := by
    rw [extChartAt, Icc_chartedSpaceChartAt_of_le_top (by simp)]
    exact IccLeftChart_extend_bot
  rw [h0, range_modelWithCornersEuclideanHalfSpace]
  simp only [zero_add, mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul, not_le]
  constructor
  · intro h
    obtain ⟨t, ht, ht'⟩ := (h.and self_mem_nhdsWithin).exists
    by_contra hw
    exact absurd ht (not_lt.2 (mul_nonneg (le_of_lt ht') (not_lt.1 hw)))
  · intro hw
    exact eventually_nhdsWithin_of_forall fun t ht => mul_neg_of_pos_of_neg ht hw

/-- The coordinate basis `e₁` of the tangent line of a `1`-manifold. -/
noncomputable def stdLine : Basis (Fin 1) ℝ (EuclideanSpace ℝ (Fin 1)) :=
  (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis

/-- The vector of the basis `stdLine` is the coordinate vector `e₁`. -/
theorem stdLine_apply (i : Fin 1) : stdLine i = EuclideanSpace.single 0 1 := by
  obtain rfl : i = 0 := Subsingleton.elim i 0
  simp [stdLine]

/-- A basis of the line is oriented like `e₁` exactly when its vector has a positive
coordinate. -/
theorem orientation_eq_stdLine_iff (c : Basis (Fin 1) ℝ (EuclideanSpace ℝ (Fin 1))) :
    c.orientation = stdLine.orientation ↔ 0 < c 0 0 := by
  rw [eq_comm, Basis.orientation_eq_iff_det_pos, Basis.det_apply, Matrix.det_fin_one]
  simp [stdLine, Basis.toMatrix_apply]

/-- A basis of the line is oriented against `e₁` exactly when its vector has a negative
coordinate. -/
theorem orientation_eq_neg_stdLine_iff (c : Basis (Fin 1) ℝ (EuclideanSpace ℝ (Fin 1))) :
    c.orientation = -stdLine.orientation ↔ c 0 0 < 0 := by
  have h1 := orientation_eq_stdLine_iff c
  have hne : c 0 0 ≠ 0 := by
    intro h0
    refine c.ne_zero 0 (PiLp.ext fun i => ?_)
    obtain rfl : i = 0 := Subsingleton.elim i 0
    exact h0
  rcases c.orientation.eq_or_eq_neg stdLine.orientation (by simp) with h | h
  · have hpos := h1.1 h
    exact ⟨fun h' => absurd (h.symm.trans h') (Module.Ray.ne_neg_self _), fun hlt =>
      absurd hpos (not_lt.2 hlt.le)⟩
  · exact ⟨fun _ => lt_of_le_of_ne (not_lt.1 fun hpos => Module.Ray.ne_neg_self _
      ((h1.2 hpos).symm.trans h)) hne, fun _ => h⟩

/-- The basis `-e₁` of the tangent line. -/
noncomputable def negLine : Basis (Fin 1) ℝ (EuclideanSpace ℝ (Fin 1)) :=
  stdLine.unitsSMul fun _ => -1

/-- The vector of the basis `negLine` is `-e₁`. -/
theorem negLine_apply (i : Fin 1) : negLine i = -EuclideanSpace.single 0 1 := by
  simp [negLine, Basis.unitsSMul_apply, stdLine_apply]

/-- The bases `negLine` and `stdLine` have opposite orientations. -/
theorem orientation_negLine : negLine.orientation = -stdLine.orientation := by
  rw [orientation_eq_neg_stdLine_iff, negLine_apply]
  simp

/-- The coordinate basis `(e₁, e₂)` of the plane. -/
noncomputable def stdPlane : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  PiLp.basisFun 2 ℝ (Fin 2)

/-- In the coordinate basis of the plane, the determinant of the vectors `v 0`, `v 1` is `v 0 0 * v
1 1 - v 1 0 * v 0 1`. -/
theorem stdPlane_det (v : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    stdPlane.det v = v 0 0 * v 1 1 - v 1 0 * v 0 1 := by
  simp [stdPlane, Basis.det_apply, Matrix.det_fin_two, Basis.toMatrix_apply]

/-- A basis of the plane is oriented like `(e₁, e₂)` exactly when its determinant is positive. -/
theorem orientation_eq_stdPlane_iff (c : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) :
    c.orientation = stdPlane.orientation ↔ 0 < c 0 0 * c 1 1 - c 1 0 * c 0 1 := by
  rw [eq_comm, Basis.orientation_eq_iff_det_pos, stdPlane_det]

/-- The determinant of a basis of the plane does not vanish. -/
theorem stdPlane_det_ne_zero (c : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) :
    c 0 0 * c 1 1 - c 1 0 * c 0 1 ≠ 0 := by
  rw [← stdPlane_det]
  exact (stdPlane.isUnit_det c).ne_zero

/-- Two vectors of the plane with nonzero determinant, as a basis. -/
noncomputable def planeBasis (v : Fin 2 → EuclideanSpace ℝ (Fin 2))
    (hv : v 0 0 * v 1 1 - v 1 0 * v 0 1 ≠ 0) : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  Basis.mk (stdPlane.is_basis_iff_det.2 (isUnit_iff_ne_zero.2 (by rwa [stdPlane_det]))).1
    (stdPlane.is_basis_iff_det.2 (isUnit_iff_ne_zero.2 (by rwa [stdPlane_det]))).2.ge

/-- The vectors of the basis `planeBasis v hv` are the given vectors `v i`. -/
theorem planeBasis_apply (v : Fin 2 → EuclideanSpace ℝ (Fin 2))
    (hv : v 0 0 * v 1 1 - v 1 0 * v 0 1 ≠ 0) (i : Fin 2) : planeBasis v hv i = v i :=
  Basis.mk_apply _ _ i

end Manifold.BoundaryDirection
