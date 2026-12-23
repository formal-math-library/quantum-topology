import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.Manifold.OrientedBoundary
import Canon.Lemmas.Manifold.SpinHalfPlane

/-!
# The edge of the half-plane as an oriented boundary

The closed half-plane `{y | 0 ≤ y 0}` with its standard orientation has the line as its
oriented boundary, by each of the edge maps `x ↦ (0, s x)` with `s ≠ 0`: with the standard
orientation of the line when `s < 0`, and with the reversed one when `s > 0`. The rule is
outward normal first, and the outward vector `(-1, 0)` followed by `(0, -1)` is a positive
basis of the plane.

## Main statements

* `Manifold.Orientation.isBoundary_edge_of_neg`: for `s < 0`, the line with its standard
  orientation is the oriented boundary of the half-plane by `x ↦ (0, s x)`.
* `Manifold.Orientation.isBoundary_neg_edge_of_pos`: for `s > 0`, the line with the reversed
  orientation is the oriented boundary of the half-plane by `x ↦ (0, s x)`.
-/

open scoped Manifold ContDiff
open Module Set

namespace Manifold

namespace HalfPlane

/-- For `s ≠ 0` the linear map `x ↦ (0, s x)` is injective. -/
theorem injective_edgeLinear {s : ℝ} (hs : s ≠ 0) : Function.Injective (edgeLinear s) := by
  intro x y h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  simp only [edgeLinear_apply_one] at h1
  ext i
  fin_cases i
  exact mul_left_cancel₀ hs h1

/-- For `s ≠ 0` the differential of the edge map `x ↦ (0, s x)` is injective at every point. -/
theorem injective_mfderiv_edge {s : ℝ} (hs : s ≠ 0) (x : EuclideanSpace ℝ (Fin 1)) :
    Function.Injective (mfderiv (𝓡 1) (𝓡∂ 2) (edge s) x) := by
  intro v w h
  exact injective_edgeLinear hs ((mfderiv_edge s x v).symm.trans (h.trans (mfderiv_edge s x w)))

/-- The edge map takes its values in the boundary of the half-plane. -/
theorem isBoundaryPoint_edge {s : ℝ} (hs : s ≠ 0) (x : EuclideanSpace ℝ (Fin 1)) :
    (𝓡∂ 2).IsBoundaryPoint (edge s x) := by
  have hx : edge s x ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) :=
    range_edge_eq_boundary hs ▸ mem_range_self x
  exact hx

end HalfPlane

namespace Orientation

/-- The dimension of the plane is one more than that of the line. -/
theorem finrank_line_add_one :
    finrank ℝ (EuclideanSpace ℝ (Fin 1)) + 1 = finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
  rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]

/-- A basis of the line has the standard orientation exactly when the coordinate of its vector
is positive. -/
theorem basis_orientation_eq_euclidean_one_iff
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (EuclideanSpace ℝ (Fin 1)))
    (x : EuclideanSpace ℝ (Fin 1)) :
    b.orientation = (Orientation.euclidean 1).toFun x ↔
      0 < b (Fin.cast HalfPlane.finrank_line.symm 0) 0 := by
  rw [orientation_eq_euclidean_iff b x, Matrix.det_unique]
  rfl

/-- A basis of the line has the reversed orientation exactly when the coordinate of its vector
is negative. -/
theorem orientation_eq_neg_euclidean_one_iff
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (EuclideanSpace ℝ (Fin 1)))
    (x : EuclideanSpace ℝ (Fin 1)) :
    b.orientation = (-Orientation.euclidean 1).toFun x ↔
      b (Fin.cast HalfPlane.finrank_line.symm 0) 0 < 0 := by
  have hne : b (Fin.cast HalfPlane.finrank_line.symm 0) 0 ≠ 0 := by
    intro h0
    have hz : b (Fin.cast HalfPlane.finrank_line.symm 0) = 0 := by
      ext i
      fin_cases i
      exact h0
    exact b.ne_zero _ hz
  have h1 : b.orientation = (-Orientation.euclidean 1).toFun x ↔
      ¬ b.orientation = (Orientation.euclidean 1).toFun x := by
    constructor
    · intro h h'
      exact Module.Ray.ne_neg_self ((Orientation.euclidean 1).toFun x) (h'.symm.trans h)
    · intro h
      have h2 := (b.orientation_ne_iff_eq_neg ((Orientation.euclidean 1).toFun x)).1
        (Ne.symm h)
      have h3 : -(Orientation.euclidean 1).toFun x = b.orientation := by
        rw [h2]
        exact _root_.neg_neg b.orientation
      exact h3.symm
  rw [h1, basis_orientation_eq_euclidean_one_iff b x, not_lt]
  exact ⟨fun h => lt_of_le_of_ne h hne, le_of_lt⟩

/-- The frame made of an outward vector followed by the image of a vector `v` of the line under
the differential of the edge map `x ↦ (0, s x)` is positive for the standard orientation of the
half-plane as soon as `s * v 0 < 0`. -/
theorem orientation_eq_of_edge {s : ℝ} (x : EuclideanSpace ℝ (Fin 1))
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (EuclideanSpace ℝ (Fin 1)))
    (c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2)))
    (hc0 : IsOutwardPointing (𝓡∂ 2) (HalfPlane.edge s x) (c (Fin.cast finrank_line_add_one 0)))
    (hci : ∀ i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1))),
      c (Fin.cast finrank_line_add_one i.succ) =
        mfderiv (𝓡 1) (𝓡∂ 2) (HalfPlane.edge s) x (b i))
    (hneg : s * b (Fin.cast HalfPlane.finrank_line.symm 0) 0 < 0) :
    c.orientation = HalfPlane.orientation.toFun (HalfPlane.edge s x) := by
  have h0 : finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm 0 =
      Fin.cast finrank_line_add_one 0 := Fin.ext rfl
  have h1 : finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm 1 =
      Fin.cast finrank_line_add_one (Fin.cast HalfPlane.finrank_line.symm 0 : Fin _).succ :=
    Fin.ext rfl
  have hν := ((isOutwardPointing_iff_apply_zero_neg _
    (c (Fin.cast finrank_line_add_one 0))).1 hc0).2
  have hw : c (Fin.cast finrank_line_add_one (Fin.cast HalfPlane.finrank_line.symm 0 :
      Fin _).succ) = HalfPlane.edgeLinear s (b (Fin.cast HalfPlane.finrank_line.symm 0)) :=
    (hci _).trans (HalfPlane.mfderiv_edge s _ _)
  change c.orientation = (Orientation.euclidean 2).toFun 0
  rw [orientation_eq_euclidean_iff c 0, Matrix.det_fin_two]
  simp only [Matrix.of_apply]
  rw [h0, h1, hw, HalfPlane.edgeLinear_apply_zero, HalfPlane.edgeLinear_apply_one]
  nlinarith

/-- For `s < 0` the line with its standard orientation is the oriented boundary of the closed
half-plane `{y | 0 ≤ y 0}` with its standard orientation, by the edge map `x ↦ (0, s x)`. -/
theorem isBoundary_edge_of_neg {s : ℝ} (hs : s < 0) :
    (Orientation.euclidean 1).IsBoundary (HalfPlane.edge s) HalfPlane.orientation := by
  refine Orientation.IsBoundary.of_forall_exists_basis
    ((HalfPlane.contMDiff_edge s).of_le (by norm_num)) (HalfPlane.isEmbedding_edge hs.ne)
    (HalfPlane.range_edge_eq_boundary hs.ne) finrank_line_add_one (fun x b hb => ?_)
    (fun h0 => absurd (HalfPlane.finrank_line.symm.trans h0) one_ne_zero)
  obtain ⟨c, hc0, hci⟩ := exists_basis_isOutwardPointing
    (((HalfPlane.contMDiff_edge s).mdifferentiable (by norm_num)) x)
    BoundarylessManifold.isInteriorPoint (HalfPlane.isBoundaryPoint_edge hs.ne x)
    (HalfPlane.injective_mfderiv_edge hs.ne x) finrank_line_add_one b
  refine ⟨c, orientation_eq_of_edge x b c hc0 hci ?_, hc0, hci⟩
  exact mul_neg_of_neg_of_pos hs ((basis_orientation_eq_euclidean_one_iff b x).1 hb)

/-- For `s > 0` the line with the reversed orientation is the oriented boundary of the closed
half-plane `{y | 0 ≤ y 0}` with its standard orientation, by the edge map `x ↦ (0, s x)`. -/
theorem isBoundary_neg_edge_of_pos {s : ℝ} (hs : 0 < s) :
    (-Orientation.euclidean 1).IsBoundary (HalfPlane.edge s) HalfPlane.orientation := by
  refine Orientation.IsBoundary.of_forall_exists_basis
    ((HalfPlane.contMDiff_edge s).of_le (by norm_num)) (HalfPlane.isEmbedding_edge hs.ne')
    (HalfPlane.range_edge_eq_boundary hs.ne') finrank_line_add_one (fun x b hb => ?_)
    (fun h0 => absurd (HalfPlane.finrank_line.symm.trans h0) one_ne_zero)
  obtain ⟨c, hc0, hci⟩ := exists_basis_isOutwardPointing
    (((HalfPlane.contMDiff_edge s).mdifferentiable (by norm_num)) x)
    BoundarylessManifold.isInteriorPoint (HalfPlane.isBoundaryPoint_edge hs.ne' x)
    (HalfPlane.injective_mfderiv_edge hs.ne' x) finrank_line_add_one b
  refine ⟨c, orientation_eq_of_edge x b c hc0 hci ?_, hc0, hci⟩
  exact mul_neg_of_pos_of_neg hs ((orientation_eq_neg_euclidean_one_iff b x).1 hb)

end Orientation

end Manifold
