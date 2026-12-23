/-
Straight segments in the closed unit disc.
-/
import Canon.Manifold.Models.ClosedBallArcs
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Segments of the closed unit disc

Model curves in the closed unit disc `Manifold.ClosedBall 2`: the straight segment between two
points of the disc, as a map of the interval `[0, 1]`, for tests about arcs in compact surfaces.
A chord of the disc is the segment between two points of the boundary circle.

## Main definitions and statements

* `Manifold.ClosedBall.isPreconnected_boundary_disc`: the boundary circle of the disc is
  connected.
* `Manifold.ClosedBall.point x y h`: the point `(x, y)` of the disc.
* `Manifold.ClosedBall.segment p q`: the straight segment from `p` to `q`. It is smooth; when
  `p ≠ q` it is injective, its differential is injective at every point, and its points other
  than the two ends are interior points of the disc.
* `Manifold.ClosedBall.upperPoint x hx`, `lowerPoint x hx`: the two points of the boundary circle
  with first coordinate `x`.
* `Manifold.ClosedBall.chord x hx`: the vertical chord between them.
-/

open Set
open scoped Manifold ContDiff

namespace Manifold.ClosedBall

/-- The boundary of the closed unit disc is connected: it is the unit circle. -/
theorem isPreconnected_boundary_disc : IsPreconnected ((𝓡∂ 2).boundary (ClosedBall 2)) := by
  have h : val '' (𝓡∂ 2).boundary (ClosedBall 2) =
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [boundary_eq]
    ext v
    rw [mem_sphere_zero_iff_norm]
    exact ⟨by rintro ⟨x, hx, rfl⟩; exact hx, fun hv => ⟨mk v hv.le, hv, rfl⟩⟩
  rw [← isEmbedding_val.isInducing.isPreconnected_image, h]
  refine isPreconnected_sphere (Module.lt_rank_of_lt_finrank ?_) _ _
  rw [finrank_euclideanSpace_fin]
  norm_num

/-- Two points of the boundary circle of the closed unit disc are in the same connected component
of the boundary of the disc. -/
theorem mem_connectedComponentIn_boundary_disc {x y : ClosedBall 2} (hx : ‖x.val‖ = 1)
    (hy : ‖y.val‖ = 1) : y ∈ connectedComponentIn ((𝓡∂ 2).boundary (ClosedBall 2)) x :=
  isPreconnected_boundary_disc.subset_connectedComponentIn ((isBoundaryPoint_iff x).2 hx)
    Subset.rfl ((isBoundaryPoint_iff y).2 hy)

/-- The point `(x, y)` of the closed unit disc, for `x ^ 2 + y ^ 2 ≤ 1`. -/
noncomputable def point (x y : ℝ) (h : x ^ 2 + y ^ 2 ≤ 1) : ClosedBall 2 :=
  mk !₂[x, y] (by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simpa using Real.sqrt_le_one.2 h)

/-- The first coordinate of the point `(x, y)`. -/
theorem val_point_zero (x y : ℝ) (h : x ^ 2 + y ^ 2 ≤ 1) : (point x y h).val 0 = x := rfl

/-- The second coordinate of the point `(x, y)`. -/
theorem val_point_one (x y : ℝ) (h : x ^ 2 + y ^ 2 ≤ 1) : (point x y h).val 1 = y := rfl

/-- The distance of the point `(x, y)` from the centre of the disc. -/
theorem norm_val_point (x y : ℝ) (h : x ^ 2 + y ^ 2 ≤ 1) :
    ‖(point x y h).val‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  change ‖(!₂[x, y] : EuclideanSpace ℝ (Fin 2))‖ = _
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp

/-- A point `(x, y)` with `x ^ 2 + y ^ 2 < 1` is an interior point of the disc. -/
theorem norm_val_point_lt {x y : ℝ} (h : x ^ 2 + y ^ 2 < 1) : ‖(point x y h.le).val‖ < 1 := by
  rw [norm_val_point, ← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (by positivity) h

/-- The straight path `t ↦ p + t (q - p)` of the plane from `p` to `q`. -/
noncomputable def segmentPath (p q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  p + t • (q - p)

/-- Between two points of the closed unit disc the straight path stays in the disc. -/
theorem norm_segmentPath_le {p q : EuclideanSpace ℝ (Fin 2)} (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) :
    ∀ t ∈ Icc (0 : ℝ) 1, ‖segmentPath p q t‖ ≤ 1 := fun t ht => by
  have h : segmentPath p q t = (1 - t) • p + t • q := by
    rw [segmentPath, smul_sub, sub_smul, one_smul]
    abel
  rw [h]
  calc ‖(1 - t) • p + t • q‖ ≤ ‖(1 - t) • p‖ + ‖t • q‖ := norm_add_le _ _
    _ = (1 - t) * ‖p‖ + t * ‖q‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht.2),
        Real.norm_of_nonneg ht.1]
    _ ≤ (1 - t) * 1 + t * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left hp (sub_nonneg.2 ht.2))
        (mul_le_mul_of_nonneg_left hq ht.1)
    _ = 1 := by ring

/-- Strictly between two different points of the closed unit disc, the straight path is in the
open unit disc. -/
theorem norm_segmentPath_lt {p q : EuclideanSpace ℝ (Fin 2)} (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1)
    (hpq : p ≠ q) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : ‖segmentPath p q t‖ < 1 := by
  have h : segmentPath p q t = (1 - t) • p + t • q := by
    rw [segmentPath, smul_sub, sub_smul, one_smul]
    abel
  rw [h]
  have := norm_combo_lt_of_ne (a := 1 - t) (b := t) hp hq hpq (sub_pos.2 h1) h0 (by ring)
  simpa using this

/-- The velocity of the straight path. -/
theorem hasDerivAt_segmentPath (p q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (segmentPath p q) (q - p) t := by
  have h1 : HasDerivAt (fun s : ℝ => s • (q - p)) ((1 : ℝ) • (q - p)) t :=
    (hasDerivAt_id t).smul_const (q - p)
  rw [one_smul] at h1
  exact h1.const_add p

/-- The straight path is smooth. -/
theorem contDiff_segmentPath (p q : EuclideanSpace ℝ (Fin 2)) : ContDiff ℝ ∞ (segmentPath p q) :=
  contDiff_const.add (contDiff_id.smul contDiff_const)

/-- The velocity of the straight path between two different points is never zero. -/
theorem deriv_segmentPath_ne_zero {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q) (t : ℝ) :
    deriv (segmentPath p q) t ≠ 0 := by
  rw [(hasDerivAt_segmentPath p q t).deriv]
  exact sub_ne_zero.2 hpq.symm

/-- The straight path between two different points is injective. -/
theorem injective_segmentPath {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q) :
    Function.Injective (segmentPath p q) := fun s t h => by
  have h1 : (s - t) • (q - p) = 0 := by
    rw [sub_smul, sub_eq_zero]
    exact add_left_cancel h
  rcases smul_eq_zero.1 h1 with h2 | h2
  · exact sub_eq_zero.1 h2
  · exact absurd (sub_eq_zero.1 h2).symm hpq

/-- The straight segment of the closed unit disc from `p` to `q`. -/
noncomputable def segment (p q : ClosedBall 2) : Icc (0 : ℝ) 1 → ClosedBall 2 :=
  arc (segmentPath p.val q.val) (norm_segmentPath_le p.norm_val_le q.norm_val_le)

/-- The point of the plane under a point of the segment. -/
theorem val_segment (p q : ClosedBall 2) (t : Icc (0 : ℝ) 1) :
    (segment p q t).val = p.val + (t : ℝ) • (q.val - p.val) :=
  rfl

/-- The segment starts at `p`. -/
theorem segment_bot (p q : ClosedBall 2) : segment p q ⊥ = p := by
  refine ext ?_
  change p.val + (0 : ℝ) • (q.val - p.val) = p.val
  rw [zero_smul, add_zero]

/-- The segment ends at `q`. -/
theorem segment_top (p q : ClosedBall 2) : segment p q ⊤ = q := by
  refine ext ?_
  change p.val + (1 : ℝ) • (q.val - p.val) = q.val
  rw [one_smul, add_sub_cancel]

/-- The segment is a smooth map of the interval into the disc. -/
theorem contMDiff_segment (p q : ClosedBall 2) : ContMDiff (𝓡∂ 1) (𝓡∂ 2) ∞ (segment p q) :=
  contMDiff_arc _ (contDiff_segmentPath p.val q.val)

/-- The differential of the segment between two different points is injective at every point,
end points included. -/
theorem injective_mfderiv_segment {p q : ClosedBall 2} (hpq : p ≠ q) (t : Icc (0 : ℝ) 1) :
    Function.Injective (mfderiv (𝓡∂ 1) (𝓡∂ 2) (segment p q) t) :=
  injective_mfderiv_arc _ (contDiff_segmentPath p.val q.val) t
    (deriv_segmentPath_ne_zero (fun h => hpq (ext h)) t)

/-- The segment between two different points is injective. -/
theorem injective_segment {p q : ClosedBall 2} (hpq : p ≠ q) :
    Function.Injective (segment p q) := fun _ _ h =>
  Subtype.ext (injective_segmentPath (fun h' => hpq (ext h')) (congrArg val h))

/-- The points of the segment between two different points, other than its two ends, are
interior points of the disc. -/
theorem norm_val_segment_lt {p q : ClosedBall 2} (hpq : p ≠ q) (t : Icc (0 : ℝ) 1)
    (h0 : (0 : ℝ) < t) (h1 : (t : ℝ) < 1) : ‖(segment p q t).val‖ < 1 :=
  norm_segmentPath_lt p.norm_val_le q.norm_val_le (fun h => hpq (ext h)) h0 h1

/-- The point `(x, √(1 - x²))` of the upper half of the boundary circle, for `x ^ 2 ≤ 1`. -/
noncomputable def upperPoint (x : ℝ) (hx : x ^ 2 ≤ 1) : ClosedBall 2 :=
  point x (Real.sqrt (1 - x ^ 2)) (by rw [Real.sq_sqrt (sub_nonneg.2 hx)]; linarith)

/-- The point `(x, -√(1 - x²))` of the lower half of the boundary circle, for `x ^ 2 ≤ 1`. -/
noncomputable def lowerPoint (x : ℝ) (hx : x ^ 2 ≤ 1) : ClosedBall 2 :=
  point x (-Real.sqrt (1 - x ^ 2)) (by rw [neg_sq, Real.sq_sqrt (sub_nonneg.2 hx)]; linarith)

/-- The point `(x, √(1 - x²))` is on the boundary circle. -/
theorem norm_val_upperPoint (x : ℝ) (hx : x ^ 2 ≤ 1) : ‖(upperPoint x hx).val‖ = 1 := by
  rw [upperPoint, norm_val_point, Real.sq_sqrt (sub_nonneg.2 hx), add_sub_cancel, Real.sqrt_one]

/-- The point `(x, -√(1 - x²))` is on the boundary circle. -/
theorem norm_val_lowerPoint (x : ℝ) (hx : x ^ 2 ≤ 1) : ‖(lowerPoint x hx).val‖ = 1 := by
  rw [lowerPoint, norm_val_point, neg_sq, Real.sq_sqrt (sub_nonneg.2 hx), add_sub_cancel,
    Real.sqrt_one]

/-- For `x ^ 2 < 1` the points `(x, -√(1 - x²))` and `(x, √(1 - x²))` are different. -/
theorem lowerPoint_ne_upperPoint {x : ℝ} (hx : x ^ 2 < 1) :
    lowerPoint x hx.le ≠ upperPoint x hx.le := fun h => by
  have h1 : -Real.sqrt (1 - x ^ 2) = Real.sqrt (1 - x ^ 2) :=
    congrArg (fun p : ClosedBall 2 => p.val 1) h
  have h2 : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.2 (sub_pos.2 hx)
  linarith

/-- Boundary points over different abscissas are different. -/
theorem val_zero_ne_of_ne {p q : ClosedBall 2} (h : p.val 0 ≠ q.val 0) : p ≠ q :=
  fun hpq => h (congrArg (fun r : ClosedBall 2 => r.val 0) hpq)

/-- The vertical chord of the disc at the abscissa `x`, from `(x, -√(1 - x²))` up to
`(x, √(1 - x²))`. -/
noncomputable def chord (x : ℝ) (hx : x ^ 2 ≤ 1) : Icc (0 : ℝ) 1 → ClosedBall 2 :=
  segment (lowerPoint x hx) (upperPoint x hx)

/-- Every point of the vertical chord at the abscissa `x` has first coordinate `x`. -/
theorem val_chord_zero (x : ℝ) (hx : x ^ 2 ≤ 1) (t : Icc (0 : ℝ) 1) :
    (chord x hx t).val 0 = x := by
  change ((lowerPoint x hx).val + (t : ℝ) • ((upperPoint x hx).val - (lowerPoint x hx).val)) 0 = x
  simp [upperPoint, lowerPoint, val_point_zero]

end Manifold.ClosedBall
