/-
The ends of the standard strands of an exchange of states on the wall of the picture.
-/
import Canon.Lemmas.Skein.BigonWallExchange.ParamSign
import Canon.Lemmas.Skein.Wall.StrandParam

/-!
# The ends of the standard strands on the wall

A parametrisation with standard strands (`Skein.KRel.IsStrandParam`) in the picture of a chart
`ψ` of the strip at a point of the wall `r` has two rectangles which end on this wall: the one
along the lower strand over the image of the point `(0, 1)` of the boundary line of the
half-plane, at the height `f 0`, and the one along the upper strand over the image of `(0, -1)`,
at the height `f 1`.  These are the two points `e₀`, `e₁` of the normal form of an exchange
(`Skein.Bigon.IsWallExchangeForm`), and they are in positive order.

## Main statements

* `Skein.Bigon.lower_end_eq_segPt`, `Skein.Bigon.upper_end_eq_segPt`: the two ends, as points
  of the segments orthogonal to the wall.
* `Skein.Bigon.strand_ends_positive`: the end of the lower strand is the lower one, and the two
  ends are in positive order on the wall.
-/

open scoped Manifold ContDiff
open Set Skein.KRel

noncomputable section

namespace Skein.Bigon

variable {ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ} {n m : ℕ}
  {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {f : ℝ → ℝ} {ju jl : Fin m} {eu el : Bool} {μu μl : ℝ}

/-- The point at the height `h` over the image of the point `(0, b)` of the boundary line of a
chart at the wall `r` is the point of the segment over it at the level of the wall. -/
theorem halfPlanePt_eq_segPt (hψ : IsOrientedHalfDisc orientation ψ) {r : Bool}
    (hw : ((ψ 0).1 : ℝ) = wallX r) (b h : ℝ) :
    (ψ (halfPlanePt 0 b), h) = segPt ((ψ (halfPlanePt 0 b)).2, h) (wallX r) := by
  refine Prod.ext (Prod.ext (Subtype.ext ?_) rfl) rfl
  change ((ψ (halfPlanePt 0 b)).1 : ℝ) = ((projIcc 0 1 zero_le_one (wallX r) : Icc (0 : ℝ) 1) : ℝ)
  have hmem : wallX r ∈ Icc (0 : ℝ) 1 := by
    cases r
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  rw [fst_halfPlanePt_eq hψ, hw, projIcc_of_mem zero_le_one hmem]

/-- The end of the lower strand of a parametrisation with standard strands: the point of the
wall of the picture over the image of `(0, 1)`, at the height `f 0`. -/
theorem lower_end_eq_segPt (hs : IsStrandParam orientation ψ f c a ju jl eu el μu μl)
    {r : Bool} (hw : ((ψ 0).1 : ℝ) = wallX r) :
    a jl (endParam el, 0) = segPt ((ψ (halfPlanePt 0 1)).2, f 0) (wallX r) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) (5 / 2 / μl) :=
    ⟨le_rfl, div_nonneg (by norm_num) (by linarith [hs.speed_lower])⟩
  have h := hs.lower 0 h0 0 ⟨by norm_num, by norm_num⟩
  rw [fromEnd_zero, mul_zero, lowerStrand_apply, zero_div] at h
  rw [h]
  exact halfPlanePt_eq_segPt hs.chart hw 1 (f 0)

/-- The end of the upper strand of a parametrisation with standard strands: the point of the
wall of the picture over the image of `(0, -1)`, at the height `f 1`. -/
theorem upper_end_eq_segPt (hs : IsStrandParam orientation ψ f c a ju jl eu el μu μl)
    {r : Bool} (hw : ((ψ 0).1 : ℝ) = wallX r) :
    a ju (endParam eu, 0) = segPt ((ψ (halfPlanePt 0 (-1))).2, f 1) (wallX r) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) (5 / 2 / μu) :=
    ⟨le_rfl, div_nonneg (by norm_num) (by linarith [hs.speed_upper])⟩
  have h := hs.upper 0 h0 0 ⟨by norm_num, by norm_num⟩
  rw [fromEnd_zero, mul_zero, upperStrand_apply, zero_div, add_zero, sub_zero,
    Real.smoothTransition.one] at h
  rw [h]
  exact halfPlanePt_eq_segPt hs.chart hw (-1) (f 1)

/-- **The two ends of the standard strands are in positive order.**  The end of the lower
strand is the lower one, and at the right wall the end of the upper strand has the larger
second coordinate, at the left wall the smaller one. -/
theorem strand_ends_positive (hs : IsStrandParam orientation ψ f c a ju jl eu el μu μl)
    {r : Bool} (hw : ((ψ 0).1 : ℝ) = wallX r) :
    f 0 < f 1 ∧ cond r ((ψ (halfPlanePt 0 1)).2 < (ψ (halfPlanePt 0 (-1))).2)
      ((ψ (halfPlanePt 0 (-1))).2 < (ψ (halfPlanePt 0 1)).2) :=
  ⟨strictMono_of_deriv_pos hs.height.2 zero_lt_one,
    snd_halfPlanePt_lt hs.chart hw (by norm_num)⟩

end Skein.Bigon
