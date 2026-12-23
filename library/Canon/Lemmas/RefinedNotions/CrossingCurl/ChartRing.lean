/-
The small circle of a chart beside a tangle.
-/
import Canon.Homfly.ClosedSkein
import Canon.Lemmas.Homfly.PlaneCircle
import Canon.Lemmas.RefinedNotions.CrossingCurl.Circles
import Canon.Lemmas.Skein.BallSign

/-!
# The small circle of a chart

The relation of the circles compares a tangle that misses a coordinate cube with the tangle that
shows the flat unit circle there. The second is the first with the image of the circle added.

## Main results

* `RefinedNotions.CrossingCurl.isBallBeside_of_showsPicture`: the unit ball of such a cube lies beside
  the tangle.
* `RefinedNotions.CrossingCurl.mk_eq_mk_addRing`: the second tangle is the first with the circle.
-/

noncomputable section

namespace RefinedNotions.CrossingCurl

open Homfly Metric Set
open scoped ContDiff

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {F Qin Qout : Set ℂ}

/-- The unit ball lies in the standard cube. -/
theorem closedBall_subset_standardBall : closedBall (0 : R3) 1 ⊆ Skein.standardBall := fun x hx k =>
  ((PiLp.norm_apply_le x k).trans (mem_closedBall_zero_iff.1 hx)).trans (by norm_num)

/-- The flat unit circle of period one has the framed points of the trivial circle. -/
theorem framedPointsOn_ring : framedPointsOn ring (fun _ => vertical) univ = trivialCircle := by
  have h : PlaneCircle.circle.points = framedPointsOn ring (fun _ => vertical) univ := by
    have e : (fun t => Knot.unknotCurve (2 * Real.pi * t)) = ring := funext fun t => by
      ext i
      fin_cases i <;> simp [ring, Knot.BallCurve.vec, Knot.unknotCurve]
    ext q
    simp only [FramedCurves.points, PlaneCircle.circle, e, mem_union, mem_iUnion]
    constructor
    · rintro (⟨i, -⟩ | ⟨-, h⟩)
      exacts [i.elim0, h]
    · exact fun h => Or.inr ⟨0, h⟩
  exact h.symm.trans PlaneCircle.points_circle

variable {φ : R3 → R3}

/-- The differential of a chart at the centre preserves the orientation. -/
theorem det_fderiv_pos (hφ : IsChartIn (thickening F) φ) (x : R3) : 0 < (fderiv ℝ φ x).det := by
  rcases hφ.1.det_fderiv_cases x with h | h
  · exact h.1
  · exact absurd h.2 (Module.Ray.ne_neg_self _)

/-- The unit ball of a chart that misses a tangle lies beside the tangle. -/
theorem isBallBeside_of_showsPicture (hφ : IsChartIn (thickening F) φ) {L : FramedCurves}
    (h : ShowsPicture φ ∅ L) : IsBallBeside F L φ where
  contDiff := hφ.1.contDiff
  injOn := hφ.1.2.2.mono closedBall_subset_standardBall
  injective_fderiv x _ := hφ.1.injective_fderiv x
  mem x hx := by
    have hx' := mem_image_of_mem φ (closedBall_subset_standardBall hx)
    refine ⟨hφ.2 hx', ?_⟩
    rintro ⟨q, hq, e⟩
    have h' : q ∈ L.points ∩ Prod.fst ⁻¹' (φ '' Skein.standardBall) :=
      ⟨hq, (congrArg (· ∈ φ '' Skein.standardBall) e).mpr hx'⟩
    rw [h] at h'
    simp at h'

/-- The framed points of a tangle with the image of the circle. -/
theorem points_addRing (hφ : ContDiff ℝ ∞ φ) (L : FramedCurves) :
    (addRing L φ).points = L.points ∪ pushPoints φ '' trivialCircle := by
  rw [addRing, points_addCurve, ← framedPointsOn_ring, AnnulusLoop.image_pushPoints_framedPointsOn
    (contDiff_ring.differentiable (by simp)) fun _ _ => hφ.differentiable (by simp) _]

/-- The trivial circle lies in the standard cube. -/
theorem trivialCircle_subset : trivialCircle ⊆ Prod.fst ⁻¹' Skein.standardBall := fun _ hq =>
  PlaneCircle.mem_standardBall_of_mem_points (PlaneCircle.points_circle ▸ hq)

/-- A tangle that misses a chart has no point there. -/
theorem disjoint_of_showsPicture {L : FramedCurves} (h : ShowsPicture φ ∅ L) :
    Disjoint L.points (Prod.fst ⁻¹' (φ '' Skein.standardBall)) := by
  rw [disjoint_iff_inter_eq_empty, h]
  simp

/-- The points of the circle lie in the chart. -/
theorem image_pushPoints_subset :
    pushPoints φ '' trivialCircle ⊆ Prod.fst ⁻¹' (φ '' Skein.standardBall) := by
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨q.1, trivialCircle_subset hq, rfl⟩

/-- A tangle that misses a chart shows the trivial circle there once its image is added. -/
theorem showsPicture_addRing (hφ : ContDiff ℝ ∞ φ) {L : FramedCurves} (h : ShowsPicture φ ∅ L) :
    ShowsPicture φ trivialCircle (addRing L φ) := by
  show _ ∩ _ = _
  rw [points_addRing hφ, union_inter_distrib_right, (disjoint_of_showsPicture h).inter_eq,
    empty_union, inter_eq_left.2 image_pushPoints_subset, inter_eq_left.2 trivialCircle_subset]
  rfl

/-- It does not change elsewhere. -/
theorem agreeOff_addRing (hφ : ContDiff ℝ ∞ φ) (L : FramedCurves) :
    AgreeOff φ L (addRing L φ) := by
  show _ \ _ = _ \ _
  rw [points_addRing hφ, union_sdiff_distrib, sdiff_eq_empty.2 image_pushPoints_subset, union_empty]

/-- A tangle that shows the trivial circle in a chart, where another one has no point, and agrees
with it elsewhere is the other one with the circle. -/
theorem points_eq_points_addRing (hφ : ContDiff ℝ ∞ φ) {L L' : FramedCurves}
    (h : ShowsPicture φ ∅ L) (h' : ShowsPicture φ trivialCircle L') (ha : AgreeOff φ L L') :
    L'.points = (addRing L φ).points := by
  rw [← inter_union_sdiff L'.points (Prod.fst ⁻¹' (φ '' Skein.standardBall)),
    ← inter_union_sdiff (addRing L φ).points (Prod.fst ⁻¹' (φ '' Skein.standardBall)), h',
    showsPicture_addRing hφ h, ← ha, agreeOff_addRing hφ L]

/-- Such a tangle has the class of the other one with the circle. -/
theorem mk_eq_mk_addRing (hφ : IsChartIn (thickening F) φ)
    {T T' : {L // IsSurfaceTangle F Qin Qout L}} (h : ShowsPicture φ ∅ T)
    (h' : ShowsPicture φ trivialCircle T') (ha : AgreeOff φ T T') :
    Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle F Qin Qout)) T' =
      Quot.mk _ ⟨addRing T φ, (isBallBeside_of_showsPicture hφ h).isSurfaceTangle T.2⟩ :=
  IsSurfaceTangle.mk_eq_of_points_eq _ _ (points_eq_points_addRing hφ.1.contDiff h h' ha)

end RefinedNotions.CrossingCurl
