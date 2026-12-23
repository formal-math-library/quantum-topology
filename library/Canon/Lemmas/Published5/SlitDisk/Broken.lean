/-
The broken rectangle at the end of the disks with a slit.
-/
import Canon.Lemmas.HeegaardFloer.StandardPath
import Canon.Lemmas.Published5.FamilyEnds
import Canon.Lemmas.Published5.SlitDisk.End

/-!
# An end at which a disk breaks off

The holomorphic rectangles that are disks with a slit form a line.  One of its ends is modelled on
two half disks, a holomorphic rectangle and a holomorphic disk that has broken off at its first
vertex.

## Main result

* `Published5.SlitDisk.exists_isRectangleEnd_slitDiskClass`.
-/

open Complex Metric Set Filter
open HeegaardFloer hiding stripPoint
open FloerAnalysis FloerAnalysis.StripPath
open scoped Topology ComplexConjugate Real Manifold ContDiff

noncomputable section

namespace Published5

namespace SlitDisk

open SlitSector (isHolomorphic_rotation_iff)

/-- The edges are closed. -/
theorem isClosed_edges (i : Fin 4) : IsClosed (edges i) := by
  have h1 : Continuous circlePoint := by
    unfold circlePoint
    exact Continuous.div (by fun_prop) (by fun_prop) fun y h => by simpa using congrArg Complex.im h
  have h2 : ∀ y, IsClosed (lowerArc y) ∧ IsClosed (upperArc y) := fun y =>
    have h3 : Continuous fun w : ℂ => y * (1 - w.re) := by fun_prop
    ⟨(isClosed_eq continuous_norm continuous_const).inter (isClosed_le continuous_im h3),
      (isClosed_eq continuous_norm continuous_const).inter (isClosed_le h3 continuous_im)⟩
  fin_cases i
  · exact (isClosed_eq continuous_im continuous_const).inter
      (isClosed_le continuous_norm continuous_const)
  · exact (h2 1).1
  · exact (isCompact_Icc.image h1).isClosed
  · exact (h2 2).2

/-- **The slit disk**: the space of these rectangles is a line, and one of its ends is modelled on a
holomorphic rectangle and a disk that has broken off at its first vertex. -/
theorem exists_isRectangleEnd_slitDiskClass :
    ∃ b : BrokenRectangle 𝓘(ℝ, ℂ) (fun _ _ _ => rotation) (fun _ _ _ _ => rotation)
      (fun _ _ => rotation) edges 1 (circlePoint 1) (circlePoint 2) 1,
      (∃ z u q, b = .first z u q) ∧ IsRectangleEnd b rectangleLine := by
  have h0 : 0 < height 0 := by
    have := Real.one_lt_exp_iff.1 (exp_height le_rfl).1
    by_contra h
    nlinarith [Real.pi_pos]
  obtain ⟨z, hd, hq⟩ := (exists_breaks_first_iff (isClosed_edges 0) (isClosed_edges 1)
    (isClosed_edges 2) (isClosed_edges 3) (d := -bigonDisk) (q := (height 0, bigonDisk)) h0).1
      ⟨fun n => ⟨rectangle n, isWhitneyRectangle_rectangle n⟩,
        tendsto_height_iff.2 tendsto_natCast_atTop_atTop, _,
        isBroken_rectangle tendsto_natCast_atTop_atTop⟩
  have hb : DiffContOnCl ℂ (diskExtension bigonDisk) (ball 0 1) :=
    SlitSector.diffContOnCl_iff.2 (differentiableOn_bigonMap.congr fun w hw =>
      StripDisc.diskExtension_apply (ball_subset_closedBall hw))
  have hn : DiffContOnCl ℂ (diskExtension (-bigonDisk)) (ball 0 1) :=
    SlitSector.diffContOnCl_iff.2 (differentiableOn_bigonMap.neg.congr fun w hw =>
      StripDisc.diskExtension_apply (ball_subset_closedBall hw))
  refine ⟨.first z
    ⟨-bigonDisk, ⟨Quot.mk _ ⟨_, hd⟩, ?_, hd, rfl, isHolomorphic_rotation_iff.2 hn⟩, ?_⟩
    ⟨(height 0, bigonDisk), Quotient.mk _ ⟨_, hq⟩, hq, rfl, isHolomorphic_rotation_iff.2 hb⟩,
    ⟨_, _, _, rfl⟩, isRectangleEnd_of_homeomorph _ fun p => ?_⟩
  · exact PlaneModel.isAlmostComplexPath_constFamily (E := ℂ)
      (Complex.I • ContinuousLinearMap.id ℝ ℂ) fun v => by simp [← mul_assoc]
  · refine ⟨topPoint, fun h => I_ne_zero (injective_bigonMap ?_)⟩
    exact neg_injective h
  · have hp : ∀ n, (p n).1 = rectangle (rectangleLine.symm (p n)) := fun n =>
      (congrArg Subtype.val (rectangleLine.apply_symm_apply (p n))).symm
    simp only [hp]
    exact ⟨fun h => tendsto_height_iff.1 h.1, breaksAtVertex_rectangle⟩

end SlitDisk

end Published5
