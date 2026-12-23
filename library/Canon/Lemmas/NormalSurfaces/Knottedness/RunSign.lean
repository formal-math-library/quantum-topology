/-
The side of a surface with arcs along runs.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.Coorientation
import Canon.Lemmas.NormalSurfaces.Knottedness.PushedSide
import Canon.Lemmas.NormalSurfaces.Knottedness.Pushoff

/-!
# Crossing away from the band

A surface whose arcs run along the runs of band edges is two-sided: a dart crosses it away from the
band at a point near the tail and towards the band at a point near the head.

## Main definitions

* `PatternedComplex.markSide`: whether the dart crosses away from the band.

## Main results

* `PatternedComplex.IsRunMarking.isCoorientation`, `PatternedComplex.signedCount_markSide`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

variable {C : PatternedComplex} {band tail head : Fin C.size → Prop}

open Classical in
/-- Whether a point is near the tail of its dart. -/
noncomputable def markSide (p : Point (markCount tail head)) : Bool :=
  decide (tail p.1 ∧ p.2.1 = 0)

/-- At a point near a tail the dart leaves the band. -/
theorem markSide_tailPoint {d : Fin C.size} (hd : tail d) :
    markSide (tailPoint (head := head) hd) = true := by
  classical exact decide_eq_true ⟨hd, rfl⟩

/-- At a point near a head the dart enters the band. -/
theorem markSide_headPoint {d : Fin C.size} (hd : head d) :
    markSide (headPoint (tail := tail) hd) = false := by
  classical exact decide_eq_false fun ⟨ht, h0⟩ =>
    tailPoint_ne_headPoint ht hd (Point.ext_val rfl h0.symm)

variable (h : C.IsRunMarking band tail head)

include h in
/-- **The surface along the runs is two-sided.** -/
theorem IsRunMarking.isCoorientation : (runPattern h).IsCoorientation markSide := by
  refine ⟨fun p => ?_, fun p => ?_, fun p hk => ?_⟩
  · rcases eq_tailPoint_or_headPoint p with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
    · have hh : head (C.flip d) := by rwa [← h.tail_flip, C.flip_flip]
      exact (congrArg markSide (reversePoint_tailPoint C.flip C.flip_flip h.markCount_flip
        (C.flip_ne d) hd hh)).trans ((markSide_headPoint hh).trans
          (by rw [markSide_tailPoint hd]; rfl))
    · exact (congrArg markSide (reversePoint_headPoint C.flip C.flip_flip h.markCount_flip
        (C.flip_ne d) hd ((h.tail_flip d).2 hd))).trans ((markSide_tailPoint _).trans
          (by rw [markSide_headPoint hd]; rfl))
  · rcases eq_tailPoint_or_headPoint p with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
    · exact (congrArg markSide (h.markArc_tailPoint hd)).trans ((markSide_headPoint _).trans
        (by rw [markSide_tailPoint hd]; rfl))
    · exact (congrArg markSide (h.markArc_headPoint hd)).trans ((markSide_tailPoint _).trans
        (by rw [markSide_headPoint hd]; rfl))
  · rcases eq_tailPoint_or_headPoint p with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
    · have hne := (C.glue_ne_iff d).2 hk
      have hh : head (C.glue d) := by
        rw [← h.tail_glue ((C.kind_glue d).trans hk), C.glue_glue]
        exact hd
      exact (congrArg markSide (reversePoint_tailPoint C.glue C.glue_glue h.markCount_glue hne hd
        hh)).trans ((markSide_headPoint hh).trans (by rw [markSide_tailPoint hd]; rfl))
    · exact (congrArg markSide (reversePoint_headPoint C.glue C.glue_glue h.markCount_glue
        ((C.glue_ne_iff d).2 hk) hd ((h.tail_glue hk).2 hd))).trans ((markSide_tailPoint _).trans
          (by rw [markSide_headPoint hd]; rfl))

open Classical in
/-- The signed number of points: one for a tail less one for a head. -/
theorem signedCount_markSide (d : Fin C.size) :
    (runPattern h).signedCount markSide d =
      (if tail d then (1 : ℤ) else 0) - if head d then 1 else 0 := by
  show ∑ i, Pattern.sideSign (markSide (⟨d, i⟩ : Point (markCount tail head))) = _
  by_cases ht : tail d <;> by_cases hh : head d
  · have hc : markCount tail head d = 2 := by simp [markCount, ht, hh]
    rw [← (finCongr hc.symm).sum_comp, Fin.sum_univ_two]
    simp [markSide, Pattern.sideSign, ht, hh]
  · have hc : markCount tail head d = 1 := by simp [markCount, ht, hh]
    rw [← (finCongr hc.symm).sum_comp, Fin.sum_univ_one]
    simp [markSide, Pattern.sideSign, ht, hh]
  · have hc : markCount tail head d = 1 := by simp [markCount, ht, hh]
    rw [← (finCongr hc.symm).sum_comp, Fin.sum_univ_one]
    simp [markSide, Pattern.sideSign, ht, hh]
  · rw [← (finCongr (markCount_eq_zero ht hh).symm).sum_comp]
    simp [ht, hh]

end NormalSurfaces.Knottedness.PatternedComplex
