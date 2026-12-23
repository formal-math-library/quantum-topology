/-
A region beside a crossed pair of lakes is not on both sides.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.Level
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.Potential
import Canon.Lemmas.NormalSurfaces.Knottedness.Cut
import Canon.Lemmas.NormalSurfaces.Knottedness.Normal
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic

/-!
# A curve separates the ends of an edge that it goes round

A curve on the sphere of a cell that meets the two regions beside an edge without crossing it makes
a circle with the edge, and this circle separates the ends of the edge.  So when one region is at
both ends, the curve crosses that region as well.

## Main results

* `PatternedComplex.Pattern.crosses_of_sameRegion_ends`: the rule `separated` of normal crossings.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles Finset

variable {C : PatternedComplex} {P : C.Pattern}

/-- The crossings between two points of a curve, mod two: as many round a region as these two
points have there. -/
theorem exists_crossingCochain {p q r : Point P.count} (hq : P.SameCurve p q)
    (hr : P.SameCurve q r) :
    ∃ w : Fin C.size → ZMod 2, (∀ d, w (C.flip d) = w d) ∧
      (∀ d, d ∉ P.curveDarts p → w d = 0) ∧
      ∀ d, ∑ e ∈ C.regionDarts d, w e =
        (if q.1 ∈ C.regionDarts d then 1 else 0) + if r.1 ∈ C.regionDarts d then 1 else 0 := by
  classical
  induction hr with
  | rel y z hyz =>
    rcases hyz with rfl | rfl
    · refine ⟨0, fun _ => rfl, fun _ _ => rfl, fun d => ?_⟩
      have hiff : (P.arc y).1 ∈ C.regionDarts d ↔ y.1 ∈ C.regionDarts d := by
        simp only [mem_regionDarts]
        exact ⟨fun h => h.trans (P.sameRegion_arc y).symm, fun h => h.trans (P.sameRegion_arc y)⟩
      simp only [hiff, Pi.zero_apply, sum_const_zero, CharTwo.add_self_eq_zero]
    · refine ⟨fun d => (if y.1 = d then 1 else 0) + if C.flip y.1 = d then 1 else 0,
        fun d => ?_, fun d hd => ?_, fun d => ?_⟩
      · have h₁ : y.1 = C.flip d ↔ C.flip y.1 = d :=
          ⟨fun h => by rw [h, C.flip_flip], fun h => by rw [← h, C.flip_flip]⟩
        have h₂ : C.flip y.1 = C.flip d ↔ y.1 = d := C.flip.injective.eq_iff
        simp only [h₁, h₂]
        exact add_comm _ _
      · have hmem : ∀ z : Point P.count, P.SameCurve p z → z.1 ∈ P.curveDarts p := fun z hz =>
          mem_filter.2 ⟨mem_univ _, z.2, hz⟩
        have h₁ : y.1 ≠ d := fun h => hd (h ▸ hmem y hq)
        have h₂ : C.flip y.1 ≠ d := fun h =>
          hd (h ▸ P.fst_flipPoint y ▸ hmem _ (hq.trans (P.sameCurve_flipPoint y)))
        simp [h₁, h₂]
      · rw [sum_add_distrib, sum_ite_eq, sum_ite_eq, fst_flipPoint]
  | refl y => exact ⟨0, fun _ => rfl, fun _ _ => rfl, fun d => by simp [CharTwo.add_self_eq_zero]⟩
  | symm y z hyz ih =>
    obtain ⟨w, hf, hs, hw⟩ := ih (hq.trans (Setoid.symm' _ hyz))
    exact ⟨w, hf, hs, fun d => (hw d).trans (add_comm _ _)⟩
  | trans y z u hyz _ ih ih' =>
    obtain ⟨w, hf, hs, hw⟩ := ih hq
    obtain ⟨v, hf', hs', hv⟩ := ih' (hq.trans hyz)
    refine ⟨w + v, fun d => by simp [hf d, hf' d], fun d hd => by simp [hs d hd, hs' d hd],
      fun d => ?_⟩
    simp only [Pi.add_apply, sum_add_distrib, hw, hv]
    rw [add_assoc, CharTwo.add_cancel_left]

/-- **A region at both ends of an edge that the curve goes round is crossed.** -/
theorem crosses_of_sameRegion_ends (hC : C.IsSpherical) {p : Point P.count} {x : Fin C.size}
    (hx : x ∉ P.curveDarts p) (hl : C.Crosses (P.curveDarts p) x)
    (hl' : C.Crosses (P.curveDarts p) (C.flip x))
    (hr : C.SameRegion (C.rot (C.rot x)) (C.rot (C.rot (C.flip x)))) :
    C.Crosses (P.curveDarts p) (C.rot (C.rot x)) := by
  classical
  by_contra hno
  obtain ⟨a, ha, hxa⟩ := hl
  obtain ⟨b, hb, hxb⟩ := hl'
  obtain ⟨i, hi⟩ := (mem_filter.1 ha).2
  obtain ⟨j, hj⟩ := (mem_filter.1 hb).2
  obtain ⟨w, hwf, hws, hw⟩ := exists_crossingCochain (q := ⟨a, i⟩) (r := ⟨b, j⟩) hi
    (hi.symm.trans hj)
  let z : Fin C.size → ZMod 2 :=
    w + fun d => (if x = d then 1 else 0) + if C.flip x = d then 1 else 0
  have hzflip : ∀ d, z (C.flip d) = -z d := fun d => by
    have h₁ : x = C.flip d ↔ C.flip x = d :=
      ⟨fun h => by rw [h, C.flip_flip], fun h => by rw [← h, C.flip_flip]⟩
    have h₂ : C.flip x = C.flip d ↔ x = d := C.flip.injective.eq_iff
    simp only [z, Pi.add_apply, hwf, h₁, h₂, CharTwo.neg_eq]
    rw [add_comm (if C.flip x = d then (1 : ZMod 2) else 0)]
  have hzrim : ∀ d, ∑ e with C.SameRegion d e, z e = 0 := fun d => by
    have hset : (univ.filter fun e => C.SameRegion d e) = C.regionDarts d := by
      ext e
      simp
    have hia : a ∈ C.regionDarts d ↔ x ∈ C.regionDarts d := by
      simp only [mem_regionDarts]
      exact ⟨fun h => h.trans hxa.symm, fun h => h.trans hxa⟩
    have hib : b ∈ C.regionDarts d ↔ C.flip x ∈ C.regionDarts d := by
      simp only [mem_regionDarts]
      exact ⟨fun h => h.trans hxb.symm, fun h => h.trans hxb⟩
    rw [hset]
    simp only [z, Pi.add_apply, sum_add_distrib, sum_ite_eq, hw, hia, hib,
      CharTwo.add_self_eq_zero]
  obtain ⟨h, hrot, hfl⟩ := hC.exists_cellPotential hzflip hzrim
  have hzero : ∀ d, C.SameRegion (C.rot (C.rot x)) d → z d = 0 := fun d hd => by
    have hdX : d ∉ P.curveDarts p := fun he => hno ((crosses_of_mem he).congr hd.symm)
    have h₁ : x ≠ d := fun e => hno ((Crosses.congr hxa.symm (crosses_of_mem ha)).congr
      (e ▸ hd.symm))
    have h₂ : C.flip x ≠ d := fun e => hno ((Crosses.congr hxb.symm (crosses_of_mem hb)).congr
      (e ▸ hd.symm))
    simp [z, hws d hdX, h₁, h₂]
  obtain ⟨n, hn⟩ := hr.exists_iterate
  have hconst : ∀ n, h (C.next^[n] (C.rot (C.rot x))) = h (C.rot (C.rot x)) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', next_apply, hrot, hfl,
        hzero _ (sameRegion_iterate_next n _), add_zero, ih]
  have hzx : z x = 1 := by simp [z, hws x hx, C.flip_ne]
  have heq := hconst n
  rw [hn, hrot, hrot, hrot, hrot, hfl, hzx] at heq
  exact one_ne_zero (add_eq_left.1 heq)

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
