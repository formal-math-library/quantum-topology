/-
A vertical strand in a box of height 2.
-/
import Canon.Models.FurtherTheorems.TangleMovie.StrandFrame
import Canon.Lemmas.Tangle.OfStrands
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A tall strand

A vertical strand in a box of height `2` has unit speed near its end points, and must run faster in
between.  It is the frame `tallFrame`.
-/

open Set
open scoped ContDiff

namespace FurtherTheorems.TangleMovie

/-- The height of the tall strand. -/
noncomputable def tallHeight (s : ℝ) : ℝ := s + Real.smoothTransition (3 * s - 1)

theorem contDiff_tallHeight : ContDiff ℝ ∞ tallHeight :=
  contDiff_id.add (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem strictMono_tallHeight : StrictMono tallHeight := fun s t h =>
  add_lt_add_of_lt_of_le h (Real.smoothTransition.monotone (by linarith))

theorem tallHeight_of_le {s : ℝ} (h : s ≤ 1 / 3) : tallHeight s = s := by
  rw [tallHeight, Real.smoothTransition.zero_of_nonpos (by linarith), add_zero]

theorem tallHeight_of_ge {s : ℝ} (h : 2 / 3 ≤ s) : tallHeight s = s + 1 := by
  rw [tallHeight, Real.smoothTransition.one_of_one_le (by linarith)]

theorem deriv_tallHeight_pos (s : ℝ) : 0 < deriv tallHeight s := by
  have hm : Monotone fun s : ℝ => Real.smoothTransition (3 * s - 1) := fun s t h =>
    Real.smoothTransition.monotone (by linarith)
  have hd : Differentiable ℝ fun s : ℝ => Real.smoothTransition (3 * s - 1) :=
    (Real.smoothTransition.contDiff (n := 1).comp (by fun_prop)).differentiable (by simp)
  have h : HasDerivAt tallHeight (1 + deriv (fun s : ℝ => Real.smoothTransition (3 * s - 1)) s) s :=
    (hasDerivAt_id s).add (hd s).hasDerivAt
  rw [h.deriv]
  linarith [hm.deriv_nonneg (x := s)]

/-- A vertical strand in a box of width `2` and height `2`, directed upwards. -/
noncomputable def tallTangle : TangleB 1 0 :=
  TangleB.ofStrands 2 2 two_pos two_pos (fun _ s => (1, 0, tallHeight s))
    (fun _ => contDiff_const.prodMk (contDiff_const.prodMk contDiff_tallHeight))
    (fun _ s _ h => by
      have hd : HasDerivAt (fun s => ((1, 0, tallHeight s) : ℝ × ℝ × ℝ)) (0, 0, deriv tallHeight s)
          s := (hasDerivAt_const s 1).prodMk ((hasDerivAt_const s 0).prodMk
        (contDiff_tallHeight.differentiable (by simp) s).hasDerivAt)
      rw [hd.deriv] at h
      exact (deriv_tallHeight_pos s).ne' (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h))
    (fun _ _ s _ t _ h => ⟨Subsingleton.elim _ _,
      strictMono_tallHeight.injective (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h)⟩)
    (fun _ s hs => by
      have h0 := strictMono_tallHeight hs.1
      have h1 := strictMono_tallHeight hs.2
      rw [tallHeight_of_le (by norm_num)] at h0
      rw [tallHeight_of_ge (s := 1) (by norm_num)] at h1
      exact ⟨one_pos, one_lt_two, by norm_num, by norm_num, h0, by linarith⟩)
    (fun _ => ⟨one_pos, one_lt_two, rfl, Or.inl (tallHeight_of_le (by norm_num))⟩)
    (fun _ => ⟨one_pos, one_lt_two, rfl,
      Or.inr ((tallHeight_of_ge (by norm_num)).trans (by norm_num))⟩)

theorem tallTangle_arc (i : Fin 1) (s : ℝ) : tallTangle.arc i s = (1, 0, tallHeight s) := rfl

theorem tallTangle_flat (i : Fin 1 ⊕ Fin 0) (s : ℝ) : (tallTangle.curve i s).2.1 = 0 := by
  rcases i with i | i
  · rfl
  · exact i.elim0

theorem hasStraightEnds_tallTangle : HasStraightEnds tallTangle := by
  refine ⟨1 / 3, by norm_num, fun i s => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [tallTangle_arc, tallTangle_arc, tallHeight_of_le h.le, tallHeight_of_le (by norm_num)]
    simp [inward]
  · rw [tallTangle_arc, tallTangle_arc, tallHeight_of_ge (by linarith),
      tallHeight_of_ge (by norm_num)]
    norm_num [inward]
    ring

/-- The frame of the tall strand, without marks. -/
noncomputable def tallFrame : Frame strandSigns where
  numArcs := 1
  numCircles := 0
  tangle := tallTangle
  diagram := strandCode 0 0
  place := Sum.elim (fun p => tallTangle.arc 0 (if p.isLeft then 0 else 1)) fun _ => 0
  isPlaced := isPlaced_strandCode (θ := Fin.elim0) hasStraightEnds_tallTangle
    (hasGenericProjection_of_flat tallTangle_flat) (crossings_eq_empty tallTangle_flat)
    (tallHeight_of_le (by norm_num)) ((tallHeight_of_ge (by norm_num)).trans (by norm_num; rfl))
    (Subsingleton.strictMono _) (fun r => r.elim0) (fun _ => rfl) (fun x => x.2.elim0)
    fun x => x.1.elim0
  loopDir_iff j := j.elim0

end FurtherTheorems.TangleMovie
