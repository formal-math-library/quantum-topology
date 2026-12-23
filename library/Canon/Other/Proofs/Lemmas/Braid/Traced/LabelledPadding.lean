import Canon.Other.Proofs.Lemmas.Braid.Traced.LabelledEval

/-!
# Labelled traced braids of words with further strands

The labelled effect of a word respects equivalence, and further vertical strands on the right of a
word change that effect only by conjugations in the strands that are then closed.

## Main statements

* `Canon.TracedBraid.LabelEquiv.evalLabelled`: a word respects equivalence.
* `Canon.TracedBraid.labelEquiv_evalLabelled_whisker`: further strands on the right do not matter.
-/

namespace Canon.TracedBraid

open BraidGroup SlicedTangle

variable {κ : Type} {n p i j a b c : ℕ} {D U : List κ} {x z : Labelled κ}

theorem Fits.of_labelEquiv (h : Fits D U x) (e : LabelEquiv D.length x z) : Fits D U z := by
  have hs := e.sameEnds h.le
  refine ⟨(LabelEquiv.equiv e).le_iff.1 h.le, ?_, ?_, e.isConsistent_iff.1 h.consistent⟩
  · exact (List.map_congr_left fun q hq => (hs q (List.mem_range.1 hq)).1.symm).trans h.top
  · exact (List.map_congr_left fun q hq => (hs q (List.mem_range.1 hq)).2.symm).trans h.bottom

theorem LabelEquiv.aboveLabelled (hi : i + 1 < p) (o : Bool) (h : LabelEquiv p x z) :
    LabelEquiv p (aboveLabelled i o x) (aboveLabelled i o z) :=
  h.mulBoth (isOpen_letter hi o) isOpen_one

theorem LabelEquiv.belowLabelled (hj : j + 1 < p) (o : Bool) (h : LabelEquiv p x z) :
    LabelEquiv p (belowLabelled j o x) (belowLabelled j o z) :=
  h.mulBoth isOpen_one (isOpen_letter hj o)

theorem LabelEquiv.capLabelled (hp : 0 < p) (h : LabelEquiv p x z) :
    LabelEquiv (p - 1) (capLabelled p i j x) (capLabelled p i j z) :=
  (h.mulBoth (isOpen_path (by omega)) (isOpen_path (by omega)).inv).mono (Nat.sub_le p 1)

/-- A maximum at a later last position differs by a conjugation in the closed strands. -/
theorem labelEquiv_capLabelled (hi : i < p) (hj : j < p) (k : ℕ) (x : Labelled κ) :
    LabelEquiv (p - 1) (capLabelled p i j x) (capLabelled (p + k) i j x) := by
  refine ((LabelEquiv.mk_congr ?_ fun q _ => ?_).trans
    (labelEquiv_path_conj (le_refl (p - 1)) (p + k - 1) (capLabelled p i j x))).symm
  · show path x.1.1 i (p + k - 1) * x.1.2 * (path x.1.1 j (p + k - 1))⁻¹ = _
    rw [← path_mul_path_of_le (show i ≤ p - 1 by omega) (show p - 1 ≤ p + k - 1 by omega),
      ← path_mul_path_of_le (show j ≤ p - 1 by omega) (show p - 1 ≤ p + k - 1 by omega)]
    exact (show ∀ g h β l : BraidGroup x.1.1,
      g * h * β * (g * l)⁻¹ = g * (h * β * l⁻¹) * g⁻¹ from fun g h β l => by group) _ _ _ _
  · simp only [TracedBraid.capLabelled, mulBoth, Function.comp_apply]
    rw [← path_mul_path_of_le (show i ≤ p - 1 by omega) (show p - 1 ≤ p + k - 1 by omega)]
    simp [Equiv.Perm.inv_def]
    rfl

theorem Fits.length_upLabels {s : List (TangleEnd κ)}
    (h : Fits (downLabels s) (upLabels s) x) : (upLabels s).length = (downLabels s).length :=
  h.length_eq

theorem LabelEquiv.evalSliceLabelled (y : Slice κ (NoCoupon κ))
    (hx : Fits (downLabels y.src) (upLabels y.src) x)
    (h : LabelEquiv (downLabels y.src).length x z) :
    LabelEquiv (downLabels y.tgt).length (evalSliceLabelled y x) (evalSliceLabelled y z) := by
  have hl := hx.length_upLabels
  obtain ⟨l, g, r⟩ := y
  cases g with
  | coupon box => exact box.elim
  | cup a =>
    obtain ⟨c, a⟩ := a
    cases a <;>
      simp [Slice.src, Slice.tgt, Generator.src, Generator.tgt, TangleEnd.flip] at h hl ⊢ <;>
      simpa [TracedBraid.evalSliceLabelled, add_assoc] using
        h.cupLabelled (i := (downLabels l).length) (j := (upLabels l).length) (by omega)
            (by omega) c
  | cap a =>
    obtain ⟨c, a⟩ := a
    cases a <;>
      simp [Slice.src, Slice.tgt, Generator.src, Generator.tgt, TangleEnd.flip] at h hl ⊢ <;>
      simpa [TracedBraid.evalSliceLabelled, Slice.src, Generator.src, TangleEnd.flip, add_assoc]
        using h.capLabelled (i := (downLabels l).length) (j := (upLabels l).length) (by omega)
  | crossing a b o =>
    obtain ⟨c, a⟩ := a
    obtain ⟨d, b⟩ := b
    cases a <;> cases b <;> cases o <;>
      simp [TracedBraid.evalSliceLabelled, crossingLabelled, Slice.src, Slice.tgt, Generator.src,
        Generator.tgt] at h hl ⊢
    · exact h.aboveLabelled (by omega) _
    · exact h.aboveLabelled (by omega) _
    · exact h
    · exact ((h.cupLabelled (by omega) (by omega) d).aboveLabelled (by omega) false).capLabelled
        (Nat.succ_pos _)
    · exact ((h.cupLabelled (by omega) (by omega) c).aboveLabelled (by omega) true).capLabelled
        (Nat.succ_pos _)
    · exact h
    · exact h.belowLabelled (by omega) _
    · exact h.belowLabelled (by omega) _

/-- A word respects equivalence of labelled traced braids. -/
theorem LabelEquiv.evalLabelled {s t : List (TangleEnd κ)} {w : List (Slice κ (NoCoupon κ))}
    (hw : IsPath s w t) (hx : Fits (downLabels s) (upLabels s) x)
    (h : LabelEquiv (downLabels s).length x z) :
    LabelEquiv (downLabels t).length (evalLabelled w x) (evalLabelled w z) := by
  induction w generalizing s x z with
  | nil => cases (show s = t from hw); exact h
  | cons y w ih =>
    obtain ⟨rfl, hw⟩ := hw
    exact ih hw (Fits.evalSlice y hx) (h.evalSliceLabelled y hx)

theorem labelEquiv_evalSliceLabelled_whisker (y : Slice κ (NoCoupon κ)) (P : List (TangleEnd κ))
    (hx : Fits (downLabels y.src) (upLabels y.src) x) :
    LabelEquiv (downLabels y.tgt).length (evalSliceLabelled y x)
      (evalSliceLabelled (y.whisker [] P) x) := by
  have hl := hx.length_upLabels
  obtain ⟨l, g, r⟩ := y
  cases g with
  | coupon box => exact box.elim
  | cup a =>
    simp only [TracedBraid.evalSliceLabelled, Slice.whisker, List.nil_append]
    exact .refl _
  | cap a =>
    obtain ⟨c, a⟩ := a
    cases a <;>
      simp [TracedBraid.evalSliceLabelled, Slice.whisker, Slice.src, Slice.tgt, Generator.src,
        Generator.tgt, TangleEnd.flip] at hl ⊢ <;>
      simpa [add_assoc, add_comm, add_left_comm] using labelEquiv_capLabelled (i :=
          (downLabels l).length)
        (j := (upLabels l).length) (p := (downLabels l).length + ((downLabels r).length + 1))
        (by omega) (by omega) (downLabels P).length x
  | crossing a b o =>
    obtain ⟨c, a⟩ := a
    obtain ⟨d, b⟩ := b
    cases a <;> cases b <;> cases o <;>
      simp [TracedBraid.evalSliceLabelled, crossingLabelled, Slice.whisker, Slice.src, Slice.tgt,
        Generator.src, Generator.tgt] at hl ⊢
    any_goals exact .refl _
    · simpa [add_assoc, add_comm, add_left_comm] using labelEquiv_capLabelled
        (p := (downLabels l).length + ((downLabels r).length + 1) + 1)
        (i := (downLabels l).length + 1) (j := (upLabels l).length + 1) (by omega) (by omega)
        (downLabels P).length _
    · simpa [add_assoc, add_comm, add_left_comm] using labelEquiv_capLabelled
        (p := (downLabels l).length + ((downLabels r).length + 1) + 1)
        (i := (downLabels l).length) (j := (upLabels l).length) (by omega) (by omega)
        (downLabels P).length _

/-- Further vertical strands on the right of a word do not matter. -/
theorem labelEquiv_evalLabelled_whisker {s t : List (TangleEnd κ)}
    {w : List (Slice κ (NoCoupon κ))} (hw : IsPath s w t) (P : List (TangleEnd κ))
    (hx : Fits (downLabels s) (upLabels s) x) :
    LabelEquiv (downLabels t).length (evalLabelled w x)
      (evalLabelled (w.map (Slice.whisker · [] P)) x) := by
  induction w generalizing s x with
  | nil => exact .refl _
  | cons y w ih =>
    obtain ⟨rfl, hw⟩ := hw
    have e := labelEquiv_evalSliceLabelled_whisker y P hx
    exact (e.evalLabelled hw (Fits.evalSlice y hx)).trans
      (ih hw ((Fits.evalSlice y hx).of_labelEquiv e))

end Canon.TracedBraid
