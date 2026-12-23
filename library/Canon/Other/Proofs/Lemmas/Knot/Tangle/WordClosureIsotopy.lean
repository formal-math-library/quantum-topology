import Canon.Other.Proofs.Lemmas.Braid.Word.Reversal
import Canon.Other.Proofs.Lemmas.Braid.Traced.LabelledClosure
import Canon.Other.Proofs.Lemmas.Knot.Tangle.BraidSlices
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedClosure

/-!
# Closed words of one braid

Words of one braid draw isotopic words of slices, and so isotopic closed diagrams in any colours.

## Main results

* `Canon.BraidWord.wordIsotopic_closeUp`
-/

noncomputable section

namespace Canon

open SlicedTangle BraidGroup

universe u

namespace BraidWord

variable {κ : Type u} {n : ℕ}

/-- One crossing on a line of upward ends is the letter. -/
theorem crossingAt_upEnds (c : Fin (n + 1) → κ) (i : Fin n) (o : Bool) :
    crossingAt (Coupon := NoCoupon κ) (upEnds c) i o = [letterSlice c (i, o)] ∧
      swapAt (upEnds c) i = upEnds (coloursAbove c i) := by
  have hl : ((upEnds c).take i).length = (i : ℕ) := by simp [upEnds_eq_ofFn]; omega
  set A := (upEnds c).take i
  set B := (upEnds c).drop (i + 2)
  have e : upEnds c = A ++ ((c i.castSucc, true) :: (c i.succ, true) :: B) := by
    simpa [Slice.src, letterSlice, Generator.src, A, B] using
      (src_letterSlice (Coupon := NoCoupon κ) c (i, o)).symm
  constructor
  · calc crossingAt (upEnds c) i o
        = crossingAt (A ++ ((c i.castSucc, true) :: (c i.succ, true) :: B)) (A.length + 0) o := by
          rw [← e, hl, add_zero]
      _ = _ := by
          rw [crossingAt_append_left]
          simp [crossingAt, Slice.whisker, letterSlice, A, B]
  · rw [← tgt_letterSlice (Coupon := NoCoupon κ) c (i, o)]
    calc swapAt (upEnds c) i
        = swapAt (A ++ ((c i.castSucc, true) :: (c i.succ, true) :: B)) (A.length + 0) := by
          rw [← e, hl, add_zero]
      _ = _ := by
          rw [swapAt_append_left]
          simp [swapAt, Slice.tgt, Generator.tgt, letterSlice, A, B]

/-- The slices of a word are those of the reversed word drawn from the top. -/
theorem wordSlices_eq_braidSlices : ∀ (u : BraidWord (n + 1)) (c : Fin (n + 1) → κ),
    wordSlices (Coupon := NoCoupon κ) c u = braidSlices (upEnds c) (u.reverse : BraidWord (n + 1)) ∧
      braidEnds (upEnds c) (u.reverse : BraidWord (n + 1)) = upEnds (topColours c u)
  | [], _ => ⟨rfl, rfl⟩
  | (i, o) :: u, c => by
    obtain ⟨h₁, h₂⟩ := crossingAt_upEnds c i o
    obtain ⟨ih₁, ih₂⟩ := wordSlices_eq_braidSlices u (coloursAbove c i)
    rw [List.reverse_cons, braidSlices_append, braidEnds_append]
    simp only [braidSlices, braidEnds, List.nil_append, h₁, h₂, ← ih₁, ih₂, wordSlices,
      List.singleton_append]
    exact ⟨trivial, rfl⟩

/-- Words of one braid draw isotopic words of slices. -/
theorem wordIsotopic_wordSlices (c : Fin (n + 1) → κ) {u u' : BraidWord (n + 1)}
    (h : ofWord u = ofWord u') :
    WordIsotopic (upEnds c) (upEnds (topColours c u)) (wordSlices (Coupon := NoCoupon κ) c u)
      (wordSlices c u') := by
  have hr : ofWord (u.reverse : BraidWord (n + 1)) = ofWord (u'.reverse : BraidWord (n + 1)) := by
    simpa [BraidGroup.reversal_ofWord] using congrArg (BraidGroup.reversal (n + 1)) h
  rw [(wordSlices_eq_braidSlices u c).1, (wordSlices_eq_braidSlices u' c).1,
    ← (wordSlices_eq_braidSlices u c).2]
  exact wordIsotopic_braidSlices (by simp [upEnds_eq_ofFn]) hr

/-- Words of one braid close up to isotopic diagrams, in any colours that come back on top. -/
theorem wordIsotopic_closeUp (c : Fin (n + 1) → κ) {w w' : BraidWord (n + 1)}
    (h : ofWord w = ofWord w')
    (ht : topColours c (w.map (Prod.map Fin.rev _root_.id) : BraidWord (n + 1)) = c)
    (ht' : topColours c (w'.map (Prod.map Fin.rev _root_.id) : BraidWord (n + 1)) = c) :
    WordIsotopic [] []
      (closeUp (cutClosure (Coupon := NoCoupon κ) c (w.map (Prod.map Fin.rev _root_.id)) ht)).slices
      (closeUp (cutClosure (Coupon := NoCoupon κ) c
        (w'.map (Prod.map Fin.rev _root_.id)) ht')).slices := by
  have hr : ofWord (w.map (Prod.map Fin.rev _root_.id) : BraidWord (n + 1)) =
      ofWord (w'.map (Prod.map Fin.rev _root_.id) : BraidWord (n + 1)) := by
    rw [TracedBraid.ofWord_map_rev, TracedBraid.ofWord_map_rev, h]
  have hi := wordIsotopic_wordSlices c hr
  rw [ht] at hi
  have hi' := hi.whisker [] (dualEnds (upEnds c))
  simp only [List.nil_append] at hi'
  simp only [slices_closeUp_cutClosure, Slice.whisker_nil, List.map_id', ← List.append_assoc]
  exact (hi'.appendLeft (isPath_cupsWord _)).appendRight (isPath_capsWord _)

end BraidWord

end Canon

end
