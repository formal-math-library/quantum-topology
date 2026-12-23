import Canon.Other.Proofs.Lemmas.Knot.CodeValue.ClosureSide
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Turnable

/-!
# Closed up words are cyclic

A diagram on top of another, closed up by nested extrema on the right, is isotopic to the closure
of the two in the other order: the first is carried round the maxima, along the turned strands
and round the minima.

## Main results

* `Canon.SlicedTangle.plainIsotopic_rightClosure_comm`
-/

namespace Canon.SlicedTangle

variable {κ : Type} {A B : List (TangleEnd κ)} {u w : List (Slice κ (NoCoupon κ))}

/-- A diagram above nested minima is the turned diagram above those of its top. -/
theorem wordIsotopic_cupsWord_turn (hu : IsPath A u B) :
    WordIsotopic [] (B ++ dualEnds A)
      (cupsWord B ++ (rightTurn A B u).map (Slice.whisker · B []))
      (cupsWord A ++ u.map (Slice.whisker · [] (dualEnds A))) := by
  have pv : IsPath [] (cupsWord A ++ u.map (Slice.whisker · [] (dualEnds A))) (B ++ dualEnds A) :=
    (isPath_cupsWord A).append (by simpa using hu.whisker [] (dualEnds A))
  have pC : IsPath (Coupon := NoCoupon κ) (B ++ (dualEnds B ++ (B ++ dualEnds A)))
      ((capsWord (dualEnds B)).map (Slice.whisker · B (dualEnds A))) (B ++ dualEnds A) := by
    simpa using (isPath_capsWord_dual (Coupon := NoCoupon κ) B).whisker B (dualEnds A)
  have c := ((wordIsotopic_comm (isPath_cupsWord B) pv []).cast
    (s' := []) (t' := B ++ (dualEnds B ++ (B ++ dualEnds A))) (by simp) (by simp)).appendRight pC
  have z := (((wordIsotopic_cups_caps_right (Coupon := NoCoupon κ) B).whisker []
    (dualEnds A)).cast (s' := B ++ dualEnds A) (t' := B ++ dualEnds A) (by simp)
    (by simp)).appendLeft pv
  simp only [List.map_append, List.append_nil, List.nil_append, map_whisker_nil] at c z
  simp only [List.map_nil, List.map_map, Function.comp_def, Slice.whisker, List.append_nil,
    List.nil_append, List.append_assoc] at c z
  simp only [rightTurn, List.map_append, List.map_map, Function.comp_def, Slice.whisker,
    List.append_nil, List.nil_append]
  exact c.trans z

/-- A diagram below nested maxima is the turned diagram below those of its bottom. -/
theorem wordIsotopic_turn_capsWord (hu : IsPath A u B) :
    WordIsotopic (A ++ dualEnds B) []
      (u.map (Slice.whisker · [] (dualEnds B)) ++ capsWord B)
      ((rightTurn A B u).map (Slice.whisker · A []) ++ capsWord A) := by
  have pX : IsPath (A ++ dualEnds B)
      (u.map (Slice.whisker · [] (dualEnds B)) ++ capsWord B) [] :=
    (show IsPath _ _ (B ++ dualEnds B) by simpa using hu.whisker [] (dualEnds B)).append
      (isPath_capsWord B)
  have pS : IsPath (Coupon := NoCoupon κ) (A ++ dualEnds B)
      ((cupsWord (dualEnds A)).map (Slice.whisker · A (dualEnds B)))
      (A ++ (dualEnds A ++ (A ++ dualEnds B))) := by
    simpa using (isPath_cupsWord (Coupon := NoCoupon κ) (dualEnds A)).whisker A (dualEnds B)
  have z₀ : WordIsotopic (Coupon := NoCoupon κ) A A
      ((cupsWord (dualEnds A)).map (Slice.whisker · A []) ++
        (capsWord A).map (Slice.whisker · [] A)) [] := by
    simpa using wordIsotopic_cups_caps_left (Coupon := NoCoupon κ) (dualEnds A)
  have z := ((z₀.whisker [] (dualEnds B)).cast (s' := A ++ dualEnds B) (t' := A ++ dualEnds B)
    (by simp) (by simp)).appendRight pX
  have c := ((wordIsotopic_comm (isPath_capsWord (Coupon := NoCoupon κ) A) pX []).cast
    (s' := A ++ (dualEnds A ++ (A ++ dualEnds B))) (t' := []) (by simp) (by simp)).appendLeft pS
  have ht := (((turnable hu).whisker A []).cast (s' := A ++ dualEnds B) (t' := A ++ dualEnds A)
    (by simp) (by simp)).appendRight (isPath_capsWord A)
  simp only [leftTurn, List.map_append, List.append_nil, List.nil_append, map_whisker_nil]
    at z c ht
  simp only [List.map_nil, List.map_map, Function.comp_def, Slice.whisker, List.append_nil,
    List.nil_append, List.append_assoc] at z c ht
  simp only [Slice.whisker, List.append_nil, List.nil_append]
  exact z.symm.trans (c.trans ht.symm)

/-- **The closure of one diagram on another is that of the other on the one.** -/
theorem plainIsotopic_rightClosure_comm (hu : IsPath A u B) (hw : IsPath B w A) :
    PlainIsotopic [] [] (rightClosure A (u ++ w)) (rightClosure B (w ++ u)) := by
  have pw : IsPath (B ++ dualEnds A) (w.map (Slice.whisker · [] (dualEnds A)) ++ capsWord A) [] :=
    (show IsPath _ _ (A ++ dualEnds A) by simpa using hw.whisker [] (dualEnds A)).append
      (isPath_capsWord A)
  have pC : IsPath (Coupon := NoCoupon κ) [] (cupsWord B) (B ++ dualEnds B) := isPath_cupsWord B
  have h₁ := (wordIsotopic_cupsWord_turn hu).symm.appendRight pw
  have h₂ := (((wordIsotopic_comm hw (isPath_rightTurn hu) []).symm.cast
    (s' := B ++ dualEnds B) (t' := A ++ dualEnds A) (by simp) (by simp)).appendRight
      (isPath_capsWord A)).appendLeft pC
  have h₃ := (wordIsotopic_turn_capsWord hu).symm.appendLeft
    (pC.append (show IsPath _ (w.map (Slice.whisker · [] (dualEnds B))) (A ++ dualEnds B) by
      simpa using hw.whisker [] (dualEnds B)))
  simp only [Slice.whisker, List.append_nil, List.nil_append, List.append_assoc] at h₁ h₂ h₃
  simp only [rightClosure, List.map_append, Slice.whisker, List.nil_append,
    List.append_assoc]
  exact (h₁.trans (h₂.trans h₃)).plain

end Canon.SlicedTangle
