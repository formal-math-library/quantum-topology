import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Classes
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Turning

/-!
# Closing a word on the left and on the right

On the sphere the loops that close a word on the left may be taken round the back one after the
other, so a word closed up on the left and the same word closed up on the right give isotopic
plain diagrams, and no crossing is gained or lost.

## Main result

* `Canon.SlicedTangle.plainIsotopic_leftClosure`
-/

namespace Canon.SlicedTangle

open CodeValue



variable {κ : Type}

/-- A word from `A` to `A` closed up by nested extrema on its left. -/
def leftClosure (A : List (TangleEnd κ)) (w : List (Slice κ (NoCoupon κ))) :
    List (Slice κ (NoCoupon κ)) :=
  cupsWord (dualEnds A) ++ (w.map (Slice.whisker · (dualEnds A) []) ++ capsWord (dualEnds A))

/-- A word from `A` to `A` closed up by nested extrema on its right. -/
def rightClosure (A : List (TangleEnd κ)) (w : List (Slice κ (NoCoupon κ))) :
    List (Slice κ (NoCoupon κ)) :=
  cupsWord A ++ (w.map (Slice.whisker · [] (dualEnds A)) ++ capsWord A)

/-- A word from `A ++ [a]` to itself with its last strand closed up on the right. -/
def closeLast (A : List (TangleEnd κ)) (a : TangleEnd κ) (w : List (Slice κ (NoCoupon κ))) :
    List (Slice κ (NoCoupon κ)) :=
  ⟨A, .cup a, []⟩ :: (w.map (Slice.whisker · [] [a.flip]) ++ [⟨A, .cap a, []⟩])

/-- Closing up the last strand leaves a word from `A` to `A`. -/
theorem isPath_closeLast {A : List (TangleEnd κ)} {a : TangleEnd κ}
    {w : List (Slice κ (NoCoupon κ))} (h : IsPath (A ++ [a]) w (A ++ [a])) :
    IsPath A (closeLast A a w) A := by
  refine ⟨by simp [Slice.src, Generator.src], IsPath.append (t := A ++ [a, a.flip]) ?_ ?_⟩
  · simpa [Slice.tgt, Generator.tgt] using h.whisker [] [a.flip]
  · simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]

open Generator in
/-- The outermost of the loops on the left may be closed on the right instead. -/
theorem plainIsotopic_leftClosure_concat {A : List (TangleEnd κ)} {a : TangleEnd κ}
    {w : List (Slice κ (NoCoupon κ))} (h : IsPath (A ++ [a]) w (A ++ [a])) :
    PlainIsotopic [] [] (leftClosure (A ++ [a]) w) (leftClosure A (closeLast A a w)) := by
  have pA : IsPath (Coupon := NoCoupon κ) [] (cupsWord (dualEnds A)) (dualEnds A ++ A) := by
    simpa using isPath_cupsWord (Coupon := NoCoupon κ) (dualEnds A)
  have pC : IsPath (Coupon := NoCoupon κ) (dualEnds A ++ A) (capsWord (dualEnds A)) [] :=
    isPath_capsWord_dual A
  have pK : IsPath (Coupon := NoCoupon κ) [a.flip, a] [⟨[], .cap a.flip, []⟩] [] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have pK' : IsPath (Coupon := NoCoupon κ) [a, a.flip] [⟨[], .cap a, []⟩] [] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have p₀ : IsPath (Coupon := NoCoupon κ) [] [⟨[], .cup a.flip, []⟩] [a.flip, a] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have pU : IsPath (Coupon := NoCoupon κ) (dualEnds A ++ A) [⟨dualEnds A ++ A, .cup a, []⟩]
      (dualEnds A ++ (A ++ [a, a.flip])) := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have pW : IsPath (dualEnds A ++ (A ++ [a, a.flip]))
      (w.map (Slice.whisker · (dualEnds A) [a.flip]))
      (dualEnds A ++ (A ++ [a, a.flip])) := by
    simpa using h.whisker (dualEnds A) [a.flip]
  -- the word with two ends
  have hX : IsPath [] (cupsWord (dualEnds A) ++ ([⟨dualEnds A ++ A, .cup a, []⟩] ++
      (w.map (Slice.whisker · (dualEnds A) [a.flip]) ++
        (capsWord (dualEnds A)).map (Slice.whisker · [] [a, a.flip])))) [a, a.flip] :=
    pA.append (pU.append (pW.append (by simpa using pC.whisker [] [a, a.flip])))
  have main := plainIsotopic_close_turn a hX
  -- the right side: the last maximum comes down
  have R := ((wordIsotopic_comm pC pK' []).appendLeft
    (show IsPath _ _ (dualEnds A ++ A ++ ([] ++ [a, a.flip])) by
      simpa using pA.append (pU.append pW))).plain
  -- the left side: the maxima change places, and a minimum is straightened
  have hXW : IsPath [] ([⟨[], .cup a.flip, []⟩] ++ (cupsWord (dualEnds A) ++
      (([⟨dualEnds A ++ A, .cup a, []⟩] : List (Slice κ (NoCoupon κ))) ++
        (w.map (Slice.whisker · (dualEnds A) [a.flip]) ++
        (capsWord (dualEnds A)).map (Slice.whisker · [] [a, a.flip])))).map
          (Slice.whisker · [a.flip] [a])) [a.flip, a, a.flip, a] :=
    p₀.append (by simpa using hX.whisker [a.flip] [a])
  have L₁ := ((wordIsotopic_comm pK pK []).cast (s' := [a.flip, a, a.flip, a]) (t' := [])
    (by simp) (by simp)).appendLeft hXW
  have pre₂ : IsPath [] ([⟨[], .cup a.flip, []⟩] ++ (cupsWord (dualEnds A) ++
      (([⟨dualEnds A ++ A, .cup a, []⟩] : List (Slice κ (NoCoupon κ))) ++
        w.map (Slice.whisker · (dualEnds A) [a.flip]))).map
          (Slice.whisker · [a.flip] [a]))
      ([a.flip] ++ (dualEnds A ++ A ++ ([a] ++ [a.flip, a])) ++ []) :=
    p₀.append (by simpa using (pA.append (pU.append pW)).whisker [a.flip] [a])
  have L₂ := (((wordIsotopic_comm pC pK [a]).whisker [a.flip] []).cast
    (s' := [a.flip] ++ (dualEnds A ++ A ++ ([a] ++ [a.flip, a])) ++ [])
    (t' := [a.flip, a]) (by simp) (by simp)).appendLeft pre₂ |>.appendRight pK
  have pre₃ : IsPath [] ([⟨[], .cup a.flip, []⟩] ++ (cupsWord (dualEnds A) ++
      ([⟨dualEnds A ++ A, .cup a, []⟩] : List (Slice κ (NoCoupon κ)))).map
        (Slice.whisker · [a.flip] [a]))
      (a.flip :: dualEnds A ++ (A ++ [a] ++ ([] ++ [a.flip, a]))) :=
    p₀.append (by simpa using (pA.append pU).whisker [a.flip] [a])
  have suf₃ : IsPath (Coupon := NoCoupon κ) (a.flip :: dualEnds A ++ (A ++ [a]))
      ((capsWord (dualEnds A)).map (Slice.whisker · [a.flip] [a]) ++ [⟨[], .cap a.flip, []⟩]) [] :=
    IsPath.append (t := [a.flip, a]) (by simpa using pC.whisker [a.flip] [a]) pK
  have L₃ := ((((wordIsotopic_comm h pK []).whisker (a.flip :: dualEnds A) []).cast
    (s' := a.flip :: dualEnds A ++ (A ++ [a] ++ ([] ++ [a.flip, a])))
    (t' := a.flip :: dualEnds A ++ (A ++ [a])) (by simp) (by simp)).appendLeft pre₃).appendRight
      suf₃
  have pre₄ : IsPath [] ([⟨[], .cup a.flip, []⟩] ++
      (cupsWord (dualEnds A)).map (Slice.whisker · [a.flip] [a]))
      (a.flip :: dualEnds A ++ A ++ [a]) :=
    p₀.append (by simpa using pA.whisker [a.flip] [a])
  have L₄ := ((wordIsotopic_cup_cap_right (Coupon := NoCoupon κ) a
      (a.flip :: dualEnds A ++ A) []).appendLeft pre₄).appendRight
    (IsPath.append (t := a.flip :: dualEnds A ++ (A ++ [a]))
      (by simpa using h.whisker (a.flip :: dualEnds A) []) suf₃)
  simp only [List.map_cons, List.map_nil, List.map_append, List.map_map, Function.comp_def,
    Slice.whisker, List.nil_append, List.cons_append, List.append_nil, List.append_assoc,
    List.map_id'] at main R L₁ L₂ L₃ L₄
  simp only [leftClosure, closeLast, dualEnds_append, dualEnds_cons, dualEnds_nil, cupsWord,
    capsWord, List.map_cons, List.map_nil, List.map_append, List.map_map, Function.comp_def,
    Slice.whisker, List.nil_append, List.cons_append, List.append_nil, List.append_assoc,
    TangleEnd.flip_flip]
  exact (L₁.trans (L₂.trans (L₃.trans L₄))).plain.symm.trans (main.trans R)

/-- A word closed up on the left and on the right gives isotopic plain diagrams. -/
theorem plainIsotopic_leftClosure : ∀ (A : List (TangleEnd κ))
    {w : List (Slice κ (NoCoupon κ))}, IsPath A w A →
      PlainIsotopic [] [] (leftClosure A w) (rightClosure A w) := by
  intro A
  induction A using List.reverseRecOn with
  | nil =>
    intro w h
    have e : leftClosure [] w = rightClosure [] w := by simp [leftClosure, rightClosure, cupsWord,
      capsWord]
    rw [e]
    exact PlainIsotopic.refl (by simpa [rightClosure, cupsWord, capsWord] using h)
  | append_singleton A a ih =>
    intro w h
    refine (plainIsotopic_leftClosure_concat h).trans ?_
    have e : rightClosure A (closeLast A a w) = rightClosure (A ++ [a]) w := by
      simp [rightClosure, closeLast, cupsWord_append, capsWord_append, cupsWord, capsWord,
        Slice.whisker, Function.comp_def]
    exact e ▸ ih (isPath_closeLast h)

end Canon.SlicedTangle
