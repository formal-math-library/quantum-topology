import Canon.Other.Proofs.Lemmas.Knot.Tangle.Braiding

/-!
# Turning sliced diagrams round

Nested minima and maxima straighten one another, and a diagram turned half round to the right is
isotopic to the one turned half round to the left; turning twice gives the diagram back.
-/

namespace Canon

universe u v

namespace SlicedTangle

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {s t u : List (TangleEnd κ)} {w w' v : List (Slice κ Coupon)}

@[simp]
theorem dualEnds_nil : dualEnds ([] : List (TangleEnd κ)) = [] := rfl

@[simp]
theorem dualEnds_cons (a : TangleEnd κ) (s : List (TangleEnd κ)) :
    dualEnds (a :: s) = dualEnds s ++ [a.flip] := by
  simp [dualEnds]

@[simp]
theorem dualEnds_append (s t : List (TangleEnd κ)) :
    dualEnds (s ++ t) = dualEnds t ++ dualEnds s := by
  simp [dualEnds]

@[simp]
theorem dualEnds_dualEnds (s : List (TangleEnd κ)) : dualEnds (dualEnds s) = s := by
  induction s with
  | nil => rfl
  | cons a s ih => simp [ih]

theorem cupsWord_append (s t : List (TangleEnd κ)) :
    cupsWord (Coupon := Coupon) (s ++ t) =
      cupsWord s ++ (cupsWord t).map (Slice.whisker · s (dualEnds s)) := by
  induction s with
  | nil => simp [cupsWord]
  | cons a s ih => simp [cupsWord, ih, Slice.whisker, Function.comp_def]

theorem capsWord_append (s t : List (TangleEnd κ)) :
    capsWord (Coupon := Coupon) (s ++ t) =
      (capsWord t).map (Slice.whisker · s (dualEnds s)) ++ capsWord s := by
  induction s with
  | nil => simp [capsWord]
  | cons a s ih => simp [capsWord, ih, Slice.whisker, Function.comp_def]

theorem isPath_cupsWord (s : List (TangleEnd κ)) :
    IsPath (Coupon := Coupon) [] (cupsWord s) (s ++ dualEnds s) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    refine ⟨rfl, ?_⟩
    simpa [Slice.tgt, Generator.tgt] using ih.whisker [a] [a.flip]

theorem isPath_capsWord (s : List (TangleEnd κ)) :
    IsPath (Coupon := Coupon) (s ++ dualEnds s) (capsWord s) [] := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    refine IsPath.append (t := [a, a.flip]) ?_ ?_
    · simpa using ih.whisker [a] [a.flip]
    · simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]

theorem isPath_capsWord_dual (s : List (TangleEnd κ)) :
    IsPath (Coupon := Coupon) (dualEnds s ++ s) (capsWord (dualEnds s)) [] := by
  simpa using isPath_capsWord (Coupon := Coupon) (dualEnds s)

theorem wordIsotopic_cup_cap_right (a : TangleEnd κ) (l r : List (TangleEnd κ)) :
    WordIsotopic (Coupon := Coupon) (l ++ a :: r) (l ++ a :: r)
      [⟨l, .cup a, a :: r⟩, ⟨l ++ [a], .cap a.flip, r⟩] [] := by
  simpa [Slice.whisker] using (WordIsotopic.of_move (s := [a]) (t := [a])
    (Or.inl (Move.zigzagRight (Coupon := Coupon) a))
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) rfl).whisker l r

theorem wordIsotopic_cup_cap_left (a : TangleEnd κ) (l r : List (TangleEnd κ)) :
    WordIsotopic (Coupon := Coupon) (l ++ a :: r) (l ++ a :: r)
      [⟨l ++ [a], .cup a.flip, r⟩, ⟨l, .cap a, a :: r⟩] [] := by
  simpa [Slice.whisker] using (WordIsotopic.of_move (s := [a]) (t := [a])
    (Or.inl (Move.zigzagLeft (Coupon := Coupon) a))
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) rfl).whisker l r

/-- Nested minima on the left are straightened by nested maxima on the right. -/
theorem wordIsotopic_cups_caps_right (s : List (TangleEnd κ)) :
    WordIsotopic (Coupon := Coupon) s s ((cupsWord s).map (Slice.whisker · [] s) ++
      (capsWord (dualEnds s)).map (Slice.whisker · s [])) [] := by
  induction s with
  | nil => exact .refl rfl
  | cons a s ih =>
    have pc : IsPath (Coupon := Coupon) [a.flip, a] [⟨[], .cap a.flip, []⟩] [] := by
      simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
    have c := (wordIsotopic_comm (isPath_cupsWord (Coupon := Coupon) s) pc []).whisker [a] s
    have p₁ : IsPath (Coupon := Coupon) (a :: s) [⟨[], .cup a, a :: s⟩]
        (a :: a.flip :: a :: s) := by
      simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
    have p₂ : IsPath (Coupon := Coupon) (a :: (s ++ (dualEnds s ++ s)))
        ((capsWord (dualEnds s)).map (Slice.whisker · (a :: s) [])) (a :: s) := by
      simpa using (isPath_capsWord_dual (Coupon := Coupon) s).whisker (a :: s) []
    have p₃ : IsPath (Coupon := Coupon) (a :: s)
        ((cupsWord s).map (Slice.whisker · [a] s)) (a :: (s ++ (dualEnds s ++ s))) := by
      simpa using (isPath_cupsWord (Coupon := Coupon) s).whisker [a] s
    have h₁ := ((c.cast (s' := a :: a.flip :: a :: s) (t' := a :: (s ++ (dualEnds s ++ s)))
      (by simp) (by simp)).appendRight p₂).appendLeft p₁
    have h₂ := ((wordIsotopic_cup_cap_right (Coupon := Coupon) a [] s).cast
      (s' := a :: s) (t' := a :: s) rfl rfl).appendRight (p₃.append p₂)
    have h₃ := (ih.whisker [a] []).cast (s' := a :: s) (t' := a :: s) (by simp) (by simp)
    simp only [List.map_cons, List.map_nil, List.map_append, List.map_map, Function.comp_def,
      Slice.whisker, List.append_nil, List.nil_append, List.append_assoc, List.cons_append]
      at h₁ h₂ h₃
    simp only [cupsWord, dualEnds_cons, capsWord_append, capsWord, List.map_cons, List.map_nil,
      List.map_map, Function.comp_def, Slice.whisker, List.append_nil,
      List.nil_append, List.append_assoc, List.cons_append, dualEnds_dualEnds]
    exact h₁.trans (h₂.trans h₃)

/-- Nested minima on the right are straightened by nested maxima on the left. -/
theorem wordIsotopic_cups_caps_left (s : List (TangleEnd κ)) :
    WordIsotopic (Coupon := Coupon) (dualEnds s) (dualEnds s)
      ((cupsWord s).map (Slice.whisker · (dualEnds s) []) ++
        (capsWord (dualEnds s)).map (Slice.whisker · [] (dualEnds s))) [] := by
  induction s with
  | nil => exact .refl rfl
  | cons a s ih =>
    have pc : IsPath (Coupon := Coupon) [a.flip, a] [⟨[], .cap a.flip, []⟩] [] := by
      simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
    have c := ((wordIsotopic_comm pc (isPath_cupsWord (Coupon := Coupon) s) []).symm.whisker
      (dualEnds s) [a.flip])
    have p₁ : IsPath (Coupon := Coupon) (dualEnds s ++ [a.flip])
        [⟨dualEnds s ++ [a.flip], .cup a, []⟩] (dualEnds s ++ [a.flip, a, a.flip]) := by
      simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
    have p₂ : IsPath (Coupon := Coupon) (dualEnds s ++ (s ++ (dualEnds s ++ [a.flip])))
        ((capsWord (dualEnds s)).map (Slice.whisker · [] (dualEnds s ++ [a.flip])))
        (dualEnds s ++ [a.flip]) := by
      simpa using (isPath_capsWord_dual (Coupon := Coupon) s).whisker []
        (dualEnds s ++ [a.flip])
    have p₃ : IsPath (Coupon := Coupon) (dualEnds s ++ [a.flip])
        ((cupsWord s).map (Slice.whisker · (dualEnds s) [a.flip]))
        (dualEnds s ++ (s ++ (dualEnds s ++ [a.flip]))) := by
      simpa using (isPath_cupsWord (Coupon := Coupon) s).whisker (dualEnds s) [a.flip]
    have h₁ := ((c.cast (s' := dualEnds s ++ [a.flip, a, a.flip])
      (t' := dualEnds s ++ (s ++ (dualEnds s ++ [a.flip]))) (by simp) (by simp)).appendRight
        p₂).appendLeft p₁
    have h₂ := (wordIsotopic_cup_cap_left (Coupon := Coupon) a.flip (dualEnds s) []).appendRight
      (p₃.append p₂)
    have h₃ := (ih.whisker [] [a.flip]).cast (s' := dualEnds s ++ [a.flip])
      (t' := dualEnds s ++ [a.flip]) (by simp) (by simp)
    simp only [List.map_cons, List.map_nil, List.map_append, List.map_map, Function.comp_def,
      Slice.whisker, List.append_nil, List.nil_append, List.append_assoc, List.cons_append,
      TangleEnd.flip_flip] at h₁ h₂ h₃
    simp only [cupsWord, dualEnds_cons, capsWord_append, capsWord, List.map_cons, List.map_nil,
      List.map_map, Function.comp_def, Slice.whisker, List.append_nil,
      List.nil_append, List.append_assoc, List.cons_append, dualEnds_dualEnds]
    exact h₁.trans (h₂.trans h₃)

/-- A diagram from `s` to `t` turned half round to the right, from the dual of `t` to the dual of
`s`. -/
def rightTurn (s t : List (TangleEnd κ)) (w : List (Slice κ Coupon)) : List (Slice κ Coupon) :=
  (cupsWord s).map (Slice.whisker · (dualEnds t) []) ++
    (w.map (Slice.whisker · (dualEnds t) (dualEnds s)) ++
      (capsWord (dualEnds t)).map (Slice.whisker · [] (dualEnds s)))

/-- A diagram from `s` to `t` turned half round to the left. -/
def leftTurn (s t : List (TangleEnd κ)) (w : List (Slice κ Coupon)) : List (Slice κ Coupon) :=
  (cupsWord (dualEnds s)).map (Slice.whisker · [] (dualEnds t)) ++
    (w.map (Slice.whisker · (dualEnds s) (dualEnds t)) ++
      (capsWord t).map (Slice.whisker · (dualEnds s) []))

theorem isPath_rightTurn (h : IsPath s w t) :
    IsPath (dualEnds t) (rightTurn s t w) (dualEnds s) := by
  refine IsPath.append (t := dualEnds t ++ (s ++ dualEnds s)) ?_
    (IsPath.append (t := dualEnds t ++ (t ++ dualEnds s)) (h.whisker _ _) ?_)
  · simpa using (isPath_cupsWord (Coupon := Coupon) s).whisker (dualEnds t) []
  · simpa using (isPath_capsWord_dual (Coupon := Coupon) t).whisker [] (dualEnds s)

theorem isPath_leftTurn (h : IsPath s w t) :
    IsPath (dualEnds t) (leftTurn s t w) (dualEnds s) := by
  refine IsPath.append (t := dualEnds s ++ (s ++ dualEnds t)) ?_
    (IsPath.append (t := dualEnds s ++ (t ++ dualEnds t)) (h.whisker _ _) ?_)
  · simpa using (isPath_cupsWord (Coupon := Coupon) (dualEnds s)).whisker [] (dualEnds t)
  · simpa using (isPath_capsWord (Coupon := Coupon) t).whisker (dualEnds s) []

theorem WordIsotopic.rightTurn (e : WordIsotopic s t w w') :
    WordIsotopic (dualEnds t) (dualEnds s) (SlicedTangle.rightTurn s t w)
      (SlicedTangle.rightTurn s t w') := by
  have p₁ : IsPath (Coupon := Coupon) (dualEnds t)
      ((cupsWord s).map (Slice.whisker · (dualEnds t) [])) (dualEnds t ++ (s ++ dualEnds s)) := by
    simpa using (isPath_cupsWord (Coupon := Coupon) s).whisker (dualEnds t) []
  have p₂ : IsPath (Coupon := Coupon) (dualEnds t ++ (t ++ dualEnds s))
      ((capsWord (dualEnds t)).map (Slice.whisker · [] (dualEnds s))) (dualEnds s) := by
    simpa using (isPath_capsWord_dual (Coupon := Coupon) t).whisker [] (dualEnds s)
  exact ((e.whisker _ _).appendRight p₂).appendLeft p₁

theorem wordIsotopic_rightTurn_nil (s : List (TangleEnd κ)) :
    WordIsotopic (Coupon := Coupon) (dualEnds s) (dualEnds s) (rightTurn s s []) [] := by
  simpa [rightTurn] using wordIsotopic_cups_caps_left (Coupon := Coupon) s

theorem wordIsotopic_leftTurn_nil (s : List (TangleEnd κ)) :
    WordIsotopic (Coupon := Coupon) (dualEnds s) (dualEnds s) (leftTurn s s []) [] := by
  simpa [leftTurn] using wordIsotopic_cups_caps_right (Coupon := Coupon) (dualEnds s)

theorem wordIsotopic_rightTurn_append (hw : IsPath s w t) (hv : IsPath t v u) :
    WordIsotopic (dualEnds u) (dualEnds s) (rightTurn s u (w ++ v))
      (rightTurn t u v ++ rightTurn s t w) := by
  have pP : IsPath [] (cupsWord s ++ w.map (Slice.whisker · [] (dualEnds s))) (t ++ dualEnds s) :=
    (isPath_cupsWord s).append (by simpa using hw.whisker [] (dualEnds s))
  have pV : IsPath (dualEnds u ++ t) (v.map (Slice.whisker · (dualEnds u) []) ++
      capsWord (dualEnds u)) [] :=
    (show IsPath _ _ (dualEnds u ++ u) by simpa using hv.whisker (dualEnds u) []).append
      (isPath_capsWord_dual u)
  have c₁ := (wordIsotopic_comm (isPath_rightTurn hv) pP []).appendRight
    (v := (capsWord (dualEnds t)).map (Slice.whisker · [] (dualEnds s))) (u := dualEnds s)
    (by simpa using (isPath_capsWord_dual (Coupon := Coupon) t).whisker [] (dualEnds s))
  have c₂ := (wordIsotopic_comm pV (isPath_capsWord_dual (Coupon := Coupon) t) []).whisker []
    (dualEnds s)
  have q₁ : IsPath (dualEnds u)
      ((cupsWord s ++ w.map (Slice.whisker · [] (dualEnds s))).map
        (Slice.whisker · (dualEnds u) [])) (dualEnds u ++ (t ++ dualEnds s)) := by
    simpa using pP.whisker (dualEnds u) []
  have q₂ : IsPath (Coupon := Coupon) (dualEnds u ++ (t ++ dualEnds s))
      ((cupsWord t).map (Slice.whisker · (dualEnds u) (t ++ dualEnds s)))
      (dualEnds u ++ (t ++ (dualEnds t ++ (t ++ dualEnds s)))) := by
    simpa using (isPath_cupsWord (Coupon := Coupon) t).whisker (dualEnds u) (t ++ dualEnds s)
  have q₃ : IsPath (dualEnds u ++ (t ++ dualEnds s))
      ((v.map (Slice.whisker · (dualEnds u) []) ++ capsWord (dualEnds u)).map
        (Slice.whisker · [] (dualEnds s))) (dualEnds s) := by
    simpa using pV.whisker [] (dualEnds s)
  have h₂ := (c₂.cast (s' := dualEnds u ++ (t ++ (dualEnds t ++ (t ++ dualEnds s))))
    (t' := dualEnds s) (by simp) (by simp)).appendLeft (q₁.append q₂)
  have h₃ := (((wordIsotopic_cups_caps_right (Coupon := Coupon) t).whisker (dualEnds u)
    (dualEnds s)).appendRight q₃).appendLeft q₁
  simp only [rightTurn, List.map_nil, List.map_append, List.map_map, Function.comp_def,
    Slice.whisker, List.append_nil, List.nil_append, List.append_assoc] at c₁ h₂ h₃
  simp only [rightTurn, List.map_append, Slice.whisker,
    List.append_nil, List.nil_append, List.append_assoc]
  exact (c₁.trans (h₂.trans h₃)).symm

theorem wordIsotopic_leftTurn_append (hw : IsPath s w t) (hv : IsPath t v u) :
    WordIsotopic (dualEnds u) (dualEnds s) (leftTurn s u (w ++ v))
      (leftTurn t u v ++ leftTurn s t w) := by
  have pQ : IsPath [] (cupsWord (dualEnds s) ++ w.map (Slice.whisker · (dualEnds s) []))
      (dualEnds s ++ t) :=
    (show IsPath _ _ (dualEnds s ++ s) by
      simpa using isPath_cupsWord (Coupon := Coupon) (dualEnds s)).append
      (by simpa using hw.whisker (dualEnds s) [])
  have pV : IsPath (t ++ dualEnds u) (v.map (Slice.whisker · [] (dualEnds u)) ++ capsWord u) [] :=
    (show IsPath _ _ (u ++ dualEnds u) by simpa using hv.whisker [] (dualEnds u)).append
      (isPath_capsWord u)
  have c₁ := (wordIsotopic_comm pQ (isPath_leftTurn hv) []).symm.appendRight
    (v := (capsWord t).map (Slice.whisker · (dualEnds s) [])) (u := dualEnds s)
    (by simpa using (isPath_capsWord (Coupon := Coupon) t).whisker (dualEnds s) [])
  have c₂ := (wordIsotopic_comm (isPath_capsWord (Coupon := Coupon) t) pV []).symm.whisker
    (dualEnds s) []
  have q₁ : IsPath (dualEnds u)
      ((cupsWord (dualEnds s) ++ w.map (Slice.whisker · (dualEnds s) [])).map
        (Slice.whisker · [] (dualEnds u))) (dualEnds s ++ (t ++ dualEnds u)) := by
    simpa using pQ.whisker [] (dualEnds u)
  have q₂ : IsPath (Coupon := Coupon) (dualEnds s ++ (t ++ dualEnds u))
      ((cupsWord (dualEnds t)).map (Slice.whisker · (dualEnds s ++ t) (dualEnds u)))
      (dualEnds s ++ (t ++ (dualEnds t ++ (t ++ dualEnds u)))) := by
    simpa using (isPath_cupsWord (Coupon := Coupon) (dualEnds t)).whisker (dualEnds s ++ t)
      (dualEnds u)
  have q₃ : IsPath (dualEnds s ++ (t ++ dualEnds u))
      ((v.map (Slice.whisker · [] (dualEnds u)) ++ capsWord u).map
        (Slice.whisker · (dualEnds s) [])) (dualEnds s) := by
    simpa using pV.whisker (dualEnds s) []
  have h₂ := (c₂.cast (s' := dualEnds s ++ (t ++ (dualEnds t ++ (t ++ dualEnds u))))
    (t' := dualEnds s) (by simp) (by simp)).appendLeft (q₁.append q₂)
  have z : WordIsotopic (Coupon := Coupon) t t
      ((cupsWord (dualEnds t)).map (Slice.whisker · t []) ++
        (capsWord t).map (Slice.whisker · [] t)) [] := by
    simpa using wordIsotopic_cups_caps_left (Coupon := Coupon) (dualEnds t)
  have h₃ := ((z.whisker (dualEnds s) (dualEnds u)).appendRight q₃).appendLeft q₁
  simp only [leftTurn, List.map_nil, List.map_append, List.map_map, Function.comp_def,
    Slice.whisker, List.append_nil, List.nil_append, List.append_assoc] at c₁ h₂ h₃
  simp only [leftTurn, List.map_append, Slice.whisker,
    List.append_nil, List.nil_append, List.append_assoc]
  exact (c₁.trans (h₂.trans h₃)).symm

theorem wordIsotopic_rightTurn_leftTurn (h : IsPath s w t) :
    WordIsotopic s t (rightTurn (dualEnds t) (dualEnds s) (leftTurn s t w)) w := by
  have pA : IsPath (Coupon := Coupon) [] (cupsWord (dualEnds t)) (dualEnds t ++ t) := by
    simpa using isPath_cupsWord (Coupon := Coupon) (dualEnds t)
  have pB : IsPath (Coupon := Coupon) [] (cupsWord (dualEnds s)) (dualEnds s ++ s) := by
    simpa using isPath_cupsWord (Coupon := Coupon) (dualEnds s)
  have pC : IsPath (Coupon := Coupon) (s ++ (dualEnds s ++ t)) ((capsWord s).map
      (Slice.whisker · [] t)) t := by
    simpa using (isPath_capsWord (Coupon := Coupon) s).whisker [] t
  have pW : IsPath (s ++ (dualEnds s ++ (s ++ (dualEnds t ++ t))))
      (w.map (Slice.whisker · (s ++ dualEnds s) (dualEnds t ++ t)) ++
        (capsWord t).map (Slice.whisker · (s ++ dualEnds s) t))
      (s ++ (dualEnds s ++ t)) :=
    (show IsPath _ _ (s ++ (dualEnds s ++ (t ++ (dualEnds t ++ t)))) by
      simpa using h.whisker (s ++ dualEnds s) (dualEnds t ++ t)).append
      (by simpa using (isPath_capsWord (Coupon := Coupon) t).whisker (s ++ dualEnds s) t)
  have h₁ := ((wordIsotopic_comm pB pA []).symm.whisker s []).cast (s' := s)
    (t' := s ++ (dualEnds s ++ (s ++ (dualEnds t ++ t)))) (by simp) (by simp)
    |>.appendRight (pW.append pC)
  have pB' : IsPath (Coupon := Coupon) s ((cupsWord (dualEnds s)).map (Slice.whisker · s []))
      (s ++ (dualEnds s ++ s)) := by
    simpa using pB.whisker s []
  have h₂ := ((((wordIsotopic_comm h pA []).symm.whisker (s ++ dualEnds s) []).cast
    (s' := s ++ (dualEnds s ++ s)) (t' := s ++ (dualEnds s ++ (t ++ (dualEnds t ++ t))))
    (by simp) (by simp)).appendRight ((show IsPath _ _ (s ++ (dualEnds s ++ t)) by
      simpa using (isPath_capsWord (Coupon := Coupon) t).whisker (s ++ dualEnds s) t).append
        pC)).appendLeft pB'
  have z₁ : WordIsotopic (Coupon := Coupon) t t
      ((cupsWord (dualEnds t)).map (Slice.whisker · t []) ++
        (capsWord t).map (Slice.whisker · [] t)) [] := by
    simpa using wordIsotopic_cups_caps_left (Coupon := Coupon) (dualEnds t)
  have z₂ : WordIsotopic (Coupon := Coupon) s s
      ((cupsWord (dualEnds s)).map (Slice.whisker · s []) ++
        (capsWord s).map (Slice.whisker · [] s)) [] := by
    simpa using wordIsotopic_cups_caps_left (Coupon := Coupon) (dualEnds s)
  have pW' : IsPath (s ++ (dualEnds s ++ s)) (w.map (Slice.whisker · (s ++ dualEnds s) []))
      (s ++ (dualEnds s ++ t)) := by
    simpa using h.whisker (s ++ dualEnds s) []
  have h₃ := (((z₁.whisker (s ++ dualEnds s) []).cast (s' := s ++ (dualEnds s ++ t))
    (t' := s ++ (dualEnds s ++ t)) (by simp) (by simp)).appendRight pC).appendLeft
      (pB'.append pW')
  have h₄ := ((wordIsotopic_comm (isPath_capsWord (Coupon := Coupon) s) h []).symm.cast
    (s' := s ++ (dualEnds s ++ s)) (t' := t) (by simp) (by simp)).appendLeft pB'
  have h₅ := z₂.appendRight h
  simp only [List.map_nil, List.map_append, List.map_map, Function.comp_def, Slice.whisker,
    List.append_nil, List.nil_append, List.append_assoc] at h₁ h₂ h₃ h₄ h₅
  simp only [rightTurn, leftTurn, dualEnds_dualEnds, List.map_append, List.map_map,
    Function.comp_def, Slice.whisker, List.append_nil, List.nil_append, List.append_assoc]
  refine h₁.trans (h₂.trans (h₃.trans (h₄.trans ?_)))
  simpa using h₅

end SlicedTangle

end Canon
