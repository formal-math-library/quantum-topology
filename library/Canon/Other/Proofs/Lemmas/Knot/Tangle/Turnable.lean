import Canon.Other.Proofs.Lemmas.Knot.Tangle.Turning
import Mathlib.Data.List.Induction

/-!
# Both half turns of a diagram agree

A diagram turned half round to the right is isotopic to the same diagram turned half round to the
left. This holds for crossings, extrema and coupons, hence for all diagrams.
-/

namespace Canon

universe u v

namespace SlicedTangle

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {s t u : List (TangleEnd κ)} {w w' v : List (Slice κ Coupon)}

open Generator in
/-- A strand next to a new minimum can cross it on either side. -/
theorem wordIsotopic_cup_crossing (x a : TangleEnd κ) (o : Bool) :
    WordIsotopic (Coupon := Coupon) [x] [a, x, a.flip]
      [⟨[x], cup a, []⟩, ⟨[], crossing x a o, [a.flip]⟩]
      [⟨[], cup a, [x]⟩, ⟨[a], crossing a.flip x !o, []⟩] := by
  have h₁ := (((WordIsotopic.of_move (s := [x, a.flip]) (t := [x, a.flip])
    (Or.inl (Move.crossingPair (Coupon := Coupon) x a.flip o))
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) rfl).whisker [a] []).cast
    (s' := [a, x, a.flip]) (t' := [a, x, a.flip]) rfl rfl).symm.appendLeft
    (v := [⟨[x], cup a, []⟩, ⟨[], crossing x a o, [a.flip]⟩]) (u := [x])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
  have h₂ := (WordIsotopic.of_move (s := [x]) (t := [a, a.flip, x])
    (Or.inl (Move.slideCup (Coupon := Coupon) x a o))
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])).appendRight
    (v := [⟨[a], crossing a.flip x !o, []⟩]) (u := [a, x, a.flip])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
  simp only [List.map_cons, List.map_nil, Slice.whisker, List.append_nil, List.nil_append,
    List.cons_append] at h₁ h₂
  exact h₁.trans h₂

open Generator in
/-- A strand next to a new maximum can cross it on either side. -/
theorem wordIsotopic_crossing_cap (a b : TangleEnd κ) (o : Bool) :
    WordIsotopic (Coupon := Coupon) [a, b, a.flip] [b]
      [⟨[], crossing a b o, [a.flip]⟩, ⟨[b], cap a, []⟩]
      [⟨[a], crossing b a.flip !o, []⟩, ⟨[], cap a, [b]⟩] := by
  have p₁ : IsPath (Coupon := Coupon) [a, b, a.flip] [⟨[], crossing a b o, [a.flip]⟩]
      [b, a, a.flip] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have p₂ : IsPath (Coupon := Coupon) [a, b, a.flip]
      [⟨[a], crossing b a.flip !o, []⟩, ⟨[], cap a, [b]⟩] [b] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have h₁ := (WordIsotopic.of_move (s := [b, a, a.flip]) (t := [b])
    (Or.inl (Move.slideCap (Coupon := Coupon) b a !o))
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])).symm.appendLeft p₁
  have h₂ := ((WordIsotopic.of_move (s := [a, b]) (t := [a, b])
    (Or.inl (Move.crossingPair (Coupon := Coupon) a b o))
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) rfl).whisker []
    [a.flip]).cast (s' := [a, b, a.flip]) (t' := [a, b, a.flip]) rfl rfl |>.appendRight p₂
  simp only [List.map_cons, List.map_nil, Slice.whisker, List.nil_append,
    List.cons_append] at h₁ h₂
  exact h₁.trans h₂

/-- The half turns of a word to the right and to the left are isotopic. -/
def Turnable (s t : List (TangleEnd κ)) (w : List (Slice κ Coupon)) : Prop :=
  WordIsotopic (dualEnds t) (dualEnds s) (rightTurn s t w) (leftTurn s t w)

theorem turnable_nil (s : List (TangleEnd κ)) : Turnable (Coupon := Coupon) s s [] :=
  (wordIsotopic_rightTurn_nil s).trans (wordIsotopic_leftTurn_nil s).symm

theorem Turnable.append (hw : Turnable s t w) (hv : Turnable t u v) (pw : IsPath s w t)
    (pv : IsPath t v u) : Turnable s u (w ++ v) :=
  (wordIsotopic_rightTurn_append pw pv).trans
    ((WordIsotopic.append hv hw).trans (wordIsotopic_leftTurn_append pw pv).symm)

open Generator in
theorem Turnable.cons (a : TangleEnd κ) (h : Turnable s t w) (pw : IsPath s w t) :
    Turnable (a :: s) (a :: t) (w.map (Slice.whisker · [a] [])) := by
  have pc : IsPath (Coupon := Coupon) [a.flip, a] [⟨[], .cap a.flip, []⟩] [] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have pu : IsPath (Coupon := Coupon) [] [⟨[], .cup a.flip, []⟩] [a.flip, a] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have pP : IsPath [] (cupsWord s ++ w.map (Slice.whisker · [] (dualEnds s))) (t ++ dualEnds s) :=
    (isPath_cupsWord s).append (by simpa using pw.whisker [] (dualEnds s))
  have pQ : IsPath (s ++ dualEnds t) (w.map (Slice.whisker · [] (dualEnds t)) ++ capsWord t) [] :=
    (show IsPath _ _ (t ++ dualEnds t) by simpa using pw.whisker [] (dualEnds t)).append
      (isPath_capsWord t)
  have r₁ : IsPath (Coupon := Coupon) (dualEnds t ++ (t ++ (dualEnds s ++ [a.flip])))
      ((capsWord (dualEnds t)).map (Slice.whisker · [] (dualEnds s ++ [a.flip])))
      (dualEnds s ++ [a.flip]) := by
    simpa using (isPath_capsWord_dual (Coupon := Coupon) t).whisker [] (dualEnds s ++ [a.flip])
  have r₂ : IsPath (Coupon := Coupon) (dualEnds t ++ [a.flip])
      [⟨dualEnds t ++ [a.flip], .cup a, []⟩] (dualEnds t ++ [a.flip, a, a.flip]) := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have r₃ : IsPath (dualEnds t ++ [a.flip])
      ((cupsWord s ++ w.map (Slice.whisker · [] (dualEnds s))).map
        (Slice.whisker · (dualEnds t) [a.flip]))
      (dualEnds t ++ (t ++ (dualEnds s ++ [a.flip]))) := by
    simpa using pP.whisker (dualEnds t) [a.flip]
  have R₁ := (((wordIsotopic_comm pc pP []).symm.whisker (dualEnds t) [a.flip]).cast
    (s' := dualEnds t ++ [a.flip, a, a.flip]) (t' := dualEnds t ++ (t ++ (dualEnds s ++ [a.flip])))
    (by simp) (by simp)).appendRight r₁ |>.appendLeft r₂
  have R₂ := (wordIsotopic_cup_cap_left (Coupon := Coupon) a.flip (dualEnds t) []).appendRight
    (r₃.append r₁)
  have l₁ : IsPath (Coupon := Coupon) (dualEnds t ++ [a.flip])
      ((cupsWord (dualEnds s)).map (Slice.whisker · [] (dualEnds t ++ [a.flip])))
      (dualEnds s ++ (s ++ (dualEnds t ++ [a.flip]))) := by
    simpa using (isPath_cupsWord (Coupon := Coupon) (dualEnds s)).whisker []
      (dualEnds t ++ [a.flip])
  have l₂ : IsPath (Coupon := Coupon) (dualEnds s ++ [a.flip, a, a.flip])
      [⟨dualEnds s ++ [a.flip], .cap a, []⟩] (dualEnds s ++ [a.flip]) := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have l₃ : IsPath (dualEnds s ++ (s ++ (dualEnds t ++ [a.flip])))
      ((w.map (Slice.whisker · [] (dualEnds t)) ++ capsWord t).map
        (Slice.whisker · (dualEnds s) [a.flip])) (dualEnds s ++ [a.flip]) := by
    simpa using pQ.whisker (dualEnds s) [a.flip]
  have L₁ := (((wordIsotopic_comm pu pQ []).whisker (dualEnds s) [a.flip]).cast
    (s' := dualEnds s ++ (s ++ (dualEnds t ++ [a.flip]))) (t' := dualEnds s ++ [a.flip, a, a.flip])
    (by simp) (by simp)).appendRight l₂ |>.appendLeft l₁
  have L₂ := (wordIsotopic_cup_cap_right (Coupon := Coupon) a.flip (dualEnds s) []).appendLeft
    (l₁.append l₃)
  have M := WordIsotopic.whisker (show WordIsotopic _ _ _ _ from h) [] [a.flip]
  simp only [rightTurn, leftTurn, List.map_cons, List.map_nil, List.map_append, List.map_map,
    Function.comp_def, Slice.whisker, List.append_nil, List.nil_append, List.append_assoc,
    List.cons_append, TangleEnd.flip_flip] at R₁ R₂ L₁ L₂ M
  simp only [Turnable, rightTurn, leftTurn, cupsWord, capsWord, dualEnds_cons, cupsWord_append,
    capsWord_append, dualEnds_dualEnds, List.map_cons, List.map_nil, List.map_append, List.map_map,
    Function.comp_def, Slice.whisker, List.append_nil, List.nil_append, List.append_assoc,
    List.cons_append, TangleEnd.flip_flip]
  exact R₁.trans (R₂.trans (M.trans (L₂.symm.trans L₁.symm)))

open Generator in
theorem Turnable.concat (a : TangleEnd κ) (h : Turnable s t w) (pw : IsPath s w t) :
    Turnable (s ++ [a]) (t ++ [a]) (w.map (Slice.whisker · [] [a])) := by
  have pc : IsPath (Coupon := Coupon) [a, a.flip] [⟨[], .cap a, []⟩] [] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have pu : IsPath (Coupon := Coupon) [] [⟨[], .cup a, []⟩] [a, a.flip] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have pP : IsPath [] (cupsWord (dualEnds s) ++ w.map (Slice.whisker · (dualEnds s) []))
      (dualEnds s ++ t) :=
    (show IsPath _ _ (dualEnds s ++ s) by
      simpa using isPath_cupsWord (Coupon := Coupon) (dualEnds s)).append
      (by simpa using pw.whisker (dualEnds s) [])
  have pQ : IsPath (dualEnds t ++ s) (w.map (Slice.whisker · (dualEnds t) []) ++
      capsWord (dualEnds t)) [] :=
    (show IsPath _ _ (dualEnds t ++ t) by simpa using pw.whisker (dualEnds t) []).append
      (isPath_capsWord_dual t)
  have r₁ : IsPath (Coupon := Coupon) (a.flip :: dualEnds t)
      ((cupsWord s).map (Slice.whisker · (a.flip :: dualEnds t) []))
      (a.flip :: (dualEnds t ++ (s ++ dualEnds s))) := by
    simpa using (isPath_cupsWord (Coupon := Coupon) s).whisker (a.flip :: dualEnds t) []
  have r₂ : IsPath (Coupon := Coupon) (a.flip :: a :: a.flip :: dualEnds s)
      [⟨[], .cap a.flip, a.flip :: dualEnds s⟩] (a.flip :: dualEnds s) := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have r₃ : IsPath (a.flip :: (dualEnds t ++ (s ++ dualEnds s)))
      ((w.map (Slice.whisker · (dualEnds t) []) ++ capsWord (dualEnds t)).map
        (Slice.whisker · [a.flip] (dualEnds s))) (a.flip :: dualEnds s) := by
    simpa using pQ.whisker [a.flip] (dualEnds s)
  have R₁ := (((wordIsotopic_comm pQ pu []).symm.whisker [a.flip] (dualEnds s)).cast
    (s' := a.flip :: (dualEnds t ++ (s ++ dualEnds s)))
    (t' := a.flip :: a :: a.flip :: dualEnds s)
    (by simp) (by simp)).appendRight r₂ |>.appendLeft r₁
  have R₂ := (wordIsotopic_cup_cap_left (Coupon := Coupon) a.flip [] (dualEnds s)).appendLeft
    (r₁.append r₃)
  have l₁ : IsPath (Coupon := Coupon) (a.flip :: dualEnds t)
      [⟨[], .cup a.flip, a.flip :: dualEnds t⟩] (a.flip :: a :: a.flip :: dualEnds t) := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have l₂ : IsPath (Coupon := Coupon) (a.flip :: (dualEnds s ++ (t ++ dualEnds t)))
      ((capsWord t).map (Slice.whisker · (a.flip :: dualEnds s) [])) (a.flip :: dualEnds s) := by
    simpa using (isPath_capsWord (Coupon := Coupon) t).whisker (a.flip :: dualEnds s) []
  have l₃ : IsPath (a.flip :: dualEnds t)
      ((cupsWord (dualEnds s) ++ w.map (Slice.whisker · (dualEnds s) [])).map
        (Slice.whisker · [a.flip] (dualEnds t)))
      (a.flip :: (dualEnds s ++ (t ++ dualEnds t))) := by
    simpa using pP.whisker [a.flip] (dualEnds t)
  have L₁ := (((wordIsotopic_comm pP pc []).whisker [a.flip] (dualEnds t)).cast
    (s' := a.flip :: a :: a.flip :: dualEnds t)
    (t' := a.flip :: (dualEnds s ++ (t ++ dualEnds t)))
    (by simp) (by simp)).appendRight l₂ |>.appendLeft l₁
  have L₂ := (wordIsotopic_cup_cap_right (Coupon := Coupon) a.flip [] (dualEnds t)).appendRight
    (l₃.append l₂)
  have M := WordIsotopic.whisker (show WordIsotopic _ _ _ _ from h) [a.flip] []
  simp only [rightTurn, leftTurn, List.map_cons, List.map_nil, List.map_append, List.map_map,
    Function.comp_def, Slice.whisker, List.append_nil, List.nil_append, List.append_assoc,
    List.cons_append, TangleEnd.flip_flip] at R₁ R₂ L₁ L₂ M
  simp only [Turnable, rightTurn, leftTurn, cupsWord, capsWord, dualEnds_append, dualEnds_cons,
    dualEnds_nil, cupsWord_append, capsWord_append, List.map_cons,
    List.map_nil, List.map_append, List.map_map, Function.comp_def, Slice.whisker,
    List.append_nil, List.nil_append, List.append_assoc, List.cons_append, TangleEnd.flip_flip]
  exact R₁.trans (R₂.trans (M.trans (L₂.symm.trans L₁.symm)))

open Generator in
theorem turnable_crossing (a b : TangleEnd κ) (o : Bool) :
    Turnable (Coupon := Coupon) [a, b] [b, a] [⟨[], crossing a b o, []⟩] := by
  have rot : WordIsotopic (Coupon := Coupon) [a.flip, b.flip] [b.flip, a.flip]
      (rightTurn [a, b] [b, a] [⟨[], crossing a b o, []⟩])
      [⟨[], crossing a.flip b.flip o, []⟩] := by
    have e₁ := ((wordIsotopic_cup_crossing (Coupon := Coupon) a b o).whisker [a.flip, b.flip]
      [a.flip]).appendLeft (u := [a.flip, b.flip]) (v := [⟨[a.flip, b.flip], cup a, []⟩])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) |>.appendRight
      (u := [b.flip, a.flip]) (v := [⟨[a.flip], cap b.flip, [a, b.flip, a.flip]⟩,
        ⟨[], cap a.flip, [b.flip, a.flip]⟩])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
    have e₂ := ((wordIsotopic_comm (Coupon := Coupon) (s := [b.flip, b]) (t := [])
      (w := [⟨[], cap b.flip, []⟩]) (s' := [b.flip, a]) (t' := [a, b.flip])
      (v := [⟨[], crossing b.flip a !o, []⟩])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) []).symm.whisker
      [a.flip] [a.flip]).appendLeft (u := [a.flip, b.flip])
      (v := [⟨[a.flip, b.flip], cup a, []⟩, ⟨[a.flip, b.flip], cup b, [a, a.flip]⟩])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) |>.appendRight
      (u := [b.flip, a.flip]) (v := [⟨[], cap a.flip, [b.flip, a.flip]⟩])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
    have e₃ := (wordIsotopic_cup_cap_left (Coupon := Coupon) b.flip [a.flip]
      [a, a.flip]).appendLeft (u := [a.flip, b.flip]) (v := [⟨[a.flip, b.flip], cup a, []⟩])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) |>.appendRight
      (u := [b.flip, a.flip]) (v := [⟨[a.flip], crossing b.flip a !o, [a.flip]⟩,
        ⟨[], cap a.flip, [b.flip, a.flip]⟩])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
    have e₄ := ((wordIsotopic_cup_crossing (Coupon := Coupon) b.flip a !o).whisker [a.flip]
      []).appendRight (u := [b.flip, a.flip]) (v := [⟨[], cap a.flip, [b.flip, a.flip]⟩])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
    have e₅ := (wordIsotopic_comm (Coupon := Coupon) (s := [a.flip, a]) (t := [])
      (w := [⟨[], cap a.flip, []⟩]) (s' := [a.flip, b.flip]) (t' := [b.flip, a.flip])
      (v := [⟨[], crossing a.flip b.flip o, []⟩])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) []).symm.appendLeft
      (u := [a.flip, b.flip]) (v := [⟨[a.flip], cup a, [b.flip]⟩])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
    have e₆ := (wordIsotopic_cup_cap_left (Coupon := Coupon) a.flip [] [b.flip]).appendRight
      (u := [b.flip, a.flip]) (v := [⟨[], crossing a.flip b.flip o, []⟩])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
    simp only [List.map_cons, List.map_nil, Slice.whisker, List.append_nil,
      List.nil_append, List.cons_append, TangleEnd.flip_flip, Bool.not_not]
      at e₁ e₂ e₃ e₄ e₅ e₆
    simp only [rightTurn, cupsWord, capsWord, dualEnds_cons, dualEnds_nil, List.map_cons,
      List.map_nil, Slice.whisker, List.append_nil, List.nil_append,
      List.cons_append, TangleEnd.flip_flip]
    exact e₁.trans (e₂.trans (e₃.trans (e₄.trans (e₅.trans e₆))))
  have rot' : WordIsotopic (Coupon := Coupon) [a.flip, b.flip] [b.flip, a.flip]
      (leftTurn [a, b] [b, a] [⟨[], crossing a b o, []⟩])
      [⟨[], crossing a.flip b.flip o, []⟩] := by
    have e₁ := ((wordIsotopic_crossing_cap (Coupon := Coupon) a b o).whisker [b.flip, a.flip]
      [b.flip]).appendLeft (u := [a.flip, b.flip])
      (v := [⟨[], cup b.flip, [a.flip, b.flip]⟩, ⟨[b.flip], cup a.flip, [b, a.flip, b.flip]⟩])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) |>.appendRight
      (u := [b.flip, a.flip]) (v := [⟨[b.flip, a.flip], cap b, []⟩])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
    have e₂ := ((wordIsotopic_comm (Coupon := Coupon) (s := []) (t := [a.flip, a])
      (w := [⟨[], cup a.flip, []⟩]) (s' := [b, a.flip]) (t' := [a.flip, b])
      (v := [⟨[], crossing b a.flip !o, []⟩])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) []).whisker
      [b.flip] [b.flip]).appendLeft (u := [a.flip, b.flip])
      (v := [⟨[], cup b.flip, [a.flip, b.flip]⟩])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) |>.appendRight
      (u := [b.flip, a.flip])
      (v := [⟨[b.flip, a.flip], cap a, [b, b.flip]⟩, ⟨[b.flip, a.flip], cap b, []⟩])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
    have e₃ := (wordIsotopic_cup_cap_right (Coupon := Coupon) a.flip [b.flip]
      [b, b.flip]).appendLeft (u := [a.flip, b.flip])
      (v := [⟨[], cup b.flip, [a.flip, b.flip]⟩, ⟨[b.flip], crossing b a.flip !o, [b.flip]⟩])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) |>.appendRight
      (u := [b.flip, a.flip]) (v := [⟨[b.flip, a.flip], cap b, []⟩])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
    have e₄ := ((wordIsotopic_crossing_cap (Coupon := Coupon) b a.flip !o).whisker [b.flip]
      []).appendLeft (u := [a.flip, b.flip]) (v := [⟨[], cup b.flip, [a.flip, b.flip]⟩])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
    have e₅ := (wordIsotopic_comm (Coupon := Coupon) (s := []) (t := [b.flip, b])
      (w := [⟨[], cup b.flip, []⟩]) (s' := [a.flip, b.flip]) (t' := [b.flip, a.flip])
      (v := [⟨[], crossing a.flip b.flip o, []⟩])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) []).appendRight
      (u := [b.flip, a.flip]) (v := [⟨[b.flip], cap b, [a.flip]⟩])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
    have e₆ := (wordIsotopic_cup_cap_right (Coupon := Coupon) b.flip [] [a.flip]).appendLeft
      (u := [a.flip, b.flip]) (v := [⟨[], crossing a.flip b.flip o, []⟩])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
    simp only [List.map_cons, List.map_nil, Slice.whisker, List.append_nil,
      List.nil_append, List.cons_append, TangleEnd.flip_flip, Bool.not_not]
      at e₁ e₂ e₃ e₄ e₅ e₆
    simp only [leftTurn, cupsWord, capsWord, dualEnds_cons, dualEnds_nil, List.map_cons,
      List.map_nil, Slice.whisker, List.append_nil, List.nil_append,
      List.cons_append, TangleEnd.flip_flip]
    exact e₁.trans (e₂.trans (e₃.trans (e₄.trans (e₅.trans e₆))))
  exact (rot.trans rot'.symm).cast (by simp) (by simp)

open Generator in
theorem turnable_generator (g : Generator κ Coupon) : Turnable g.src g.tgt [⟨[], g, []⟩] := by
  cases g with
  | crossing a b o => exact turnable_crossing a b o
  | cup a =>
    have e₁ := (wordIsotopic_cup_cap_left (Coupon := Coupon) a.flip [a] []).appendRight
      (u := []) (v := [⟨[], cap a, []⟩])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
    have e₂ := (wordIsotopic_cup_cap_right (Coupon := Coupon) a [] [a.flip]).appendRight
      (u := []) (v := [⟨[], cap a, []⟩])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
    simp only [List.nil_append, List.cons_append, TangleEnd.flip_flip] at e₁ e₂
    simp only [Turnable, rightTurn, leftTurn, cupsWord, capsWord, Generator.src, Generator.tgt,
      dualEnds_cons, dualEnds_nil, List.map_cons, List.map_nil, Slice.whisker,
      List.append_nil, List.nil_append, List.cons_append, TangleEnd.flip_flip]
    exact e₁.trans e₂.symm
  | cap a =>
    have e₁ := (wordIsotopic_cup_cap_left (Coupon := Coupon) a [] [a.flip]).appendLeft
      (u := []) (v := [⟨[], cup a, []⟩])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
    have e₂ := (wordIsotopic_cup_cap_right (Coupon := Coupon) a.flip [a] []).appendLeft
      (u := []) (v := [⟨[], cup a, []⟩])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
    simp only [List.nil_append, List.cons_append, TangleEnd.flip_flip] at e₁ e₂
    simp only [Turnable, rightTurn, leftTurn, cupsWord, capsWord, Generator.src, Generator.tgt,
      dualEnds_cons, dualEnds_nil, List.map_cons, List.map_nil, Slice.whisker,
      List.append_nil, List.nil_append, List.cons_append, TangleEnd.flip_flip]
    exact e₁.trans e₂.symm
  | @coupon s t box =>
    have pb : IsPath s [(⟨[], .coupon box, []⟩ : Slice κ Coupon)] t := by
      simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
    refine WordIsotopic.of_move (Or.inr ?_) (isPath_rightTurn pb) (isPath_leftTurn pb)
    simpa [rightTurn, leftTurn, Slice.whisker, Generator.src, Generator.tgt] using
      CouponRule.turn box

theorem turnable_slice (x : Slice κ Coupon) : Turnable x.src x.tgt [x] := by
  obtain ⟨l, g, r⟩ := x
  have right : ∀ r, Turnable (g.src ++ r) (g.tgt ++ r) [(⟨[], g, r⟩ : Slice κ Coupon)] := by
    intro r
    induction r using List.reverseRecOn with
    | nil => simpa using turnable_generator g
    | append_singleton r a ih =>
      simpa [Slice.whisker] using ih.concat a (by simp [IsPath, Slice.src, Slice.tgt])
  induction l with
  | nil => simpa [Slice.src, Slice.tgt] using right r
  | cons a l ih =>
    simpa [Slice.src, Slice.tgt, Slice.whisker] using ih.cons a (by simp [IsPath])

/-- Every diagram turned half round to the right is isotopic to it turned half round to the
left. -/
theorem turnable (h : IsPath s w t) : Turnable s t w := by
  induction w generalizing s with
  | nil =>
    obtain rfl : s = t := h
    exact turnable_nil s
  | cons x w ih =>
    obtain ⟨rfl, h⟩ := h
    exact (turnable_slice x).append (ih h) (by simp [IsPath]) h

/-- A diagram turned half round twice to the right is isotopic to itself. -/
theorem wordIsotopic_rightTurn_rightTurn (h : IsPath s w t) :
    WordIsotopic s t (rightTurn (dualEnds t) (dualEnds s) (rightTurn s t w)) w :=
  ((WordIsotopic.rightTurn (turnable h)).cast (dualEnds_dualEnds s) (dualEnds_dualEnds t)).trans
    (wordIsotopic_rightTurn_leftTurn h)

end SlicedTangle

end Canon
