import Canon.Other.Proofs.Lemmas.Knot.Tangle.WordIsotopy

/-!
# Bundles of strands crossing one another

A strand, and so a whole bundle, can be carried across any sliced diagram, on top of it or under
it, and carrying it back undoes this: the crossings of bundles are natural isomorphisms.
-/

namespace Canon

universe u v

namespace SlicedTangle

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {s t u s' t' : List (TangleEnd κ)} {w w' v : List (Slice κ Coupon)}

theorem isPath_passRight (x : TangleEnd κ) (o : Bool) (s : List (TangleEnd κ)) :
    IsPath (Coupon := Coupon) (x :: s) (passRight x o s) (s ++ [x]) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    refine ⟨rfl, ?_⟩
    simpa [Slice.tgt, Generator.tgt] using ih.whisker [a] []

theorem passRight_append (x : TangleEnd κ) (o : Bool) (s t : List (TangleEnd κ)) :
    passRight (Coupon := Coupon) x o (s ++ t) = (passRight x o s).map (Slice.whisker · [] t) ++
      (passRight x o t).map (Slice.whisker · s []) := by
  induction s with
  | nil => simp [passRight]
  | cons a s ih => simp [passRight, ih, Slice.whisker, Function.comp_def]

theorem isPath_braidWord (o : Bool) (s t : List (TangleEnd κ)) :
    IsPath (Coupon := Coupon) (s ++ t) (braidWord o s t) (t ++ s) := by
  induction s with
  | nil => simp [braidWord, IsPath]
  | cons a s ih =>
    refine IsPath.append (t := a :: (t ++ s)) ?_ ?_
    · simpa using ih.whisker [a] []
    · simpa using (isPath_passRight a o t).whisker [] s

@[simp]
theorem braidWord_nil_left (o : Bool) (t : List (TangleEnd κ)) :
    braidWord (Coupon := Coupon) o [] t = [] := rfl

@[simp]
theorem braidWord_nil_right (o : Bool) (s : List (TangleEnd κ)) :
    braidWord (Coupon := Coupon) o s [] = [] := by
  induction s with
  | nil => rfl
  | cons a s ih => simp [braidWord, ih, passRight]

theorem braidWord_append_left (o : Bool) (s s' t : List (TangleEnd κ)) :
    braidWord (Coupon := Coupon) o (s ++ s') t = (braidWord o s' t).map (Slice.whisker · s []) ++
      (braidWord o s t).map (Slice.whisker · [] s') := by
  induction s with
  | nil => simp [braidWord]
  | cons a s ih => simp [braidWord, ih, Slice.whisker, Function.comp_def]

theorem wordIsotopic_braidWord_append_right (o : Bool) (s t u : List (TangleEnd κ)) :
    WordIsotopic (Coupon := Coupon) (s ++ (t ++ u)) (t ++ (u ++ s)) (braidWord o s (t ++ u))
      ((braidWord o s t).map (Slice.whisker · [] u) ++
        (braidWord o s u).map (Slice.whisker · t [])) := by
  induction s with
  | nil => exact .of_eq (by simp [IsPath]) (by simp)
  | cons a s ih =>
    have h₁ := (ih.whisker [a] []).appendRight (v := (passRight a o (t ++ u)).map
      (Slice.whisker · [] s)) (u := t ++ (u ++ a :: s))
      (by simpa using (isPath_passRight a o (t ++ u)).whisker [] s)
    have h₂ := (wordIsotopic_comm (isPath_passRight (Coupon := Coupon) a o t)
      (isPath_braidWord (Coupon := Coupon) o s u) []).symm
    have hl : IsPath (Coupon := Coupon) (a :: (s ++ (t ++ u)))
        ((braidWord o s t).map (Slice.whisker · [a] u)) (a :: (t ++ (s ++ u))) := by
      simpa using (isPath_braidWord o s t).whisker [a] u
    have hr : IsPath (Coupon := Coupon) (t ++ a :: (u ++ s))
        ((passRight a o u).map (Slice.whisker · t s)) (t ++ (u ++ a :: s)) := by
      simpa using (isPath_passRight a o u).whisker t s
    have h₃ := ((h₂.cast (by simp) (by simp)).appendRight hr).appendLeft hl
    simp only [passRight_append, List.map_append, map_whisker_map_whisker, List.append_nil,
      List.nil_append, List.append_assoc, List.cons_append] at h₁ h₃
    simp only [braidWord, passRight_append, List.map_append, map_whisker_map_whisker,
      List.append_nil, List.nil_append, List.append_assoc, List.cons_append]
    exact h₁.trans h₃

/-- Carrying a strand across and back again does nothing. -/
theorem wordIsotopic_passRight_back (x : TangleEnd κ) (o : Bool) (s : List (TangleEnd κ)) :
    WordIsotopic (Coupon := Coupon) (x :: s) (x :: s)
      (passRight x o s ++ braidWord (!o) s [x]) [] := by
  induction s with
  | nil => exact .refl rfl
  | cons a s ih =>
    have h₁ : IsPath (Coupon := Coupon) (x :: a :: s) [⟨[], .crossing x a o, s⟩] (a :: x :: s) := by
      simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
    have h₂ : IsPath (Coupon := Coupon) (a :: x :: s) [⟨[], .crossing a x !o, s⟩]
        (x :: a :: s) := by
      simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
    have h₃ := ((ih.whisker [a] []).cast (by simp) (by simp)).appendRight h₂ |>.appendLeft h₁
    have h₄ := (WordIsotopic.of_move (s := [x, a]) (t := [x, a])
      (Or.inl (Move.crossingPair (Coupon := Coupon) x a o))
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) rfl).whisker [] s
    simp only [List.map_cons, List.map_nil, List.map_append, Slice.whisker, List.append_nil,
      List.nil_append, List.append_assoc, List.cons_append] at h₃ h₄
    simp only [passRight, braidWord, List.map_cons, List.map_nil, Slice.whisker,
      List.append_nil, List.nil_append, List.cons_append]
    exact h₃.trans h₄

/-- Carrying a strand back and across again does nothing. -/
theorem wordIsotopic_back_passRight (x : TangleEnd κ) (o : Bool) (s : List (TangleEnd κ)) :
    WordIsotopic (Coupon := Coupon) (s ++ [x]) (s ++ [x])
      (braidWord (!o) s [x] ++ passRight x o s) [] := by
  induction s with
  | nil => exact .refl rfl
  | cons a s ih =>
    have h₁ : IsPath (Coupon := Coupon) (a :: (s ++ [x]))
        ((braidWord (!o) s [x]).map (Slice.whisker · [a] [])) (a :: x :: s) := by
      simpa using (isPath_braidWord (!o) s [x]).whisker [a] []
    have h₂ : IsPath (Coupon := Coupon) (a :: x :: s)
        ((passRight x o s).map (Slice.whisker · [a] [])) (a :: (s ++ [x])) := by
      simpa using (isPath_passRight x o s).whisker [a] []
    have h₃ := (((WordIsotopic.of_move (s := [a, x]) (t := [a, x])
      (Or.inl (Move.crossingPair (Coupon := Coupon) a x !o))
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) rfl).whisker [] s).cast
      (by simp) (by simp)).appendRight h₂ |>.appendLeft h₁
    have h₄ := (ih.whisker [a] []).cast (s' := a :: (s ++ [x])) (t' := a :: (s ++ [x]))
      (by simp) (by simp)
    simp only [List.map_cons, List.map_nil, List.map_append, Slice.whisker, List.append_nil,
      List.nil_append, List.cons_append, Bool.not_not] at h₃ h₄
    simp only [passRight, braidWord, List.map_cons, List.map_nil, Slice.whisker,
      List.append_nil, List.nil_append, List.append_assoc, List.cons_append]
    exact h₃.trans h₄

/-- A bundle carried across another and back does nothing. -/
theorem wordIsotopic_braidWord_back (o : Bool) (s t : List (TangleEnd κ)) :
    WordIsotopic (Coupon := Coupon) (s ++ t) (s ++ t)
      (braidWord o s t ++ braidWord (!o) t s) [] := by
  induction s with
  | nil => exact .of_eq (by simp [IsPath]) (by simp)
  | cons a s ih =>
    have h₀ := isPath_braidWord (Coupon := Coupon) o (a :: s) t
    have h₁ := (wordIsotopic_braidWord_append_right (Coupon := Coupon) (!o) t [a] s).appendLeft
      (v := braidWord o (a :: s) t) (u := a :: (s ++ t)) (by simpa using h₀)
    have hl : IsPath (Coupon := Coupon) (a :: (s ++ t))
        ((braidWord o s t).map (Slice.whisker · [a] [])) (a :: (t ++ s)) := by
      simpa using (isPath_braidWord o s t).whisker [a] []
    have hr : IsPath (Coupon := Coupon) (a :: (t ++ s))
        ((braidWord (!o) t s).map (Slice.whisker · [a] [])) (a :: (s ++ t)) := by
      simpa using (isPath_braidWord (!o) t s).whisker [a] []
    have h₂ := (((wordIsotopic_passRight_back (Coupon := Coupon) a o t).whisker [] s).cast
      (s' := a :: (t ++ s)) (t' := a :: (t ++ s)) (by simp) (by simp)).appendRight hr
      |>.appendLeft hl
    have h₃ := (ih.whisker [a] []).cast (s' := a :: (s ++ t)) (t' := a :: (s ++ t))
      (by simp) (by simp)
    simp only [braidWord, List.map_append, List.map_nil, List.nil_append, List.append_assoc,
      List.cons_append] at h₁ h₂ h₃
    simp only [braidWord, List.append_assoc, List.cons_append]
    exact h₁.trans (h₂.trans h₃)

/-- The strand `x` can be carried across the diagram of `w`. -/
def CanPass (x : TangleEnd κ) (o : Bool) (s t : List (TangleEnd κ))
    (w : List (Slice κ Coupon)) : Prop :=
  WordIsotopic (x :: s) (t ++ [x]) (w.map (Slice.whisker · [x] []) ++ passRight x o t)
    (passRight x o s ++ w.map (Slice.whisker · [] [x]))

theorem CanPass.of_inverse {x : TangleEnd κ} {o : Bool} (h : CanPass x o s t w)
    (hl : WordIsotopic t t (v ++ w) []) (hr : WordIsotopic s s (w ++ v) [])
    (hv : IsPath t v s) : CanPass x o t s v := by
  have pv : IsPath (x :: t) (v.map (Slice.whisker · [x] [])) (x :: s) := by
    simpa using hv.whisker [x] []
  have pv' : IsPath (t ++ [x]) (v.map (Slice.whisker · [] [x])) (s ++ [x]) := by
    simpa using hv.whisker [] [x]
  have h₁ := (((hl.whisker [x] []).cast (s' := x :: t) (t' := x :: t) (by simp) (by simp)).symm
    ).appendRight ((isPath_passRight (Coupon := Coupon) x o t).append pv')
  have h₂ := (h.appendRight pv').appendLeft pv
  have h₃ := (((hr.whisker [] [x]).cast (s' := s ++ [x]) (t' := s ++ [x]) (by simp) (by simp)
    ).appendLeft (isPath_passRight (Coupon := Coupon) x o s)).appendLeft pv
  simp only [List.map_append, List.map_nil, List.append_assoc, List.append_nil,
    List.nil_append] at h₁ h₂ h₃
  exact (h₁.trans (h₂.trans h₃)).symm

theorem canPass_crossing_over (x a b : TangleEnd κ) :
    CanPass (Coupon := Coupon) x true [a, b] [b, a] [⟨[], .crossing a b true, []⟩] := by
  refine (WordIsotopic.of_move (Or.inl ?_) ?_ ?_).symm
  · simpa [passRight, Slice.whisker] using Move.triangle (Coupon := Coupon) x a b
  · simp [passRight, Slice.whisker, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  · simp [passRight, Slice.whisker, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]

theorem canPass_crossing_under (x a b : TangleEnd κ) :
    CanPass (Coupon := Coupon) x false [a, b] [b, a] [⟨[], .crossing a b true, []⟩] := by
  have tri : WordIsotopic (Coupon := Coupon) [a, b, x] [x, b, a]
      ([⟨[], .crossing a b true, [x]⟩] ++ braidWord true [b, a] [x])
      (braidWord true [a, b] [x] ++ [⟨[x], .crossing a b true, []⟩]) := by
    refine (WordIsotopic.of_move (Or.inl ?_) ?_ ?_)
    · simpa [braidWord, passRight, Slice.whisker] using Move.triangle (Coupon := Coupon) a b x
    all_goals
      simp [braidWord, passRight, Slice.whisker, IsPath, Slice.src, Slice.tgt, Generator.src,
        Generator.tgt]
  have e := wordIsotopic_passRight_back (Coupon := Coupon) x false [a, b]
  have e' := wordIsotopic_back_passRight (Coupon := Coupon) x false [b, a]
  have p₁ : IsPath (Coupon := Coupon) [x, a, b]
      ([⟨[x], .crossing a b true, []⟩] ++ passRight x false [b, a]) [b, a, x] := by
    simp [passRight, Slice.whisker, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have p₂ : IsPath (Coupon := Coupon) [x, a, b]
      (passRight x false [a, b] ++ [⟨[], .crossing a b true, [x]⟩]) [b, a, x] := by
    simp [passRight, Slice.whisker, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have h₁ := e.symm.appendRight p₁
  have h₂ := (tri.symm.appendRight (isPath_passRight (Coupon := Coupon) x false [b, a])
    ).appendLeft (isPath_passRight (Coupon := Coupon) x false [a, b])
  have h₃ := e'.appendLeft p₂
  simp only [Bool.not_false, List.append_assoc, List.append_nil, List.nil_append] at h₁ h₂ h₃
  exact h₁.trans (h₂.trans h₃)

theorem canPass_generator (x : TangleEnd κ) (o : Bool) (g : Generator κ Coupon) :
    CanPass x o g.src g.tgt [⟨[], g, []⟩] := by
  cases g with
  | crossing a b o' =>
    have cancel (a b : TangleEnd κ) (o' : Bool) : WordIsotopic (Coupon := Coupon) [a, b] [a, b]
        [⟨[], .crossing a b o', []⟩, ⟨[], .crossing b a !o', []⟩] [] :=
      .of_move (Or.inl (.crossingPair a b o'))
        (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) rfl
    have pos (a b : TangleEnd κ) :
        CanPass (Coupon := Coupon) x o [a, b] [b, a] [⟨[], .crossing a b true, []⟩] := by
      cases o
      · exact canPass_crossing_under x a b
      · exact canPass_crossing_over x a b
    cases o'
    · exact (pos b a).of_inverse (cancel a b false) (cancel b a true)
        (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
    · exact pos a b
  | cup a =>
    refine WordIsotopic.of_move (Or.inl ?_) ?_ ?_
    · simpa [passRight, Slice.whisker, Generator.tgt, Generator.src] using
        Move.slideCup (Coupon := Coupon) x a o
    all_goals
      simp [passRight, Slice.whisker, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  | cap a =>
    refine (WordIsotopic.of_move (Or.inl ?_) ?_ ?_).symm
    · simpa [passRight, Slice.whisker, Generator.tgt, Generator.src] using
        Move.slideCap (Coupon := Coupon) x a o
    all_goals
      simp [passRight, Slice.whisker, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  | @coupon s t box =>
    refine WordIsotopic.of_move (Or.inr ?_) ?_ ?_
    · simpa [Slice.whisker, Generator.tgt, Generator.src] using CouponRule.slide box x o
    · exact ⟨by simp [Slice.src, Slice.whisker, Generator.src],
        by simpa [Slice.tgt, Slice.whisker, Generator.tgt] using isPath_passRight x o t⟩
    · exact (isPath_passRight x o s).append
        (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt])

theorem canPass_slice (x : TangleEnd κ) (o : Bool) (y : Slice κ Coupon) :
    CanPass x o y.src y.tgt [y] := by
  obtain ⟨l, g, r⟩ := y
  have pg : IsPath g.src [(⟨[], g, []⟩ : Slice κ Coupon)] g.tgt := by
    simp [IsPath, Slice.src, Slice.tgt]
  have c₁ := (wordIsotopic_comm (isPath_passRight (Coupon := Coupon) x o l) pg []).symm.whisker [] r
  have m := (canPass_generator x o g).whisker l r
  have c₂ := (wordIsotopic_comm pg (isPath_passRight (Coupon := Coupon) x o r) []).whisker l []
  have pl : IsPath (Coupon := Coupon) (x :: (l ++ (g.src ++ r)))
      ((passRight x o l).map (Slice.whisker · [] (g.src ++ r))) (l ++ x :: (g.src ++ r)) := by
    simpa using (isPath_passRight x o l).whisker [] (g.src ++ r)
  have pm : IsPath (Coupon := Coupon) (l ++ x :: (g.src ++ r))
      ((passRight x o g.src).map (Slice.whisker · l r)) (l ++ (g.src ++ x :: r)) := by
    simpa using (isPath_passRight x o g.src).whisker l r
  have pt : IsPath (Coupon := Coupon) (l ++ x :: (g.tgt ++ r))
      ((passRight x o g.tgt).map (Slice.whisker · l r)) (l ++ (g.tgt ++ x :: r)) := by
    simpa using (isPath_passRight x o g.tgt).whisker l r
  have pr : IsPath (Coupon := Coupon) (l ++ (g.tgt ++ x :: r))
      ((passRight x o r).map (Slice.whisker · (l ++ g.tgt) [])) (l ++ (g.tgt ++ (r ++ [x]))) := by
    simpa using (isPath_passRight x o r).whisker (l ++ g.tgt) []
  have h₁ := (c₁.cast (s' := x :: (l ++ (g.src ++ r))) (t' := l ++ x :: (g.tgt ++ r))
    (by simp) (by simp)).appendRight (pt.append pr)
  have h₂ := ((m.cast (s' := l ++ x :: (g.src ++ r)) (t' := l ++ (g.tgt ++ x :: r))
    (by simp) (by simp)).appendRight pr).appendLeft pl
  have h₃ := (c₂.cast (s' := l ++ (g.src ++ x :: r)) (t' := l ++ (g.tgt ++ (r ++ [x])))
    (by simp) (by simp)).appendLeft (pl.append pm)
  simp only [List.map_cons, List.map_nil, List.map_append, Slice.whisker, List.map_map,
    Function.comp_def, List.append_nil, List.nil_append, List.append_assoc,
    List.cons_append] at h₁ h₂ h₃
  simp only [CanPass, Slice.src, Slice.tgt, passRight_append, List.map_cons, List.map_nil,
    List.map_append, Slice.whisker, List.map_map, Function.comp_def, List.append_nil,
    List.nil_append, List.append_assoc, List.cons_append]
  exact h₁.trans (h₂.trans h₃)

/-- A strand can be carried across every diagram. -/
theorem canPass (x : TangleEnd κ) (o : Bool) (h : IsPath s w t) : CanPass x o s t w := by
  induction w generalizing s with
  | nil =>
    obtain rfl : s = t := h
    exact .of_eq (isPath_passRight x o s) (by simp)
  | cons y w ih =>
    obtain ⟨rfl, h⟩ := h
    have py : IsPath (x :: y.src) [y.whisker [x] []] (x :: y.tgt) := by
      simp [IsPath, Slice.src_whisker, Slice.tgt_whisker]
    have pw : IsPath (y.tgt ++ [x]) (w.map (Slice.whisker · [] [x])) (t ++ [x]) := by
      simpa using h.whisker [] [x]
    have h₁ := (ih h).appendLeft py
    have h₂ := (canPass_slice x o y).appendRight pw
    simp only [CanPass, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
      List.nil_append] at h₁ h₂ ⊢
    exact h₁.trans h₂

/-- The crossing of bundles is natural in the bundle that starts on the right. -/
theorem wordIsotopic_braidWord_natural_right (o : Bool) (u : List (TangleEnd κ))
    (h : IsPath s w t) :
    WordIsotopic (u ++ s) (t ++ u) (w.map (Slice.whisker · u []) ++ braidWord o u t)
      (braidWord o u s ++ w.map (Slice.whisker · [] u)) := by
  induction u with
  | nil => exact .of_eq (by simpa using h) (by simp)
  | cons a u ih =>
    have p₁ : IsPath (Coupon := Coupon) (a :: (t ++ u))
        ((passRight a o t).map (Slice.whisker · [] u)) (t ++ a :: u) := by
      simpa using (isPath_passRight a o t).whisker [] u
    have p₂ : IsPath (Coupon := Coupon) (a :: (u ++ s))
        ((braidWord o u s).map (Slice.whisker · [a] [])) (a :: (s ++ u)) := by
      simpa using (isPath_braidWord o u s).whisker [a] []
    have h₁ := ((ih.whisker [a] []).cast (s' := a :: (u ++ s)) (t' := a :: (t ++ u))
      (by simp) (by simp)).appendRight p₁
    have h₂ := ((WordIsotopic.whisker (canPass a o h) [] u).cast
      (s' := a :: (s ++ u)) (t' := t ++ a :: u) (by simp) (by simp)).appendLeft p₂
    simp only [List.map_append, map_whisker_map_whisker, List.append_nil, List.nil_append,
      List.append_assoc, List.cons_append] at h₁ h₂
    simp only [braidWord, List.append_assoc, List.cons_append]
    exact h₁.trans h₂

/-- The crossing of bundles is natural in the bundle that starts on the left. -/
theorem wordIsotopic_braidWord_natural_left (o : Bool) (u : List (TangleEnd κ))
    (h : IsPath s w t) :
    WordIsotopic (s ++ u) (u ++ t) (w.map (Slice.whisker · [] u) ++ braidWord o t u)
      (braidWord o s u ++ w.map (Slice.whisker · u [])) := by
  have e₁ : WordIsotopic (Coupon := Coupon) (s ++ u) (s ++ u)
      (braidWord o s u ++ braidWord (!o) u s) [] := wordIsotopic_braidWord_back o s u
  have e₂ : WordIsotopic (Coupon := Coupon) (t ++ u) (t ++ u)
      (braidWord o t u ++ braidWord (!o) u t) [] := wordIsotopic_braidWord_back o t u
  have e₃ : WordIsotopic (Coupon := Coupon) (u ++ t) (u ++ t)
      (braidWord (!o) u t ++ braidWord o t u) [] := by
    simpa using wordIsotopic_braidWord_back (!o) u t
  have pw : IsPath (s ++ u) (w.map (Slice.whisker · [] u)) (t ++ u) := by
    simpa using h.whisker [] u
  have pw' : IsPath (u ++ s) (w.map (Slice.whisker · u [])) (u ++ t) := by
    simpa using h.whisker u []
  have h₁ := e₁.symm.appendRight (pw.append (isPath_braidWord o t u))
  have h₂ := ((wordIsotopic_braidWord_natural_right (!o) u h).symm.appendLeft
    (isPath_braidWord o s u)).appendRight (isPath_braidWord o t u)
  have h₃ := e₃.appendLeft ((isPath_braidWord o s u).append pw')
  simp only [List.append_assoc, List.append_nil, List.nil_append] at h₁ h₂ h₃
  exact h₁.trans (h₂.trans h₃)

end SlicedTangle

end Canon
