import Canon.Other.Proofs.Knot.Tangle.DiagramRibbon
import Canon.Other.Proofs.Lemmas.Knot.Tangle.DiagramGenerators
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Turnable
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LeftDuality

/-!
# A sliced diagram turned over about a horizontal axis

Turning the plane half round in space about a horizontal line exchanges top and bottom and the two
sides of the plane. A coupon-free closed sliced diagram is isotopic by Turaev moves to the diagram
turned over: the pairing of a line with its turned copy beside it by maxima is natural in the
diagram.
-/

open CategoryTheory MonoidalCategory

namespace Canon.SlicedTangle

universe u

variable {κ : Type u}

/-- An elementary tangle turned over: the strand from the upper right now comes from the lower
right, and stays over or under as before when seen from the new lower left. -/
def Generator.overturn : Generator κ (NoCoupon κ) → Generator κ (NoCoupon κ)
  | .crossing a b o => .crossing (TangleEnd.flip b) (TangleEnd.flip a) o
  | .cup a => .cap (TangleEnd.flip a)
  | .cap a => .cup (TangleEnd.flip a)
  | .coupon box => box.elim

@[simp]
theorem Generator.src_overturn (g : Generator κ (NoCoupon κ)) :
    g.overturn.src = g.tgt.map TangleEnd.flip := by
  cases g with
  | coupon box => exact box.elim
  | _ => simp [Generator.overturn, Generator.src, Generator.tgt]

@[simp]
theorem Generator.tgt_overturn (g : Generator κ (NoCoupon κ)) :
    g.overturn.tgt = g.src.map TangleEnd.flip := by
  cases g with
  | coupon box => exact box.elim
  | _ => simp [Generator.overturn, Generator.src, Generator.tgt]

/-- A slice turned over. -/
def Slice.overturn (x : Slice κ (NoCoupon κ)) : Slice κ (NoCoupon κ) :=
  ⟨x.left.map TangleEnd.flip, x.gen.overturn, x.right.map TangleEnd.flip⟩

/-- A word of slices turned over. -/
def overturnWord (w : List (Slice κ (NoCoupon κ))) : List (Slice κ (NoCoupon κ)) :=
  w.reverse.map Slice.overturn

@[simp]
theorem overturnWord_nil : overturnWord ([] : List (Slice κ (NoCoupon κ))) = [] := rfl

@[simp]
theorem overturnWord_cons (x : Slice κ (NoCoupon κ)) (w : List (Slice κ (NoCoupon κ))) :
    overturnWord (x :: w) = overturnWord w ++ [x.overturn] := by
  simp [overturnWord]

theorem overturnWord_append (w v : List (Slice κ (NoCoupon κ))) :
    overturnWord (w ++ v) = overturnWord v ++ overturnWord w := by
  simp [overturnWord]

theorem overturnWord_whisker (w : List (Slice κ (NoCoupon κ))) (l r : List (TangleEnd κ)) :
    overturnWord (w.map (Slice.whisker · l r)) =
      (overturnWord w).map (Slice.whisker · (l.map TangleEnd.flip) (r.map TangleEnd.flip)) := by
  simp [overturnWord, ← List.map_reverse, Function.comp_def, Slice.overturn, Slice.whisker]

theorem IsPath.overturn {s t : List (TangleEnd κ)} {w : List (Slice κ (NoCoupon κ))}
    (h : IsPath s w t) :
    IsPath (t.map TangleEnd.flip) (overturnWord w) (s.map TangleEnd.flip) := by
  induction w generalizing s with
  | nil => exact (congrArg (List.map TangleEnd.flip) (show s = t from h)).symm
  | cons x w ih =>
    rw [overturnWord_cons]
    refine (ih h.2).append ⟨?_, ?_⟩
    · simp [Slice.overturn, Slice.src, Slice.tgt]
    · simp [IsPath, Slice.overturn, Slice.tgt, ← h.1, Slice.src]

/-- The maximum that pairs an end with its turned copy on its right, after a crossing if the end
points up. -/
def foldEnd (a : TangleEnd κ) : List (Slice κ (NoCoupon κ)) :=
  if a.2 then
    [⟨[], .crossing a (TangleEnd.flip a) true, []⟩, ⟨[], .cap (TangleEnd.flip a), []⟩]
  else [⟨[], .cap a, []⟩]

/-- The maxima that pair a line with its turned copy on its right. -/
def foldWord : List (TangleEnd κ) → List (Slice κ (NoCoupon κ))
  | [] => []
  | a :: t => (braidWord (Coupon := NoCoupon κ) true t [TangleEnd.flip a]).map
      (Slice.whisker · [a] (t.map TangleEnd.flip)) ++
      ((foldEnd a).map (Slice.whisker · [] (t ++ t.map TangleEnd.flip)) ++ foldWord t)

/-- A line of ends turned over. -/
abbrev turnedEnds (t : List (TangleEnd κ)) : List (TangleEnd κ) :=
  t.map TangleEnd.flip

theorem isPath_foldEnd (a : TangleEnd κ) : IsPath [a, TangleEnd.flip a] (foldEnd a) [] := by
  unfold foldEnd
  split_ifs <;> simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]

theorem isPath_foldWord : ∀ t : List (TangleEnd κ), IsPath (t ++ turnedEnds t) (foldWord t) []
  | [] => rfl
  | a :: t => by
    refine IsPath.append (t := a :: TangleEnd.flip a :: (t ++ turnedEnds t)) ?_ (IsPath.append ?_
      (isPath_foldWord t))
    · simpa using (isPath_braidWord true t [TangleEnd.flip a]).whisker [a] (turnedEnds t)
    · simpa using (isPath_foldEnd a).whisker [] (t ++ turnedEnds t)

theorem wordIsotopic_foldWord_append : ∀ u v : List (TangleEnd κ),
    WordIsotopic (u ++ (v ++ (turnedEnds u ++ turnedEnds v))) [] (foldWord (u ++ v))
      ((braidWord (Coupon := NoCoupon κ) true v (turnedEnds u)).map
          (Slice.whisker · u (turnedEnds v)) ++
        ((foldWord u).map (Slice.whisker · [] (v ++ turnedEnds v)) ++ foldWord v))
  | [], v => .of_eq (by simpa using isPath_foldWord v) (by simp [foldWord])
  | a :: u, v => by
    set a' := TangleEnd.flip a with ha
    -- the end `a` and its copy are paired first; the rest is the statement for `u`
    have ih := wordIsotopic_foldWord_append u v
    have hβ := (wordIsotopic_braidWord_append_right (Coupon := NoCoupon κ) true v [a']
      (turnedEnds u)).whisker (a :: u) (turnedEnds v)
    have pW : IsPath (a :: (u ++ [a']))
        ((braidWord (Coupon := NoCoupon κ) true u [a']).map (Slice.whisker · [a] []) ++
          (foldEnd a).map (Slice.whisker · [] u)) u := by
      refine IsPath.append (t := [a, a'] ++ u) ?_ ?_
      · simpa using (isPath_braidWord (Coupon := NoCoupon κ) true u [a']).whisker [a] []
      · simpa using (isPath_foldEnd a).whisker [] u
    have hc := (wordIsotopic_comm pW
      (isPath_braidWord (Coupon := NoCoupon κ) true v (turnedEnds u)) []).whisker [] (turnedEnds v)
    have p₁ : IsPath (a :: (u ++ (v ++ (a' :: (turnedEnds u ++ turnedEnds v)))))
        ((braidWord (Coupon := NoCoupon κ) true (u ++ v) [a']).map
          (Slice.whisker · [a] (turnedEnds u ++ turnedEnds v)))
        (a :: a' :: (u ++ (v ++ (turnedEnds u ++ turnedEnds v)))) := by
      simpa using (isPath_braidWord (Coupon := NoCoupon κ) true (u ++ v) [a']).whisker [a]
        (turnedEnds u ++ turnedEnds v)
    have p₂ : IsPath (a :: a' :: (u ++ (v ++ (turnedEnds u ++ turnedEnds v))))
        ((foldEnd a).map (Slice.whisker · [] (u ++ (v ++ (turnedEnds u ++ turnedEnds v)))))
        (u ++ (v ++ (turnedEnds u ++ turnedEnds v))) := by
      simpa using (isPath_foldEnd a).whisker [] (u ++ (v ++ (turnedEnds u ++ turnedEnds v)))
    have s₁ := ih.appendLeft (p₁.append p₂)
    have p₃ : IsPath (u ++ (turnedEnds u ++ (v ++ turnedEnds v)))
        ((foldWord u).map (Slice.whisker · [] (v ++ turnedEnds v)) ++ foldWord v) [] :=
      IsPath.append (t := v ++ turnedEnds v)
          (by simpa using (isPath_foldWord u).whisker [] (v ++ turnedEnds v))
        (isPath_foldWord v)
    have p₄ : IsPath (a :: (u ++ (v ++ a' :: (turnedEnds u ++ turnedEnds v))))
        ((braidWord (Coupon := NoCoupon κ) true v [a']).map
          (Slice.whisker · (a :: u) (turnedEnds u ++ turnedEnds v)))
        (a :: (u ++ a' :: (v ++ (turnedEnds u ++ turnedEnds v)))) := by
      simpa using (isPath_braidWord (Coupon := NoCoupon κ) true v [a']).whisker (a :: u)
        (turnedEnds u ++ turnedEnds v)
    have s₂ := ((hc.cast (s' := a :: (u ++ a' :: (v ++ (turnedEnds u ++ turnedEnds v))))
      (t' := u ++ (turnedEnds u ++ (v ++ turnedEnds v))) (by simp) (by simp)).appendRight
          p₃).appendLeft p₄
    have p₅ : IsPath (a :: (u ++ a' :: (turnedEnds u ++ (v ++ turnedEnds v))))
        (((braidWord (Coupon := NoCoupon κ) true u [a']).map
          (Slice.whisker · [a] (turnedEnds u ++ (v ++ turnedEnds v)))) ++
          (foldEnd a).map (Slice.whisker · [] (u ++ (turnedEnds u ++ (v ++ turnedEnds v)))))
        (u ++ (turnedEnds u ++ (v ++ turnedEnds v))) := by
      simpa [Function.comp_def, Slice.whisker_whisker] using pW.whisker []
          (turnedEnds u ++ (v ++ turnedEnds v))
    have s₃ := (hβ.cast (s' := a :: (u ++ (v ++ a' :: (turnedEnds u ++ turnedEnds v))))
      (t' := a :: (u ++ a' :: (turnedEnds u ++ (v ++ turnedEnds v)))) (by simp)
          (by simp)).symm.appendRight
        (p₅.append p₃)
    simp only [braidWord_append_left, List.map_append, List.map_map, Function.comp_def,
      Slice.whisker_whisker, List.append_nil, List.nil_append, List.append_assoc,
      List.cons_append] at s₁ s₂ s₃
    simp only [List.cons_append, foldWord, braidWord_append_left, List.map_cons, List.map_append,
      List.map_map, Function.comp_def, Slice.whisker_whisker, List.append_nil, List.nil_append,
      List.append_assoc, ← ha]
    exact s₁.trans (s₂.trans s₃)

/-- The maxima pairing a line with its turned copy carry the word to the word turned over. -/
def Folds (s t : List (TangleEnd κ)) (w : List (Slice κ (NoCoupon κ))) : Prop :=
  WordIsotopic (s ++ turnedEnds t) [] (w.map (Slice.whisker · [] (turnedEnds t)) ++ foldWord t)
    ((overturnWord w).map (Slice.whisker · s []) ++ foldWord s)

variable {s t u : List (TangleEnd κ)} {w v : List (Slice κ (NoCoupon κ))}

theorem Folds.append (hw : Folds s t w) (hv : Folds t u v) (pw : IsPath s w t)
    (pv : IsPath t v u) : Folds s u (w ++ v) := by
  have p₁ : IsPath (s ++ turnedEnds u) (w.map (Slice.whisker · [] (turnedEnds u)))
      (t ++ turnedEnds u) := by
    simpa using pw.whisker [] (turnedEnds u)
  have p₂ : IsPath (s ++ turnedEnds u) ((overturnWord v).map (Slice.whisker · s []))
      (s ++ turnedEnds t) := by
    simpa using pv.overturn.whisker s []
  have hc := ((wordIsotopic_comm pw pv.overturn []).cast (s' := s ++ turnedEnds u)
      (t' := t ++ turnedEnds t)
    (by simp) (by simp)).appendRight (isPath_foldWord t)
  have h₁ := WordIsotopic.appendLeft p₁ hv
  have h₂ := WordIsotopic.appendLeft p₂ hw
  simp only [List.nil_append, List.append_nil, List.append_assoc] at hc h₁ h₂
  simp only [Folds, overturnWord_append, List.map_append, List.append_assoc]
  exact h₁.trans (hc.trans h₂)

theorem Folds.whiskerLeft (h : Folds s t w) (pw : IsPath s w t) (l : List (TangleEnd κ)) :
    Folds (l ++ s) (l ++ t) (w.map (Slice.whisker · l [])) := by
  have po := pw.overturn
  have pF : IsPath (l ++ turnedEnds l) (foldWord l) [] := isPath_foldWord l
  have pW : IsPath (l ++ (s ++ (turnedEnds l ++ turnedEnds t)))
      (w.map (Slice.whisker · l (turnedEnds l ++ turnedEnds t)))
      (l ++ (t ++ (turnedEnds l ++ turnedEnds t))) := by
    simpa using pw.whisker l (turnedEnds l ++ turnedEnds t)
  have pB : IsPath (l ++ (s ++ (turnedEnds l ++ turnedEnds t)))
      ((braidWord (Coupon := NoCoupon κ) true s (turnedEnds l)).map
          (Slice.whisker · l (turnedEnds t)))
      (l ++ (turnedEnds l ++ (s ++ turnedEnds t))) := by
    simpa using (isPath_braidWord (Coupon := NoCoupon κ) true s (turnedEnds l)).whisker l
        (turnedEnds t)
  have pV : IsPath (s ++ turnedEnds t) ((overturnWord w).map (Slice.whisker · s []))
      (s ++ turnedEnds s) := by
    simpa using po.whisker s []
  have pV' : IsPath (s ++ turnedEnds t) (w.map (Slice.whisker · [] (turnedEnds t)))
      (t ++ turnedEnds t) := by
    simpa using pw.whisker [] (turnedEnds t)
  have pT : IsPath (l ++ (turnedEnds l ++ (t ++ turnedEnds t)))
      ((foldWord l).map (Slice.whisker · [] (t ++ turnedEnds t)) ++ foldWord t) [] :=
    IsPath.append (t := t ++ turnedEnds t) (by simpa using pF.whisker [] (t ++ turnedEnds t))
        (isPath_foldWord t)
  have pS : IsPath (l ++ (turnedEnds l ++ (s ++ turnedEnds t)))
      ((foldWord l).map (Slice.whisker · [] (s ++ turnedEnds t)))
      (s ++ turnedEnds t) := by simpa using pF.whisker [] (s ++ turnedEnds t)
  have s₁ := ((wordIsotopic_foldWord_append l t).cast
      (s' := l ++ (t ++ (turnedEnds l ++ turnedEnds t))) rfl
    rfl).appendLeft pW
  have s₂ := (((wordIsotopic_braidWord_natural_left true (turnedEnds l) pw).whisker l
      (turnedEnds t)).cast
    (s' := l ++ (s ++ (turnedEnds l ++ turnedEnds t)))
        (t' := l ++ (turnedEnds l ++ (t ++ turnedEnds t))) (by simp)
    (by simp)).appendRight pT
  have s₃ := (((wordIsotopic_comm pF pV' []).symm.cast
      (s' := l ++ (turnedEnds l ++ (s ++ turnedEnds t)))
    (t' := t ++ turnedEnds t) (by simp) (by simp)).appendRight (isPath_foldWord t)).appendLeft pB
  have s₄ := WordIsotopic.appendLeft (pB.append pS) h
  have s₅ := (((wordIsotopic_comm pF pV []).cast (s' := l ++ (turnedEnds l ++ (s ++ turnedEnds t)))
    (t' := s ++ turnedEnds s) (by simp) (by simp)).appendRight (isPath_foldWord s)).appendLeft pB
  have p₆ : IsPath (l ++ (turnedEnds l ++ (s ++ turnedEnds s)))
      ((foldWord l).map (Slice.whisker · [] (s ++ turnedEnds s)) ++ foldWord s) [] :=
    IsPath.append (t := s ++ turnedEnds s) (by simpa using pF.whisker [] (s ++ turnedEnds s))
        (isPath_foldWord s)
  have pB' : IsPath (l ++ (s ++ turnedEnds l))
      ((braidWord (Coupon := NoCoupon κ) true s (turnedEnds l)).map (Slice.whisker · l []))
      (l ++ (turnedEnds l ++ s)) := by
    simpa using (isPath_braidWord (Coupon := NoCoupon κ) true s (turnedEnds l)).whisker l []
  have s₆ := ((wordIsotopic_comm pB' po []).cast (s' := l ++ (s ++ (turnedEnds l ++ turnedEnds t)))
    (t' := l ++ (turnedEnds l ++ (s ++ turnedEnds s))) (by simp) (by simp)).appendRight p₆
  have pV'' : IsPath (l ++ (s ++ (turnedEnds l ++ turnedEnds t)))
      ((overturnWord w).map (Slice.whisker · (l ++ (s ++ turnedEnds l)) []))
          (l ++ (s ++ (turnedEnds l ++ turnedEnds s))) := by
    simpa using po.whisker (l ++ (s ++ turnedEnds l)) []
  have s₇ := ((wordIsotopic_foldWord_append l s).cast
      (s' := l ++ (s ++ (turnedEnds l ++ turnedEnds s))) rfl
    rfl).symm.appendLeft pV''
  simp only [List.map_append, List.map_map, Function.comp_def, Slice.whisker_whisker,
    List.append_nil, List.nil_append, List.append_assoc] at s₁ s₂ s₃ s₄ s₅ s₆ s₇
  simp only [Folds, overturnWord_whisker, List.map_append, List.map_map, Function.comp_def,
    Slice.whisker_whisker, List.map_nil, List.append_nil, List.nil_append, List.append_assoc]
  exact s₁.trans (s₂.trans (s₃.trans (s₄.trans (s₅.trans (s₆.trans s₇)))))

theorem Folds.whiskerRight (h : Folds s t w) (pw : IsPath s w t) (r : List (TangleEnd κ)) :
    Folds (s ++ r) (t ++ r) (w.map (Slice.whisker · [] r)) := by
  have po := pw.overturn
  have pW : IsPath (s ++ (r ++ (turnedEnds t ++ turnedEnds r)))
      (w.map (Slice.whisker · [] (r ++ (turnedEnds t ++ turnedEnds r))))
      (t ++ (r ++ (turnedEnds t ++ turnedEnds r))) := by
    simpa using pw.whisker [] (r ++ (turnedEnds t ++ turnedEnds r))
  have pB : IsPath (r ++ (turnedEnds t ++ turnedEnds r))
      ((braidWord (Coupon := NoCoupon κ) true r (turnedEnds t)).map
          (Slice.whisker · [] (turnedEnds r)))
      (turnedEnds t ++ (r ++ turnedEnds r)) := by
    simpa using (isPath_braidWord (Coupon := NoCoupon κ) true r (turnedEnds t)).whisker []
        (turnedEnds r)
  have pB' : IsPath (s ++ (r ++ (turnedEnds t ++ turnedEnds r)))
      ((braidWord (Coupon := NoCoupon κ) true r (turnedEnds t)).map
          (Slice.whisker · s (turnedEnds r)))
      (s ++ (turnedEnds t ++ (r ++ turnedEnds r))) := by
    simpa using (isPath_braidWord (Coupon := NoCoupon κ) true r (turnedEnds t)).whisker s
        (turnedEnds r)
  have pT : IsPath (t ++ (turnedEnds t ++ (r ++ turnedEnds r)))
      ((foldWord t).map (Slice.whisker · [] (r ++ turnedEnds r)) ++ foldWord r) [] :=
    IsPath.append (t := r ++ turnedEnds r)
        (by simpa using (isPath_foldWord t).whisker [] (r ++ turnedEnds r))
      (isPath_foldWord r)
  have pS : IsPath (s ++ (turnedEnds s ++ (r ++ turnedEnds r)))
      ((foldWord s).map (Slice.whisker · [] (r ++ turnedEnds r)) ++ foldWord r) [] :=
    IsPath.append (t := r ++ turnedEnds r)
        (by simpa using (isPath_foldWord s).whisker [] (r ++ turnedEnds r))
      (isPath_foldWord r)
  have s₁ := ((wordIsotopic_foldWord_append t r).cast
      (s' := t ++ (r ++ (turnedEnds t ++ turnedEnds r))) rfl
    rfl).appendLeft pW
  have s₂ := ((wordIsotopic_comm pw pB []).cast (s' := s ++ (r ++ (turnedEnds t ++ turnedEnds r)))
    (t' := t ++ (turnedEnds t ++ (r ++ turnedEnds r))) (by simp) (by simp)).appendRight pT
  have s₃ := ((((WordIsotopic.whisker (show WordIsotopic _ _ _ _ from h) []
      (r ++ turnedEnds r)).cast
    (s' := s ++ (turnedEnds t ++ (r ++ turnedEnds r))) (t' := r ++ turnedEnds r) (by simp)
        (by simp)).appendRight
      (isPath_foldWord r))).appendLeft pB'
  have s₄ := ((((wordIsotopic_braidWord_natural_right true r po).whisker s (turnedEnds r)).symm.cast
    (s' := s ++ (r ++ (turnedEnds t ++ turnedEnds r)))
        (t' := s ++ (turnedEnds s ++ (r ++ turnedEnds r))) (by simp)
    (by simp))).appendRight pS
  have pV : IsPath (s ++ (r ++ (turnedEnds t ++ turnedEnds r)))
      ((overturnWord w).map (Slice.whisker · (s ++ r) (turnedEnds r)))
          (s ++ (r ++ (turnedEnds s ++ turnedEnds r))) := by
    simpa using po.whisker (s ++ r) (turnedEnds r)
  have s₅ := ((wordIsotopic_foldWord_append s r).cast
      (s' := s ++ (r ++ (turnedEnds s ++ turnedEnds r))) rfl
    rfl).symm.appendLeft pV
  simp only [List.map_append, List.map_map, Function.comp_def, Slice.whisker_whisker,
    List.append_nil, List.nil_append, List.append_assoc] at s₁ s₂ s₃ s₄ s₅
  simp only [Folds, overturnWord_whisker, List.map_append, List.map_map, Function.comp_def,
    Slice.whisker_whisker, List.map_nil, List.append_nil, List.append_assoc]
  exact s₁.trans (s₂.trans (s₃.trans (s₄.trans s₅)))

theorem Folds.of_inverse (h : Folds s t w) (pw : IsPath s w t) (pv : IsPath t v s)
    (hl : WordIsotopic t t (v ++ w) [])
    (hr' : WordIsotopic (turnedEnds s) (turnedEnds s) (overturnWord (w ++ v)) []) : Folds t s v :=
        by
  have p₀ : IsPath (t ++ turnedEnds s) ((overturnWord v).map (Slice.whisker · t []))
      (t ++ turnedEnds t) := by
    simpa using pv.overturn.whisker t []
  have p₁ : IsPath (t ++ turnedEnds s) (v.map (Slice.whisker · [] (turnedEnds s)))
      (s ++ turnedEnds s) := by
    simpa using pv.whisker [] (turnedEnds s)
  have s₁ := (((hr'.symm.whisker s []).cast (s' := s ++ turnedEnds s) (t' := s ++ turnedEnds s)
      (by simp)
    (by simp)).appendRight (isPath_foldWord s)).appendLeft p₁
  have p₂ : IsPath (t ++ turnedEnds s) (v.map (Slice.whisker · [] (turnedEnds s)) ++
      (overturnWord v).map (Slice.whisker · s [])) (s ++ turnedEnds t) :=
    p₁.append (by simpa using pv.overturn.whisker s [])
  have s₂ := WordIsotopic.appendLeft p₂ (WordIsotopic.symm h)
  have p₃ : IsPath (s ++ turnedEnds t) (w.map (Slice.whisker · [] (turnedEnds t)) ++ foldWord t)
      [] :=
    IsPath.append (t := t ++ turnedEnds t) (by simpa using pw.whisker [] (turnedEnds t))
        (isPath_foldWord t)
  have s₃ := ((wordIsotopic_comm pv pv.overturn []).cast (s' := t ++ turnedEnds s)
      (t' := s ++ turnedEnds t)
    (by simp) (by simp)).appendRight p₃
  have s₄ := (((hl.whisker [] (turnedEnds t)).cast (s' := t ++ turnedEnds t)
      (t' := t ++ turnedEnds t) (by simp)
    (by simp)).appendRight (isPath_foldWord t)).appendLeft p₀
  simp only [overturnWord_append, List.map_append,
    List.map_nil, List.append_nil, List.nil_append, List.append_assoc]
    at s₁ s₂ s₃ s₄
  exact s₁.trans (s₂.trans (s₃.trans s₄))

open Generator in
theorem folds_crossing_true (a b : TangleEnd κ) :
    Folds [a, b] [b, a] [⟨[], crossing a b true, []⟩] := by
  have pa := isPath_foldEnd a
  have pb := isPath_foldEnd b
  have h₁ := (((wordIsotopic_braidWord_natural_right (Coupon := NoCoupon κ) true [a] pb).whisker
    [] [a.flip]).cast (s' := [a, b, b.flip, a.flip]) (t' := [a, a.flip]) rfl rfl).symm.appendRight
      pa
  have h₂ := (((wordIsotopic_braidWord_natural_left (Coupon := NoCoupon κ) true [a.flip] pb).whisker
    [a] []).cast (s' := [a, b, b.flip, a.flip]) (t' := [a, a.flip]) rfl rfl).appendRight pa
  have p : IsPath [a, b, b.flip, a.flip]
      ([⟨[a, b], crossing b.flip a.flip true, []⟩, ⟨[a], crossing b a.flip true, [b.flip]⟩] :
        List (Slice κ (NoCoupon κ))) [a, a.flip, b, b.flip] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have h₃ := ((wordIsotopic_comm pa pb []).cast (s' := [a, a.flip, b, b.flip]) (t' := []) rfl
    rfl).symm.appendLeft p
  simp only [braidWord, passRight, List.map_cons, List.map_nil, Slice.whisker,
    List.map_map, Function.comp_def, List.append_nil, List.nil_append, List.cons_append,
    List.append_assoc, List.map_id'] at h₁ h₂ h₃
  simp only [Folds, foldWord, overturnWord, Slice.overturn, Generator.overturn, braidWord,
    passRight, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
    Slice.whisker, List.append_nil, List.nil_append,
    List.cons_append, List.map_id']
  exact h₁.trans (h₂.trans h₃)

theorem folds_crossing (a b : TangleEnd κ) :
    ∀ o, Folds [a, b] [b, a] [⟨[], .crossing a b o, []⟩]
  | true => folds_crossing_true a b
  | false => by
    have pair : ∀ (x y : TangleEnd κ) (o : Bool), WordIsotopic (Coupon := NoCoupon κ) [x, y]
        [x, y] [⟨[], .crossing x y o, []⟩, ⟨[], .crossing y x !o, []⟩] [] := fun x y o =>
      .of_move (Or.inl (.crossingPair x y o))
        (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) rfl
    refine (folds_crossing_true b a).of_inverse
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
      (pair a b false) ?_
    simpa [overturnWord, Slice.overturn, Generator.overturn] using
        pair (TangleEnd.flip b) (TangleEnd.flip a) false

open DiagramCategory in
/-- The maximum with the left end up is a positive curl, a crossing and the other maximum. -/
theorem wordIsotopic_cap_up (c : κ) :
    WordIsotopic (Coupon := NoCoupon κ) [(c, true), (c, false)] []
      [⟨[], .cap (c, true), []⟩]
      [⟨[(c, true)], .cup (c, true), [(c, false)]⟩,
        ⟨[], .crossing (c, true) (c, true) true, [(c, false), (c, false)]⟩,
        ⟨[(c, true)], .cap (c, true), [(c, false)]⟩,
        ⟨[], .crossing (c, true) (c, false) true, []⟩, ⟨[], .cap (c, false), []⟩] := by
  set X : DiagramCategory κ (NoCoupon κ) := ⟨[(c, true)]⟩
  have curl : WordIsotopic (Coupon := NoCoupon κ) [(c, true)] [(c, true)] (twistWord [(c, true)])
      [⟨[(c, true)], .cup (c, true), []⟩, ⟨[], .crossing (c, true) (c, true) true, [(c, false)]⟩,
        ⟨[(c, true)], .cap (c, true), []⟩] := by
    have h := (wordIsotopic_crossing_cap (Coupon := NoCoupon κ) (c, true) (c, true)
      true).symm.appendLeft (u := [(c, true)]) (v := [⟨[(c, true)], .cup (c, true), []⟩])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
    simpa [twistWord, cupsWord, capsWord, braidWord, passRight, Slice.whisker, TangleEnd.flip]
      using h
  have e : generatorHom (Coupon := NoCoupon κ) (.cap (c, true)) =
      homMk (X := X) (Y := X) ⟨_, curl.isPath_right⟩ ▷ Xᘁ ≫ (β_ X Xᘁ).hom ≫
        ExactPairing.evaluation X Xᘁ := by
    rw [generatorHom_cap_up, RibbonCategory.leftEvaluation]
    exact congrArg (fun f => f ▷ Xᘁ ≫ _) (homMk_eq_of_wordIsotopic (X := X) (Y := X) curl)
  exact ⟨_, _, Quotient.exact e⟩

open DiagramCategory in
/-- A positive curl on the end of either direction slides round a maximum. -/
theorem wordIsotopic_curl_cap (c : κ) :
    WordIsotopic (Coupon := NoCoupon κ) [(c, false), (c, true)] []
      [⟨[(c, false)], .cup (c, false), [(c, true)]⟩,
        ⟨[], .crossing (c, false) (c, false) true, [(c, true), (c, true)]⟩,
        ⟨[(c, false)], .cap (c, false), [(c, true)]⟩, ⟨[], .cap (c, false), []⟩]
      [⟨[(c, false), (c, true)], .cup (c, true), []⟩,
        ⟨[(c, false)], .crossing (c, true) (c, true) true, [(c, false)]⟩,
        ⟨[(c, false), (c, true)], .cap (c, true), []⟩, ⟨[], .cap (c, false), []⟩] := by
  have curl : ∀ b : TangleEnd κ, WordIsotopic (Coupon := NoCoupon κ) [b] [b] (twistWord [b])
      [⟨[b], .cup b, []⟩, ⟨[], .crossing b b true, [TangleEnd.flip b]⟩, ⟨[b], .cap b, []⟩] :=
    fun b => by
    have h := (wordIsotopic_crossing_cap (Coupon := NoCoupon κ) b b true).symm.appendLeft
      (u := [b]) (v := [⟨[b], .cup b, []⟩])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
    simpa [twistWord, cupsWord, capsWord, braidWord, passRight, Slice.whisker] using h
  set X : DiagramCategory κ (NoCoupon κ) := ⟨[(c, true)]⟩
  have e : (RibbonCategory.twist Xᘁ).hom ▷ X ≫ ExactPairing.evaluation X Xᘁ =
      Xᘁ ◁ (RibbonCategory.twist X).hom ≫ ExactPairing.evaluation X Xᘁ := by
    rw [RibbonCategory.twist_rightDual, rightAdjointMate_comp_evaluation]
  have e' : homMk (X := Xᘁ) (Y := Xᘁ) ⟨_, (curl (c, false)).isPath_right⟩ ▷ X ≫
      ExactPairing.evaluation X Xᘁ =
      Xᘁ ◁ homMk (X := X) (Y := X) ⟨_, (curl (c, true)).isPath_right⟩ ≫
        ExactPairing.evaluation X Xᘁ := by
    rw [← show twistHom Xᘁ = homMk (X := Xᘁ) (Y := Xᘁ) ⟨_, (curl (c, false)).isPath_right⟩ from
        homMk_eq_of_wordIsotopic (curl (c, false)),
      ← show twistHom X = homMk (X := X) (Y := X) ⟨_, (curl (c, true)).isPath_right⟩ from
        homMk_eq_of_wordIsotopic (curl (c, true))]
    exact e
  exact ⟨_, _, Quotient.exact e'⟩

open Generator in
/-- An upward end looped round to the right. -/
theorem wordIsotopic_loop (u : TangleEnd κ) :
    WordIsotopic (Coupon := NoCoupon κ) [u] [u]
      [⟨[u], cup (TangleEnd.flip u), []⟩,
        ⟨[], crossing u (TangleEnd.flip u) false, [u]⟩,
        ⟨[], cap (TangleEnd.flip u), [u]⟩]
      [⟨[u], cup u, []⟩, ⟨[], crossing u u true, [TangleEnd.flip u]⟩, ⟨[u], cap u, []⟩] := by
  set d := TangleEnd.flip u with hd
  have h := (wordIsotopic_cup_crossing (Coupon := NoCoupon κ) u d false).appendRight
    (u := [u]) (v := [⟨[], cap d, [u]⟩])
    (by simp [hd, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
  have h' := WordIsotopic.of_move (s := [u]) (t := [u])
    (Or.inl (Move.curl (Coupon := NoCoupon κ) u true))
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
  simp only [hd, TangleEnd.flip_flip, List.cons_append, List.nil_append, Bool.not_false] at h h' ⊢
  exact h.trans h'.symm

open Generator in
theorem folds_cup (a : TangleEnd κ) : Folds [] [a, TangleEnd.flip a] [⟨[], cup a, []⟩] := by
  obtain ⟨c, _ | _⟩ := a
  · -- the crossing makes a curl, and with it the maximum of the other orientation
    have h₁ := ((wordIsotopic_cup_crossing (Coupon := NoCoupon κ) (c, true) (c, false)
      false).symm.whisker [] [(c, false)]).appendRight (u := [])
      (v := [⟨[], cap (c, false), [(c, true), (c, false)]⟩,
        ⟨[], crossing (c, true) (c, false) true, []⟩, ⟨[], cap (c, false), []⟩])
      (by simp [TangleEnd.flip, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
    have h₂ := ((wordIsotopic_loop (c, true)).whisker [] [(c, false)]).appendRight (u := [])
      (v := [⟨[], crossing (c, true) (c, false) true, []⟩, ⟨[], cap (c, false), []⟩])
      (by simp [TangleEnd.flip, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
    have h₃ := (wordIsotopic_cap_up c).symm
    simp only [TangleEnd.flip, List.map_cons, List.map_nil, Slice.whisker, Bool.not_false,
      Bool.not_true, List.nil_append, List.cons_append] at h₁ h₂ h₃
    simp only [Folds, foldWord, foldEnd, overturnWord, Slice.overturn, Generator.overturn,
      braidWord, passRight, TangleEnd.flip, Bool.not_false, Bool.not_true, if_true,
      Bool.false_eq_true, if_false, List.map_cons, List.map_nil,
      List.reverse_cons, List.reverse_nil, Slice.whisker, List.append_nil, List.nil_append,
      List.cons_append]
    exact h₁.trans (h₂.trans h₃)
  · have h₁ := ((wordIsotopic_cup_crossing (Coupon := NoCoupon κ) (c, false) (c, true)
      false).symm.whisker [] [(c, true)]).appendRight (u := [])
      (v := [⟨[], crossing (c, true) (c, false) true, [(c, false), (c, true)]⟩,
        ⟨[], cap (c, false), [(c, false), (c, true)]⟩, ⟨[], cap (c, false), []⟩])
      (by simp [TangleEnd.flip, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
    have pair : WordIsotopic (Coupon := NoCoupon κ) [(c, false), (c, true)]
        [(c, false), (c, true)] [⟨[], .crossing (c, false) (c, true) false, []⟩,
          ⟨[], .crossing (c, true) (c, false) true, []⟩] [] :=
      .of_move (Or.inl (Move.crossingPair (c, false) (c, true) false))
        (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) rfl
    have h₂ := ((pair.whisker [] [(c, false), (c, true)]).appendLeft
      (u := [(c, false), (c, true)]) (v := [⟨[(c, false)], cup (c, true), [(c, true)]⟩])
      (by simp [TangleEnd.flip, IsPath, Slice.src, Slice.tgt, Generator.src,
        Generator.tgt])).appendRight (u := [])
      (v := [⟨[], cap (c, false), [(c, false), (c, true)]⟩, ⟨[], cap (c, false), []⟩])
      (by simp [TangleEnd.flip, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
    have h₃ := ((WordIsotopic.of_move (s := [(c, false)]) (t := [(c, false)])
      (Or.inl (Move.zigzagLeft (Coupon := NoCoupon κ) (c, false)))
      (by simp [TangleEnd.flip, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
      rfl).whisker [] [(c, true)]).appendRight (u := []) (v := [⟨[], cap (c, false), []⟩])
      (by simp [TangleEnd.flip, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
    simp only [TangleEnd.flip, List.map_cons, List.map_nil, Slice.whisker, Bool.not_false,
      Bool.not_true, List.append_nil, List.nil_append, List.cons_append] at h₁ h₂ h₃
    simp only [Folds, foldWord, foldEnd, overturnWord, Slice.overturn, Generator.overturn,
      braidWord, passRight, TangleEnd.flip, Bool.not_false, Bool.not_true, if_true,
      Bool.false_eq_true, if_false, List.map_cons, List.map_nil,
      List.reverse_cons, List.reverse_nil, Slice.whisker, List.append_nil, List.nil_append,
      List.cons_append]
    exact h₁.trans (h₂.trans h₃)

open Generator in
theorem folds_cap (a : TangleEnd κ) : Folds [a, TangleEnd.flip a] [] [⟨[], cap a, []⟩] := by
  obtain ⟨c, _ | _⟩ := a
  · have h₁ := ((wordIsotopic_cup_crossing (Coupon := NoCoupon κ) (c, true) (c, true)
      true).whisker [(c, false)] []).appendRight (u := [])
      (v := [⟨[], cap (c, false), [(c, true), (c, false)]⟩,
        ⟨[], crossing (c, true) (c, false) true, []⟩, ⟨[], cap (c, false), []⟩])
      (by simp [TangleEnd.flip, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
    have h₂ := (((wordIsotopic_comm (Coupon := NoCoupon κ) (s := [(c, false), (c, true)]) (t := [])
      (w := [⟨[], cap (c, false), []⟩]) (s' := [(c, false), (c, true)])
      (t' := [(c, true), (c, false)]) (v := [⟨[], crossing (c, false) (c, true) false, []⟩]) ?_ ?_
      []).symm.appendRight (u := [])
      (v := [⟨[], crossing (c, true) (c, false) true, []⟩, ⟨[], cap (c, false), []⟩])
      ?_).appendLeft (u := [(c, false), (c, true)])
      (v := [⟨[(c, false)], cup (c, true), [(c, true)]⟩]) ?_)
    · have h₃ := ((WordIsotopic.of_move (s := [(c, false)]) (t := [(c, false)])
        (Or.inl (Move.zigzagLeft (Coupon := NoCoupon κ) (c, false)))
        (by simp [TangleEnd.flip, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
        rfl).whisker [] [(c, true)]).appendRight (u := [])
        (v := [⟨[], crossing (c, false) (c, true) false, []⟩,
          ⟨[], crossing (c, true) (c, false) true, []⟩, ⟨[], cap (c, false), []⟩])
        (by simp [TangleEnd.flip, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
      have h₄ := (WordIsotopic.of_move (s := [(c, false), (c, true)])
        (t := [(c, false), (c, true)])
        (Or.inl (Move.crossingPair (Coupon := NoCoupon κ) (c, false) (c, true) false))
        (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) rfl).appendRight
        (u := []) (v := [⟨[], cap (c, false), []⟩])
        (by simp [TangleEnd.flip, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
      simp only [TangleEnd.flip, List.map_cons, List.map_nil, Slice.whisker, Bool.not_false,
        Bool.not_true, List.append_nil, List.nil_append, List.cons_append] at h₁ h₂ h₃ h₄
      simp only [Folds, foldWord, foldEnd, overturnWord, Slice.overturn, Generator.overturn,
        braidWord, passRight, TangleEnd.flip, Bool.not_false, Bool.not_true, if_true,
        Bool.false_eq_true, if_false, List.map_cons, List.map_nil,
        List.reverse_cons, List.reverse_nil, Slice.whisker, List.append_nil, List.nil_append,
        List.cons_append]
      exact ((h₁.trans (h₂.trans (h₃.trans h₄)))).symm
    all_goals simp [TangleEnd.flip, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  · -- both maxima are moved to the right, where they close a curl
    have h₁ := ((wordIsotopic_comm (Coupon := NoCoupon κ) (s := [(c, true), (c, false)]) (t := [])
      (w := [⟨[], crossing (c, true) (c, false) true, []⟩, ⟨[], cap (c, false), []⟩])
      (s' := [(c, false), (c, true)]) (t' := []) (v := [⟨[], cap (c, false), []⟩]) ?_ ?_
      []).appendLeft (u := [(c, true), (c, false)])
      (v := [⟨[(c, true), (c, false)], cup (c, false), []⟩,
        ⟨[(c, true)], crossing (c, false) (c, false) true, [(c, true)]⟩]) ?_)
    · have curl : IsPath (Coupon := NoCoupon κ) [(c, true)]
          [⟨[(c, true)], cup (c, true), []⟩, ⟨[], crossing (c, true) (c, true) true, [(c, false)]⟩,
            ⟨[(c, true)], cap (c, true), []⟩] [(c, true)] := by
        simp [TangleEnd.flip, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
      have curl' : IsPath (Coupon := NoCoupon κ) [(c, false)]
          [⟨[(c, false)], cup (c, false), []⟩,
            ⟨[], crossing (c, false) (c, false) true, [(c, true)]⟩,
            ⟨[(c, false)], cap (c, false), []⟩] [(c, false)] := by
        simp [TangleEnd.flip, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
      have h₂ := (wordIsotopic_braidWord_natural_right true [(c, true)] curl').appendRight
        (u := []) (v := [⟨[], cap (c, false), []⟩])
        (by simp [TangleEnd.flip, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
      have h₃ := (wordIsotopic_curl_cap (κ := κ) c).appendLeft (u := [(c, true), (c, false)])
        (v := [⟨[], crossing (c, true) (c, false) true, []⟩])
        (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
      have h₄ := (wordIsotopic_braidWord_natural_left true [(c, false)] curl).appendRight
        (u := []) (v := [⟨[], cap (c, false), []⟩])
        (by simp [TangleEnd.flip, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
      have h₅ := wordIsotopic_cap_up (κ := κ) c
      simp only [braidWord, passRight, List.map_cons, List.map_nil, Slice.whisker,
        List.append_nil, List.nil_append, List.cons_append]
        at h₁ h₂ h₃ h₄ h₅
      simp only [Folds, foldWord, foldEnd, overturnWord, Slice.overturn, Generator.overturn,
        braidWord, passRight, TangleEnd.flip, Bool.not_false, Bool.not_true, if_true,
        Bool.false_eq_true, if_false, List.map_cons, List.map_nil,
        List.reverse_cons, List.reverse_nil, Slice.whisker, List.append_nil, List.nil_append,
        List.cons_append]
      exact (h₁.trans (h₂.trans (h₃.trans (h₄.symm.trans h₅.symm)))).symm
    all_goals simp [TangleEnd.flip, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]

theorem folds_generator : ∀ g : Generator κ (NoCoupon κ), Folds g.src g.tgt [⟨[], g, []⟩]
  | .crossing a b o => folds_crossing a b o
  | .cup a => folds_cup a
  | .cap a => folds_cap a
  | .coupon box => box.elim

theorem folds_slice (x : Slice κ (NoCoupon κ)) : Folds x.src x.tgt [x] := by
  have p : IsPath x.gen.src [(⟨[], x.gen, []⟩ : Slice κ (NoCoupon κ))] x.gen.tgt := by
    simp [IsPath, Slice.src, Slice.tgt]
  have h := ((folds_generator x.gen).whiskerRight p x.right).whiskerLeft
    (by simpa using p.whisker [] x.right) x.left
  simpa [Slice.whisker, Slice.src, Slice.tgt] using h

theorem IsPath.folds : ∀ {s t : List (TangleEnd κ)} {w : List (Slice κ (NoCoupon κ))},
    IsPath s w t → Folds s t w
  | s, t, [], h => by
    obtain rfl : s = t := h
    exact .of_eq (by simpa using isPath_foldWord s) rfl
  | s, t, x :: w, h => by
    obtain ⟨rfl, h'⟩ : x.src = s ∧ IsPath x.tgt w t := h
    exact (folds_slice x).append h'.folds (by simp [IsPath]) h'

/-- A closed word is isotopic to itself turned over. -/
theorem wordIsotopic_overturn (h : IsPath [] w []) :
    WordIsotopic [] [] w (overturnWord w) := by
  simpa [Folds, foldWord, Function.comp_def, Slice.whisker] using h.folds

end Canon.SlicedTangle
