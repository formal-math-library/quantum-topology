import Canon.Other.Proofs.Lemmas.Knot.CodeValue.ClosureSide

/-!
# Closing up the first or the last strand of a word

A word that crosses its closed-up strand once is the word without that crossing, up to plain
isotopy, and the closures of the first and of the last strand commute.

## Main definitions

* `Canon.SlicedTangle.closeFirst`: a word with its first strand closed up on the left.

## Main results

* `Canon.SlicedTangle.plainIsotopic_closeLast_crossing`,
  `Canon.SlicedTangle.plainIsotopic_closeFirst_crossing`: the closed-up strand is pulled back.
* `Canon.SlicedTangle.wordIsotopic_closeLast_closeFirst`: the two closures commute.
-/

namespace Canon.SlicedTangle

variable {κ : Type} {a b : TangleEnd κ} {s t u v : List (TangleEnd κ)}

/-- A word from `a :: s` to itself with its first strand closed up on the left. -/
def closeFirst (a : TangleEnd κ) (s : List (TangleEnd κ)) (w : List (Slice κ (NoCoupon κ))) :
    List (Slice κ (NoCoupon κ)) :=
  ⟨[], .cup a.flip, s⟩ :: (w.map (Slice.whisker · [a.flip] []) ++ [⟨[], .cap a.flip, s⟩])

theorem isPath_closeFirst {w : List (Slice κ (NoCoupon κ))} (h : IsPath (a :: s) w (a :: s)) :
    IsPath s (closeFirst a s w) s := by
  refine ⟨by simp [Slice.src, Generator.src], IsPath.append (t := a.flip :: a :: s) ?_ ?_⟩
  · simpa [Slice.tgt, Generator.tgt] using h.whisker [a.flip] []
  · simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]

/-- A last strand that is closed up and crosses a word once is pulled back. -/
theorem plainIsotopic_closeLast_crossing {q p : List (Slice κ (NoCoupon κ))} (o : Bool)
    (hq : IsPath (s ++ [b]) q (t ++ [b])) (hp : IsPath (t ++ [b]) p (s ++ [b])) :
    PlainIsotopic (s ++ [b]) (s ++ [b])
      (closeLast (s ++ [b]) b (q.map (Slice.whisker · [] [b]) ++
        ⟨t, .crossing b b o, []⟩ :: p.map (Slice.whisker · [] [b])))
      (q ++ p) := by
  have pU : IsPath (Coupon := NoCoupon κ) [] [⟨[], .cup b, []⟩] [b, b.flip] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have pC : IsPath (Coupon := NoCoupon κ) [b, b.flip] [⟨[], .cap b, []⟩] [] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have pX : IsPath (Coupon := NoCoupon κ) (t ++ [b, b, b.flip])
      [⟨t, .crossing b b o, [b.flip]⟩] (t ++ [b, b, b.flip]) := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have pp : IsPath (t ++ [b, b, b.flip]) (p.map (Slice.whisker · [] [b, b.flip]))
      (s ++ [b, b, b.flip]) := by simpa using hp.whisker [] [b, b.flip]
  have pK : IsPath (Coupon := NoCoupon κ) (s ++ [b, b, b.flip]) [⟨s ++ [b], .cap b, []⟩]
      (s ++ [b]) := by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have c₁ := ((wordIsotopic_comm hq pU []).symm.cast (s' := s ++ [b]) (t' := t ++ [b, b, b.flip])
    (by simp) (by simp)).appendRight (pX.append (pp.append pK))
  have pq : IsPath (s ++ [b]) (q ++ [⟨t ++ [b], .cup b, []⟩, ⟨t, .crossing b b o, [b.flip]⟩])
      (t ++ [b, b, b.flip]) :=
    hq.append (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
  have c₂ := ((wordIsotopic_comm hp pC []).cast (s' := t ++ [b, b, b.flip]) (t' := s ++ [b])
    (by simp) (by simp)).appendLeft pq
  have c₃ := ((PlainIsotopic.refl hq).append (((PlainIsotopic.uncurl b o).whisker t []).cast
    (s' := t ++ [b]) (t' := t ++ [b]) (by simp) (by simp))).append (PlainIsotopic.refl hp)
  simp only [List.map_cons, List.map_nil, Slice.whisker, List.nil_append, List.cons_append,
    List.append_nil, List.append_assoc, List.map_id'] at c₁ c₂ c₃
  simp only [closeLast, List.map_cons, List.map_append, List.map_map, Function.comp_def,
    Slice.whisker, List.nil_append, List.cons_append, List.append_assoc]
  exact c₁.plain.trans (c₂.plain.trans c₃)

/-- A first strand that is closed up and crosses a word once is pulled back. -/
theorem plainIsotopic_closeFirst_crossing {q p : List (Slice κ (NoCoupon κ))} (o : Bool)
    (hq : IsPath (a :: s) q (a :: t)) (hp : IsPath (a :: t) p (a :: s)) :
    PlainIsotopic (a :: s) (a :: s)
      (closeFirst a (a :: s) (q.map (Slice.whisker · [a] []) ++
        ⟨[], .crossing a a o, t⟩ :: p.map (Slice.whisker · [a] [])))
      (q ++ p) := by
  have pU : IsPath (Coupon := NoCoupon κ) [] [⟨[], .cup a.flip, []⟩] [a.flip, a] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have pC : IsPath (Coupon := NoCoupon κ) [a.flip, a] [⟨[], .cap a.flip, []⟩] [] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have pX : IsPath (Coupon := NoCoupon κ) (a.flip :: a :: a :: t)
      [⟨[a.flip], .crossing a a o, t⟩] (a.flip :: a :: a :: t) := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have pp : IsPath (a.flip :: a :: a :: t) (p.map (Slice.whisker · [a.flip, a] []))
      (a.flip :: a :: a :: s) := by simpa using hp.whisker [a.flip, a] []
  have pK : IsPath (Coupon := NoCoupon κ) (a.flip :: a :: a :: s) [⟨[], .cap a.flip, a :: s⟩]
      (a :: s) := by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have c₁ := ((wordIsotopic_comm pU hq []).cast (s' := a :: s) (t' := a.flip :: a :: a :: t)
    (by simp) (by simp)).appendRight (pX.append (pp.append pK))
  have pq : IsPath (a :: s) (q ++ [⟨[], .cup a.flip, a :: t⟩, ⟨[a.flip], .crossing a a o, t⟩])
      (a.flip :: a :: a :: t) :=
    hq.append (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
  have c₂ := ((wordIsotopic_comm pC hp []).symm.cast (s' := a.flip :: a :: a :: t) (t' := a :: s)
    (by simp) (by simp)).appendLeft pq
  have curl : PlainIsotopic [a] [a] [⟨[], .cup a.flip, [a]⟩, ⟨[a.flip], .crossing a a o, []⟩,
      ⟨[], .cap a.flip, [a]⟩] [] :=
    (WordIsotopic.of_move (Or.inl (Move.curl (Coupon := NoCoupon κ) a o))
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])).plain.symm.trans
      (.uncurl a o)
  have c₃ := ((PlainIsotopic.refl hq).append ((curl.whisker [] t).cast
    (s' := a :: t) (t' := a :: t) rfl rfl)).append (PlainIsotopic.refl hp)
  simp only [List.map_cons, List.map_nil, Slice.whisker, List.nil_append, List.cons_append,
    List.append_nil, List.append_assoc, List.map_id'] at c₁ c₂ c₃
  simp only [closeFirst, List.map_cons, List.map_append, List.map_map, Function.comp_def,
    Slice.whisker, List.nil_append, List.cons_append, List.append_nil, List.append_assoc]
  exact c₁.plain.trans (c₂.plain.trans c₃)

/-- The first and the last strand may be closed up in either order. -/
theorem wordIsotopic_closeLast_closeFirst {w : List (Slice κ (NoCoupon κ))}
    (h : IsPath (a :: (s ++ [b])) w (a :: (s ++ [b]))) :
    WordIsotopic s s (closeLast s b (closeFirst a (s ++ [b]) w))
      (closeFirst a s (closeLast (a :: s) b w)) := by
  have pUa : IsPath (Coupon := NoCoupon κ) [] [⟨[], .cup a.flip, []⟩] [a.flip, a] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have pUb : IsPath (Coupon := NoCoupon κ) [] [⟨[], .cup b, []⟩] [b, b.flip] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have pCa : IsPath (Coupon := NoCoupon κ) [a.flip, a] [⟨[], .cap a.flip, []⟩] [] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have pCb : IsPath (Coupon := NoCoupon κ) [b, b.flip] [⟨[], .cap b, []⟩] [] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have lo := (wordIsotopic_comm pUa pUb s).symm
  have hi := wordIsotopic_comm pCa pCb s
  have pw : IsPath (a.flip :: a :: (s ++ [b, b.flip])) (w.map (Slice.whisker · [a.flip] [b.flip]))
      (a.flip :: a :: (s ++ [b, b.flip])) := by simpa using h.whisker [a.flip] [b.flip]
  have e := (lo.cast (s' := s) (t' := a.flip :: a :: (s ++ [b, b.flip])) (by simp)
    (by simp)).append ((WordIsotopic.refl pw).append
      (hi.cast (s' := a.flip :: a :: (s ++ [b, b.flip])) (t' := s) (by simp) (by simp)))
  simp only [List.map_cons, List.map_nil, Slice.whisker, List.nil_append, List.cons_append,
    List.append_nil] at e
  simp only [closeLast, closeFirst, List.map_cons, List.map_nil, List.map_append,
    List.map_map, Function.comp_def, Slice.whisker, List.nil_append, List.cons_append,
    List.append_nil, List.append_assoc]
  exact e

end Canon.SlicedTangle
