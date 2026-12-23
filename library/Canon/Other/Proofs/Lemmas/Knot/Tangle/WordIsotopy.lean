import Canon.Other.Proofs.Knot.Tangle.SlicedWord

/-!
# Isotopy of words of slices

Isotopy of sliced diagrams read on their words, so that no ends have to be rewritten along
equalities of lists: congruence, whiskering, the moves and the commutation of distant words.
-/

namespace Canon

universe u v

namespace SlicedTangle

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {s t u s' t' : List (TangleEnd κ)} {w w' w'' : List (Slice κ Coupon)}

/-- Two words of slices between the same ends that give isotopic diagrams. -/
def WordIsotopic (s t : List (TangleEnd κ)) (w w' : List (Slice κ Coupon)) : Prop :=
  ∃ (h : IsPath s w t) (h' : IsPath s w' t), Equivalent ⟨w, h⟩ ⟨w', h'⟩

theorem WordIsotopic.refl (h : IsPath s w t) : WordIsotopic s t w w :=
  ⟨h, h, .refl _⟩

theorem WordIsotopic.of_eq (h : IsPath s w t) (e : w = w') : WordIsotopic s t w w' :=
  e ▸ .refl h

@[symm]
theorem WordIsotopic.symm : WordIsotopic s t w w' → WordIsotopic s t w' w :=
  fun ⟨h, h', e⟩ => ⟨h', h, e.symm⟩

@[trans]
theorem WordIsotopic.trans :
    WordIsotopic s t w w' → WordIsotopic s t w' w'' → WordIsotopic s t w w'' :=
  fun ⟨h, _, e⟩ ⟨_, h'', e'⟩ => ⟨h, h'', e.trans _ _ _ e'⟩

theorem WordIsotopic.isPath_left (e : WordIsotopic s t w w') : IsPath s w t := e.1

theorem WordIsotopic.isPath_right (e : WordIsotopic s t w w') : IsPath s w' t := e.2.1

theorem WordIsotopic.cast (e : WordIsotopic s t w w') (hs : s = s') (ht : t = t') :
    WordIsotopic s' t' w w' :=
  hs ▸ ht ▸ e

theorem WordIsotopic.append {v v' : List (Slice κ Coupon)} :
    WordIsotopic s t w w' → WordIsotopic t u v v' → WordIsotopic s u (w ++ v) (w' ++ v') :=
  fun ⟨h, h', e⟩ ⟨k, k', f⟩ =>
    ⟨h.append k, h'.append k', LocallyEquivalent.comp e f⟩

theorem WordIsotopic.appendLeft {v : List (Slice κ Coupon)} (hv : IsPath u v s)
    (e : WordIsotopic s t w w') : WordIsotopic u t (v ++ w) (v ++ w') :=
  (refl hv).append e

theorem WordIsotopic.appendRight {v : List (Slice κ Coupon)} (e : WordIsotopic s t w w')
    (hv : IsPath t v u) : WordIsotopic s u (w ++ v) (w' ++ v) :=
  e.append (refl hv)

theorem map_whisker_map_whisker (l r l' r' : List (TangleEnd κ)) (w : List (Slice κ Coupon)) :
    (w.map (Slice.whisker · l r)).map (Slice.whisker · l' r') =
      w.map (Slice.whisker · (l' ++ l) (r ++ r')) := by
  simp [Function.comp_def, Slice.whisker_whisker]

@[simp]
theorem map_whisker_nil (w : List (Slice κ Coupon)) : w.map (Slice.whisker · [] []) = w := by
  simp

theorem WordIsotopic.whisker (e : WordIsotopic s t w w') (l r : List (TangleEnd κ)) :
    WordIsotopic (l ++ (s ++ r)) (l ++ (t ++ r)) (w.map (Slice.whisker · l r))
      (w'.map (Slice.whisker · l r)) := by
  obtain ⟨h, h', e⟩ := e
  refine ⟨h.whisker l r, h'.whisker l r, ?_⟩
  simpa [Equivalent, SlicedTangle.whiskerLeft, SlicedTangle.whiskerRight, Function.comp_def,
    Slice.whisker_whisker] using (e.whiskerRight r).whiskerLeft l

theorem WordIsotopic.of_move (m : IsotopyMove w w') (h : IsPath s w t) (h' : IsPath s w' t) :
    WordIsotopic s t w w' :=
  ⟨h, h', .rel _ _ ⟨[], [], w, w', [], [], m, by simp, by simp⟩⟩

/-- Two distant slices commute. -/
theorem wordIsotopic_slice_comm (x y : Slice κ Coupon) (m : List (TangleEnd κ)) :
    WordIsotopic (x.src ++ (m ++ y.src)) (x.tgt ++ (m ++ y.tgt))
      [x.whisker [] (m ++ y.src), y.whisker (x.tgt ++ m) []]
      [y.whisker (x.src ++ m) [], x.whisker [] (m ++ y.tgt)] := by
  have h := (WordIsotopic.of_move (Or.inl (Move.interchange x.gen y.gen (x.right ++ (m ++ y.left))))
    (s := x.gen.src ++ (x.right ++ (m ++ y.left)) ++ y.gen.src)
    (t := x.gen.tgt ++ (x.right ++ (m ++ y.left)) ++ y.gen.tgt)
    (by simp [IsPath, Slice.src, Slice.tgt]) (by simp [IsPath, Slice.src, Slice.tgt])).whisker
      x.left y.right
  simpa [Slice.src, Slice.tgt, Slice.whisker] using h

/-- Two distant words commute. -/
theorem wordIsotopic_comm {v : List (Slice κ Coupon)} (hw : IsPath s w t) (hv : IsPath s' v t')
    (m : List (TangleEnd κ)) :
    WordIsotopic (s ++ (m ++ s')) (t ++ (m ++ t'))
      (w.map (Slice.whisker · [] (m ++ s')) ++ v.map (Slice.whisker · (t ++ m) []))
      (v.map (Slice.whisker · (s ++ m) []) ++ w.map (Slice.whisker · [] (m ++ t'))) := by
  induction w generalizing s with
  | nil =>
    obtain rfl : s = t := hw
    refine .of_eq ?_ (by simp)
    simpa using hv.whisker (s ++ m) []
  | cons x w ih =>
    obtain ⟨rfl, hw⟩ := hw
    have slide : WordIsotopic (x.src ++ (m ++ s')) (x.tgt ++ (m ++ t'))
        (x.whisker [] (m ++ s') :: v.map (Slice.whisker · (x.tgt ++ m) []))
        (v.map (Slice.whisker · (x.src ++ m) []) ++ [x.whisker [] (m ++ t')]) := by
      clear ih hw
      induction v generalizing s' with
      | nil =>
        obtain rfl : s' = t' := hv
        refine .of_eq ?_ (by simp)
        simp [IsPath, Slice.src_whisker, Slice.tgt_whisker]
      | cons y v ih' =>
        obtain ⟨rfl, hv⟩ := hv
        have hs : IsPath (x.src ++ (m ++ y.src)) [y.whisker (x.src ++ m) []]
            (x.src ++ (m ++ y.tgt)) := by
          simp [IsPath, Slice.src_whisker, Slice.tgt_whisker]
        have hr : IsPath (x.tgt ++ (m ++ y.tgt)) (v.map (Slice.whisker · (x.tgt ++ m) []))
            (x.tgt ++ (m ++ t')) := by
          simpa using hv.whisker (x.tgt ++ m) []
        have a := (wordIsotopic_slice_comm x y m).appendRight hr
        have b := (ih' hv).appendLeft hs
        simpa using a.trans (by simpa using b)
    have htail : IsPath (x.src ++ (m ++ s')) [x.whisker [] (m ++ s')] (x.tgt ++ (m ++ s')) := by
      simp [IsPath, Slice.src_whisker, Slice.tgt_whisker]
    have hrest : IsPath (x.tgt ++ (m ++ t')) (w.map (Slice.whisker · [] (m ++ t')))
        (t ++ (m ++ t')) := by
      simpa using hw.whisker [] (m ++ t')
    have a := (ih hw).appendLeft htail
    have b := slide.appendRight hrest
    simpa using a.trans (by simpa using b)

end SlicedTangle

end Canon
