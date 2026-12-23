import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.MarkPushing

/-!
# Sliding free marks

A mark from which a free mark is reached along its strand is free: past an event that leaves it
alone, along an upper strand, round an extremum, and along a lower strand when in addition a mark
on the upper strand is free.

## Main results

* `Canon.SlicedTangle.Marked.IsFree.down_over`, `Canon.SlicedTangle.Marked.IsFree.down_under`
* `Canon.SlicedTangle.Marked.isFree_cup_right`, `Canon.SlicedTangle.Marked.isFree_cap_right`
-/

namespace Canon.SlicedTangle.Marked

open CodeValue (Word)

/-- Two marks above a crossing do for a mark on the lower strand below it, the lower left strand
being on top. -/
theorem refines_under_down (a b : TangleEnd Unit) :
    Refines [a, b] [b, a] [.mark ⟨[a], b, []⟩, .slice ⟨[], .crossing a b true, []⟩]
      [.slice ⟨[], .crossing a b true, []⟩, .mark ⟨[], b, [a]⟩, .mark ⟨[b], a, []⟩] := by
  have hx : IsItemsPath [a, b] [.slice ⟨[], .crossing a b true, []⟩] [b, a] := by
    simp [IsItemsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have hy : IsItemsPath [b, a] [.slice ⟨[], .crossing b a false, []⟩] [a, b] := by
    simp [IsItemsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have hm : IsItemsPath [a, b] [.mark ⟨[a], b, []⟩] [a, b] := ⟨rfl, rfl⟩
  have hms : IsItemsPath [b, a] [.mark ⟨[], b, [a]⟩, .mark ⟨[b], a, []⟩] [b, a] :=
    ⟨rfl, rfl, rfl⟩
  have e : PlainIsotopic [a, b] [a, b]
      [⟨[], .crossing a b true, []⟩, ⟨[], .crossing b a false, []⟩] [] :=
    (WordIsotopic.of_move (Or.inl (Move.crossingPair (Coupon := NoCoupon Unit) a b true))
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) rfl).plain
  have e' : PlainIsotopic [b, a] [b, a]
      [⟨[], .crossing b a false, []⟩, ⟨[], .crossing a b true, []⟩] [] :=
    (WordIsotopic.of_move (Or.inl (Move.crossingPair (Coupon := NoCoupon Unit) b a false))
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) rfl).plain
  have h₁ := (refines_slices e).append_right (hm.append hx)
  have h₂ := (refines_under_false b a).replace hx hx
  have h₃ := (refines_slices e'.symm).append_left (hx.append hms)
  simp only [List.map_cons, List.map_nil, List.nil_append, List.cons_append] at h₁ h₂ h₃
  exact h₁.trans (h₂.trans h₃)

/-- Two marks above a crossing do for a mark on the lower strand below it, the lower right strand
being on top. -/
theorem refines_under_down_false (a b : TangleEnd Unit) :
    Refines [a, b] [b, a] [.mark ⟨[], a, [b]⟩, .slice ⟨[], .crossing a b false, []⟩]
      [.slice ⟨[], .crossing a b false, []⟩, .mark ⟨[b], a, []⟩, .mark ⟨[], b, [a]⟩] := by
  have hx : IsItemsPath [a, b] [.slice ⟨[], .crossing a b false, []⟩] [b, a] := by
    simp [IsItemsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have hm : IsItemsPath [a, b] [.mark ⟨[], a, [b]⟩] [a, b] := ⟨rfl, rfl⟩
  have h0 : IsItemsPath [b, a] [.mark ⟨[b], a, []⟩] [b, a] := ⟨rfl, rfl⟩
  have hms : IsItemsPath [b, a] [.mark ⟨[b], a, []⟩, .mark ⟨[], b, [a]⟩] [b, a] :=
    ⟨rfl, rfl, rfl⟩
  have e : PlainIsotopic [a, b] [a, b]
      [⟨[], .crossing a b false, []⟩, ⟨[], .crossing b a true, []⟩] [] :=
    (WordIsotopic.of_move (Or.inl (Move.crossingPair (Coupon := NoCoupon Unit) a b false))
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) rfl).plain
  have e' : PlainIsotopic [b, a] [b, a]
      [⟨[], .crossing b a true, []⟩, ⟨[], .crossing a b false, []⟩] [] :=
    (WordIsotopic.of_move (Or.inl (Move.crossingPair (Coupon := NoCoupon Unit) b a true))
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) rfl).plain
  have h₁ := (refines_slices e).append_right (hm.append hx)
  have h₂ := (refines_under b a).replace hx hx
  have h₃ := (refines_over b a).2.replace (hx.append h0) hx
  have h₄ := (refines_slices e'.symm).append_left (hx.append hms)
  simp only [List.map_cons, List.map_nil, List.nil_append, List.cons_append] at h₁ h₂ h₃ h₄
  exact h₁.trans (h₂.trans (h₃.trans h₄))

variable {s t : List (TangleEnd Unit)} {A B : Word} {a b : TangleEnd Unit}
  {l r l₁ l₂ r₁ r₂ : List (TangleEnd Unit)}

/-- A mark left of an event slides down past it. -/
theorem IsFree.down_left (g : Generator Unit (NoCoupon Unit))
    (h : IsFree s (l₁ ++ a :: (l₂ ++ (g.src ++ r))) t A (⟨l₁ ++ a :: l₂, g, r⟩ :: B)
      ⟨l₁, a, l₂ ++ (g.src ++ r)⟩) :
    IsFree s (l₁ ++ a :: (l₂ ++ (g.tgt ++ r))) t (A ++ [⟨l₁ ++ a :: l₂, g, r⟩]) B
      ⟨l₁, a, l₂ ++ (g.tgt ++ r)⟩ := by
  have hr := ((refines_comm_left a (E := [.slice ⟨l₂, g, r⟩]) (s := l₂ ++ (g.src ++ r))
    (t := l₂ ++ (g.tgt ++ r)) ⟨rfl, rfl⟩).2.whisker l₁ [])
  simp only [List.map_cons, List.map_nil, Item.whisker_slice, Item.whisker_mark, Slice.whisker,
    Mark.whisker, List.cons_append, List.nil_append, List.append_nil] at hr
  have := free_of_rule_below (s := s) (t := t) (A := A) (B := B)
    (x := ⟨l₁ ++ a :: l₂, g, r⟩) (m := ⟨l₁, a, l₂ ++ (g.tgt ++ r)⟩)
    (L := [⟨l₁, a, l₂ ++ (g.src ++ r)⟩]) (U := [])
    (by simpa [Slice.src, Slice.tgt] using hr)
    (by simpa [Slice.src] using h) (by simp)
  simpa [Slice.tgt] using this

/-- A mark left of an event slides up past it. -/
theorem IsFree.up_left (g : Generator Unit (NoCoupon Unit))
    (h : IsFree s (l₁ ++ a :: (l₂ ++ (g.tgt ++ r))) t (A ++ [⟨l₁ ++ a :: l₂, g, r⟩]) B
      ⟨l₁, a, l₂ ++ (g.tgt ++ r)⟩) :
    IsFree s (l₁ ++ a :: (l₂ ++ (g.src ++ r))) t A (⟨l₁ ++ a :: l₂, g, r⟩ :: B)
      ⟨l₁, a, l₂ ++ (g.src ++ r)⟩ := by
  have hr := ((refines_comm_left a (E := [.slice ⟨l₂, g, r⟩]) (s := l₂ ++ (g.src ++ r))
    (t := l₂ ++ (g.tgt ++ r)) ⟨rfl, rfl⟩).1.whisker l₁ [])
  simp only [List.map_cons, List.map_nil, Item.whisker_slice, Item.whisker_mark, Slice.whisker,
    Mark.whisker, List.cons_append, List.nil_append, List.append_nil] at hr
  have := free_of_rule_above (s := s) (t := t) (A := A) (B := B)
    (x := ⟨l₁ ++ a :: l₂, g, r⟩) (m := ⟨l₁, a, l₂ ++ (g.src ++ r)⟩)
    (L := []) (U := [⟨l₁, a, l₂ ++ (g.tgt ++ r)⟩])
    (by simpa [Slice.src, Slice.tgt] using hr)
    (by simp) (by simpa [Slice.tgt] using h)
  simpa [Slice.src] using this

/-- A mark right of an event slides down past it. -/
theorem IsFree.down_right (g : Generator Unit (NoCoupon Unit))
    (h : IsFree s (l ++ (g.src ++ (r₁ ++ a :: r₂))) t A (⟨l, g, r₁ ++ a :: r₂⟩ :: B)
      ⟨l ++ (g.src ++ r₁), a, r₂⟩) :
    IsFree s (l ++ (g.tgt ++ (r₁ ++ a :: r₂))) t (A ++ [⟨l, g, r₁ ++ a :: r₂⟩]) B
      ⟨l ++ (g.tgt ++ r₁), a, r₂⟩ := by
  have hr := (refines_comm_right a ⟨l, g, r₁⟩).2.whisker [] r₂
  simp only [List.map_cons, List.map_nil, Item.whisker_slice, Item.whisker_mark, Slice.whisker,
    Mark.whisker, Slice.src, Slice.tgt, List.cons_append, List.nil_append,
    List.append_assoc] at hr
  have := free_of_rule_below (s := s) (t := t) (A := A) (B := B)
    (x := ⟨l, g, r₁ ++ a :: r₂⟩) (m := ⟨l ++ (g.tgt ++ r₁), a, r₂⟩)
    (L := [⟨l ++ (g.src ++ r₁), a, r₂⟩]) (U := [])
    (by simpa [Slice.src, Slice.tgt] using hr)
    (by simpa [Slice.src] using h) (by simp)
  simpa [Slice.tgt] using this

/-- A mark right of an event slides up past it. -/
theorem IsFree.up_right (g : Generator Unit (NoCoupon Unit))
    (h : IsFree s (l ++ (g.tgt ++ (r₁ ++ a :: r₂))) t (A ++ [⟨l, g, r₁ ++ a :: r₂⟩]) B
      ⟨l ++ (g.tgt ++ r₁), a, r₂⟩) :
    IsFree s (l ++ (g.src ++ (r₁ ++ a :: r₂))) t A (⟨l, g, r₁ ++ a :: r₂⟩ :: B)
      ⟨l ++ (g.src ++ r₁), a, r₂⟩ := by
  have hr := (refines_comm_right a ⟨l, g, r₁⟩).1.whisker [] r₂
  simp only [List.map_cons, List.map_nil, Item.whisker_slice, Item.whisker_mark, Slice.whisker,
    Mark.whisker, Slice.src, Slice.tgt, List.cons_append, List.nil_append,
    List.append_assoc] at hr
  have := free_of_rule_above (s := s) (t := t) (A := A) (B := B)
    (x := ⟨l, g, r₁ ++ a :: r₂⟩) (m := ⟨l ++ (g.src ++ r₁), a, r₂⟩)
    (L := []) (U := [⟨l ++ (g.tgt ++ r₁), a, r₂⟩])
    (by simpa [Slice.src, Slice.tgt] using hr)
    (by simp) (by simpa [Slice.tgt] using h)
  simpa [Slice.src] using this

/-- A mark slides down along the upper strand from the lower left. -/
theorem IsFree.down_over
    (h : IsFree s (l ++ a :: b :: r) t A (⟨l, .crossing a b true, r⟩ :: B) ⟨l, a, b :: r⟩) :
    IsFree s (l ++ b :: a :: r) t (A ++ [⟨l, .crossing a b true, r⟩]) B ⟨l ++ [b], a, r⟩ := by
  have hr := (refines_over a b).2.whisker l r
  have := free_of_rule_below (s := s) (t := t) (A := A) (B := B)
    (x := ⟨l, .crossing a b true, r⟩) (m := ⟨l ++ [b], a, r⟩)
    (L := [⟨l, a, b :: r⟩]) (U := [])
    (by simpa [Slice.src, Slice.tgt, Slice.whisker, Mark.whisker, Generator.src, Generator.tgt]
      using hr)
    (by simpa [Slice.src, Generator.src] using h) (by simp)
  simpa [Slice.tgt, Generator.tgt] using this

/-- A mark slides up along the upper strand from the lower left. -/
theorem IsFree.up_over
    (h : IsFree s (l ++ b :: a :: r) t (A ++ [⟨l, .crossing a b true, r⟩]) B ⟨l ++ [b], a, r⟩) :
    IsFree s (l ++ a :: b :: r) t A (⟨l, .crossing a b true, r⟩ :: B) ⟨l, a, b :: r⟩ := by
  have hr := (refines_over a b).1.whisker l r
  have := free_of_rule_above (s := s) (t := t) (A := A) (B := B)
    (x := ⟨l, .crossing a b true, r⟩) (m := ⟨l, a, b :: r⟩)
    (L := []) (U := [⟨l ++ [b], a, r⟩])
    (by simpa [Slice.src, Slice.tgt, Slice.whisker, Mark.whisker, Generator.src, Generator.tgt]
      using hr)
    (by simp) (by simpa [Slice.tgt, Generator.tgt] using h)
  simpa [Slice.src, Generator.src] using this

/-- A mark slides down along the upper strand from the lower right. -/
theorem IsFree.down_over_false
    (h : IsFree s (l ++ a :: b :: r) t A (⟨l, .crossing a b false, r⟩ :: B) ⟨l ++ [a], b, r⟩) :
    IsFree s (l ++ b :: a :: r) t (A ++ [⟨l, .crossing a b false, r⟩]) B ⟨l, b, a :: r⟩ := by
  have hr := (refines_over_false a b).2.whisker l r
  have := free_of_rule_below (s := s) (t := t) (A := A) (B := B)
    (x := ⟨l, .crossing a b false, r⟩) (m := ⟨l, b, a :: r⟩)
    (L := [⟨l ++ [a], b, r⟩]) (U := [])
    (by simpa [Slice.src, Slice.tgt, Slice.whisker, Mark.whisker, Generator.src, Generator.tgt]
      using hr)
    (by simpa [Slice.src, Generator.src] using h) (by simp)
  simpa [Slice.tgt, Generator.tgt] using this

/-- A mark slides up along the upper strand from the lower right. -/
theorem IsFree.up_over_false
    (h : IsFree s (l ++ b :: a :: r) t (A ++ [⟨l, .crossing a b false, r⟩]) B ⟨l, b, a :: r⟩) :
    IsFree s (l ++ a :: b :: r) t A (⟨l, .crossing a b false, r⟩ :: B) ⟨l ++ [a], b, r⟩ := by
  have hr := (refines_over_false a b).1.whisker l r
  have := free_of_rule_above (s := s) (t := t) (A := A) (B := B)
    (x := ⟨l, .crossing a b false, r⟩) (m := ⟨l ++ [a], b, r⟩)
    (L := []) (U := [⟨l, b, a :: r⟩])
    (by simpa [Slice.src, Slice.tgt, Slice.whisker, Mark.whisker, Generator.src, Generator.tgt]
      using hr)
    (by simp) (by simpa [Slice.tgt, Generator.tgt] using h)
  simpa [Slice.src, Generator.src] using this

/-- A mark slides down along the lower strand from the lower right if the upper one has a free
mark. -/
theorem IsFree.down_under
    (h : IsFree s (l ++ a :: b :: r) t A (⟨l, .crossing a b true, r⟩ :: B) ⟨l ++ [a], b, r⟩)
    (h' : IsFree s (l ++ b :: a :: r) t (A ++ [⟨l, .crossing a b true, r⟩]) B ⟨l ++ [b], a, r⟩) :
    IsFree s (l ++ b :: a :: r) t (A ++ [⟨l, .crossing a b true, r⟩]) B ⟨l, b, a :: r⟩ := by
  have hr := (refines_under a b).whisker l r
  have := free_of_rule_below (s := s) (t := t) (A := A) (B := B)
    (x := ⟨l, .crossing a b true, r⟩) (m := ⟨l, b, a :: r⟩)
    (L := [⟨l ++ [a], b, r⟩]) (U := [⟨l ++ [b], a, r⟩])
    (by simpa [Slice.src, Slice.tgt, Slice.whisker, Mark.whisker, Generator.src, Generator.tgt]
      using hr)
    (by simpa [Slice.src, Generator.src] using h) (by simpa [Slice.tgt, Generator.tgt] using h')
  simpa [Slice.tgt, Generator.tgt] using this

/-- A mark slides down along the lower strand from the lower left if the upper one has a free
mark. -/
theorem IsFree.down_under_false
    (h : IsFree s (l ++ a :: b :: r) t A (⟨l, .crossing a b false, r⟩ :: B) ⟨l, a, b :: r⟩)
    (h' : IsFree s (l ++ a :: b :: r) t A (⟨l, .crossing a b false, r⟩ :: B) ⟨l ++ [a], b, r⟩) :
    IsFree s (l ++ b :: a :: r) t (A ++ [⟨l, .crossing a b false, r⟩]) B ⟨l ++ [b], a, r⟩ := by
  have hr := (refines_under_false a b).whisker l r
  have := free_of_rule_below (s := s) (t := t) (A := A) (B := B)
    (x := ⟨l, .crossing a b false, r⟩) (m := ⟨l ++ [b], a, r⟩)
    (L := [⟨l, a, b :: r⟩, ⟨l ++ [a], b, r⟩]) (U := [])
    (by simpa [Slice.src, Slice.tgt, Slice.whisker, Mark.whisker, Generator.src, Generator.tgt]
      using hr)
    (by simpa [Slice.src, Generator.src] using And.intro h h') (by simp)
  simpa [Slice.tgt, Generator.tgt] using this

/-- A mark slides up along the lower strand to the upper left if the upper one has a free mark. -/
theorem IsFree.up_under
    (h : IsFree s (l ++ b :: a :: r) t (A ++ [⟨l, .crossing a b true, r⟩]) B ⟨l, b, a :: r⟩)
    (h' : IsFree s (l ++ b :: a :: r) t (A ++ [⟨l, .crossing a b true, r⟩]) B ⟨l ++ [b], a, r⟩) :
    IsFree s (l ++ a :: b :: r) t A (⟨l, .crossing a b true, r⟩ :: B) ⟨l ++ [a], b, r⟩ := by
  have hr := (refines_under_down a b).whisker l r
  have := free_of_rule_above (s := s) (t := t) (A := A) (B := B)
    (x := ⟨l, .crossing a b true, r⟩) (m := ⟨l ++ [a], b, r⟩)
    (L := []) (U := [⟨l, b, a :: r⟩, ⟨l ++ [b], a, r⟩])
    (by simpa [Slice.src, Slice.tgt, Slice.whisker, Mark.whisker, Generator.src, Generator.tgt]
      using hr)
    (by simp) (by simpa [Slice.tgt, Generator.tgt] using And.intro h h')
  simpa [Slice.src, Generator.src] using this

/-- A mark slides up along the lower strand to the upper right if the upper one has a free
mark. -/
theorem IsFree.up_under_false
    (h : IsFree s (l ++ b :: a :: r) t (A ++ [⟨l, .crossing a b false, r⟩]) B ⟨l ++ [b], a, r⟩)
    (h' : IsFree s (l ++ b :: a :: r) t (A ++ [⟨l, .crossing a b false, r⟩]) B ⟨l, b, a :: r⟩) :
    IsFree s (l ++ a :: b :: r) t A (⟨l, .crossing a b false, r⟩ :: B) ⟨l, a, b :: r⟩ := by
  have hr := (refines_under_down_false a b).whisker l r
  have := free_of_rule_above (s := s) (t := t) (A := A) (B := B)
    (x := ⟨l, .crossing a b false, r⟩) (m := ⟨l, a, b :: r⟩)
    (L := []) (U := [⟨l ++ [b], a, r⟩, ⟨l, b, a :: r⟩])
    (by simpa [Slice.src, Slice.tgt, Slice.whisker, Mark.whisker, Generator.src, Generator.tgt]
      using hr)
    (by simp) (by simpa [Slice.tgt, Generator.tgt] using And.intro h h')
  simpa [Slice.src, Generator.src] using this

/-- A mark on the right leg of a minimum is free if one on the left leg is. -/
theorem isFree_cup_right
    (h : IsFree s (l ++ a :: a.flip :: r) t (A ++ [⟨l, .cup a, r⟩]) B ⟨l, a, a.flip :: r⟩) :
    IsFree s (l ++ a :: a.flip :: r) t (A ++ [⟨l, .cup a, r⟩]) B ⟨l ++ [a], a.flip, r⟩ := by
  have hr := (refines_cup a).2.whisker l r
  have := free_of_rule_below (s := s) (t := t) (A := A) (B := B)
    (x := ⟨l, .cup a, r⟩) (m := ⟨l ++ [a], a.flip, r⟩) (L := []) (U := [⟨l, a, a.flip :: r⟩])
    (by simpa [Slice.src, Slice.tgt, Slice.whisker, Mark.whisker, Generator.src, Generator.tgt]
      using hr)
    (by simp) (by simpa [Slice.tgt, Generator.tgt] using h)
  simpa [Slice.tgt, Generator.tgt] using this

/-- A mark on the left leg of a minimum is free if one on the right leg is. -/
theorem isFree_cup_left
    (h : IsFree s (l ++ a :: a.flip :: r) t (A ++ [⟨l, .cup a, r⟩]) B ⟨l ++ [a], a.flip, r⟩) :
    IsFree s (l ++ a :: a.flip :: r) t (A ++ [⟨l, .cup a, r⟩]) B ⟨l, a, a.flip :: r⟩ := by
  have hr := (refines_cup a).1.whisker l r
  have := free_of_rule_below (s := s) (t := t) (A := A) (B := B)
    (x := ⟨l, .cup a, r⟩) (m := ⟨l, a, a.flip :: r⟩) (L := []) (U := [⟨l ++ [a], a.flip, r⟩])
    (by simpa [Slice.src, Slice.tgt, Slice.whisker, Mark.whisker, Generator.src, Generator.tgt]
      using hr)
    (by simp) (by simpa [Slice.tgt, Generator.tgt] using h)
  simpa [Slice.tgt, Generator.tgt] using this

/-- A mark on the right leg of a maximum is free if one on the left leg is. -/
theorem isFree_cap_right
    (h : IsFree s (l ++ a :: a.flip :: r) t A (⟨l, .cap a, r⟩ :: B) ⟨l, a, a.flip :: r⟩) :
    IsFree s (l ++ a :: a.flip :: r) t A (⟨l, .cap a, r⟩ :: B) ⟨l ++ [a], a.flip, r⟩ := by
  have hr := (refines_cap a).1.whisker l r
  have := free_of_rule_above (s := s) (t := t) (A := A) (B := B)
    (x := ⟨l, .cap a, r⟩) (m := ⟨l ++ [a], a.flip, r⟩) (L := [⟨l, a, a.flip :: r⟩]) (U := [])
    (by simpa [Slice.src, Slice.tgt, Slice.whisker, Mark.whisker, Generator.src, Generator.tgt]
      using hr)
    (by simpa [Slice.src, Generator.src] using h) (by simp)
  simpa [Slice.src, Generator.src] using this

/-- A mark on the left leg of a maximum is free if one on the right leg is. -/
theorem isFree_cap_left
    (h : IsFree s (l ++ a :: a.flip :: r) t A (⟨l, .cap a, r⟩ :: B) ⟨l ++ [a], a.flip, r⟩) :
    IsFree s (l ++ a :: a.flip :: r) t A (⟨l, .cap a, r⟩ :: B) ⟨l, a, a.flip :: r⟩ := by
  have hr := (refines_cap a).2.whisker l r
  have := free_of_rule_above (s := s) (t := t) (A := A) (B := B)
    (x := ⟨l, .cap a, r⟩) (m := ⟨l, a, a.flip :: r⟩) (L := [⟨l ++ [a], a.flip, r⟩]) (U := [])
    (by simpa [Slice.src, Slice.tgt, Slice.whisker, Mark.whisker, Generator.src, Generator.tgt]
      using hr)
    (by simpa [Slice.src, Generator.src] using h) (by simp)
  simpa [Slice.src, Generator.src] using this

end Canon.SlicedTangle.Marked
