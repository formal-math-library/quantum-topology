import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.MarkSlides

/-!
# Marks and moves

In every move of plain diagrams all marks between the slices are free, as each strand that
appears inside a move reaches its boundary. So a marked word is refined by a marked word over any
isotopic word.

## Main results

* `Canon.SlicedTangle.Marked.pushable_move`: both sides of a move are pushable.
* `Canon.SlicedTangle.Marked.exists_refines_of_plainIsotopic`
-/

namespace Canon.SlicedTangle.Marked

open CodeValue (Word)

variable {s t u : List (TangleEnd Unit)}

/-- All marks inside the word are free, whatever strands are on both sides. -/
def Pushable (s t : List (TangleEnd Unit)) (w : Word) : Prop :=
  ∀ (A B : Word) (u c₁ : List (TangleEnd Unit)) (a : TangleEnd Unit)
    (c₂ l r : List (TangleEnd Unit)), w = A ++ B → A ≠ [] → B ≠ [] → IsPath s A u →
      u = c₁ ++ a :: c₂ → IsFree (l ++ (s ++ r)) (l ++ (u ++ r)) (l ++ (t ++ r))
        (A.map (Slice.whisker · l r)) (B.map (Slice.whisker · l r)) ⟨l ++ c₁, a, c₂ ++ r⟩

/-- Strands left of a word let marks down to its bottom. -/
theorem isFree_outer_left (A : Word) {B : Word} {l₁ l₂ r : List (TangleEnd Unit)}
    {a : TangleEnd Unit} : ∀ {u : List (TangleEnd Unit)}, IsPath s A u →
      IsFree (l₁ ++ a :: (l₂ ++ (s ++ r))) (l₁ ++ a :: (l₂ ++ (u ++ r))) t
        (A.map (Slice.whisker · (l₁ ++ a :: l₂) r)) B ⟨l₁, a, l₂ ++ (u ++ r)⟩ := by
  induction A using List.reverseRecOn generalizing B with
  | nil =>
    intro u h
    obtain rfl : s = u := h
    exact isFree_bottom rfl B
  | append_singleton A x ih =>
    intro u h
    obtain ⟨v, hA, hx, rfl⟩ := isPath_append_iff.1 h
    subst hx
    have := IsFree.down_left (s := l₁ ++ a :: (l₂ ++ (s ++ r))) (t := t) (B := B)
      (A := A.map (Slice.whisker · (l₁ ++ a :: l₂) r)) (a := a) (l₁ := l₁) (l₂ := l₂ ++ x.left)
      (r := x.right ++ r) x.gen (by
        simpa [Slice.src, Slice.whisker] using
          ih (B := x.whisker (l₁ ++ a :: l₂) r :: B) hA)
    simpa [Slice.tgt, Slice.whisker] using this

/-- Strands right of a word let marks down to its bottom. -/
theorem isFree_outer_right (A : Word) {B : Word} {l r₁ r₂ : List (TangleEnd Unit)}
    {a : TangleEnd Unit} : ∀ {u : List (TangleEnd Unit)}, IsPath s A u →
      IsFree (l ++ (s ++ (r₁ ++ a :: r₂))) (l ++ (u ++ (r₁ ++ a :: r₂))) t
        (A.map (Slice.whisker · l (r₁ ++ a :: r₂))) B ⟨l ++ (u ++ r₁), a, r₂⟩ := by
  induction A using List.reverseRecOn generalizing B with
  | nil =>
    intro u h
    obtain rfl : s = u := h
    exact isFree_bottom (by simp) B
  | append_singleton A x ih =>
    intro u h
    obtain ⟨v, hA, hx, rfl⟩ := isPath_append_iff.1 h
    subst hx
    have := IsFree.down_right (s := l ++ (s ++ (r₁ ++ a :: r₂))) (t := t) (B := B)
      (A := A.map (Slice.whisker · l (r₁ ++ a :: r₂))) (a := a) (l := l ++ x.left)
      (r₁ := x.right ++ r₁) (r₂ := r₂) x.gen (by
        simpa [Slice.src, Slice.whisker] using
          ih (B := x.whisker l (r₁ ++ a :: r₂) :: B) hA)
    simpa [Slice.tgt, Slice.whisker] using this

/-- Marks on a line that is the bottom line are free. -/
theorem IsFree.of_bottom {B : Word} {m : Mark} (hu : u = s)
    (hm : m.left ++ m.point :: m.right = s) : IsFree s u t [] B m := by
  subst hu
  exact isFree_bottom hm B

/-- Marks on a line that is the top line are free. -/
theorem IsFree.of_top {A : Word} {m : Mark} (hu : u = t)
    (hm : m.left ++ m.point :: m.right = t) : IsFree s u t A [] m := by
  subst hu
  exact isFree_top hm A

/-- The places of a whiskered line. -/
theorem mark_cases {m : Mark} {l c r : List (TangleEnd Unit)}
    (h : m.left ++ m.point :: m.right = l ++ (c ++ r)) :
    (∃ l₂, l = m.left ++ m.point :: l₂ ∧ m.right = l₂ ++ (c ++ r)) ∨
      (∃ c₁ c₂, c = c₁ ++ m.point :: c₂ ∧ m.left = l ++ c₁ ∧ m.right = c₂ ++ r) ∨
        ∃ r₁, r = r₁ ++ m.point :: m.right ∧ m.left = l ++ (c ++ r₁) := by
  obtain ⟨ml, a, mr⟩ := m
  rcases List.append_eq_append_iff.1 h.symm with ⟨mid, rfl, h'⟩ | ⟨mid, rfl, h'⟩
  · -- the mark is right of the left part
    rcases List.append_eq_append_iff.1 h' with ⟨k, rfl, h''⟩ | ⟨k, rfl, h''⟩
    · exact .inr (.inr ⟨k, by simpa using h'', rfl⟩)
    · cases k with
      | nil =>
        simp only [List.nil_append] at h''
        exact .inr (.inr ⟨[], by simpa using h''.symm, by simp⟩)
      | cons b k =>
        simp only [List.cons_append, List.cons.injEq] at h''
        obtain ⟨rfl, rfl⟩ := h''
        exact .inr (.inl ⟨mid, k, rfl, rfl, rfl⟩)
  · cases mid with
    | nil =>
      simp only [List.nil_append] at h'
      cases c with
      | nil =>
        simp only [List.nil_append] at h'
        exact .inr (.inr ⟨[], by simpa using h'.symm, by simp⟩)
      | cons b c =>
        simp only [List.cons_append, List.cons.injEq] at h'
        obtain ⟨rfl, rfl⟩ := h'
        exact .inr (.inl ⟨[], c, rfl, by simp, rfl⟩)
    | cons b mid =>
      simp only [List.cons_append, List.cons.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      exact .inl ⟨mid, rfl, rfl⟩

/-- Marked words over a pushable word are refined by the word with marks below and above. -/
theorem Pushable.exists_refines {w : Word} (hw : IsPath s w t) (hp : Pushable s t w)
    (l r : List (TangleEnd Unit)) {E : List Item}
    (hE : IsItemsPath (l ++ (s ++ r)) E (l ++ (t ++ r)))
    (eE : erase E = w.map (Slice.whisker · l r)) :
    ∃ Mb Mt : List Mark, Refines (l ++ (s ++ r)) (l ++ (t ++ r)) E
      (marks Mb ++ (slices (w.map (Slice.whisker · l r)) ++ marks Mt)) := by
  have := exists_refines_pushed (w := w.map (Slice.whisker · l r)) ?_ E [] (by simpa using eE.symm)
    rfl hE
  · simpa using this
  intro v A B m hAB hA hB hm
  obtain ⟨A₀, B₀, rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 hAB
  obtain ⟨v₀, hA₀, -⟩ := isPath_append_iff.1 hw
  obtain rfl : v = l ++ (v₀ ++ r) := by
    have key : ∀ (w : Word) {s t t' : List (TangleEnd Unit)}, IsPath s w t → IsPath s w t' →
        t = t' := by
      intro w
      induction w with
      | nil => exact fun h h' => h.symm.trans h'
      | cons x w ih => exact fun h h' => ih h.2 h'.2
    exact key _ hA (hA₀.whisker l r)
  by_cases hA₀0 : A₀ = []
  · subst hA₀0
    obtain rfl : s = v₀ := hA₀
    exact isFree_bottom hm _
  by_cases hB₀0 : B₀ = []
  · subst hB₀0
    have e : l ++ (v₀ ++ r) = l ++ (t ++ r) := hB
    rw [e] at hm ⊢
    exact isFree_top hm _
  obtain ⟨ml, a, mr⟩ := m
  rcases mark_cases hm with ⟨l₂, e, e'⟩ | ⟨c₁, c₂, e, e', e''⟩ | ⟨r₁, e, e'⟩
  · simp only at e e'
    subst e e'
    have := isFree_outer_left (t := ml ++ a :: l₂ ++ (t ++ r)) (l₁ := ml) (a := a) (l₂ := l₂)
      (r := r) (B := B₀.map (Slice.whisker · (ml ++ a :: l₂) r)) A₀ hA₀
    simpa using this
  · simp only at e e' e''
    subst e' e''
    exact hp A₀ B₀ v₀ c₁ a c₂ l r rfl hA₀0 hB₀0 hA₀ e
  · simp only at e e'
    subst e e'
    exact isFree_outer_right A₀ hA₀

theorem pushable_of_length_le_one {w : Word} (h : w.length ≤ 1) : Pushable s t w := by
  intro A B u c₁ a c₂ l r e hA hB _ _
  subst e
  rw [List.length_append] at h
  have := List.length_pos_iff.2 hA
  have := List.length_pos_iff.2 hB
  omega

/-- A word of two slices is pushable if the marks between them are free. -/
theorem pushable_two {x y : Slice Unit (NoCoupon Unit)}
    (h : ∀ (c₁ : List (TangleEnd Unit)) (a : TangleEnd Unit) (c₂ l r : List (TangleEnd Unit)),
      x.tgt = c₁ ++ a :: c₂ → IsFree (l ++ (s ++ r)) (l ++ (x.tgt ++ r)) (l ++ (t ++ r))
        [x.whisker l r] [y.whisker l r] ⟨l ++ c₁, a, c₂ ++ r⟩) : Pushable s t [x, y] := by
  intro A B u c₁ a c₂ l r e hA hB hp hu
  rcases A with _ | ⟨x', _ | ⟨y', A⟩⟩
  · exact absurd rfl hA
  · obtain ⟨rfl, rfl⟩ : x = x' ∧ [y] = B := by simpa using e
    obtain ⟨-, rfl⟩ := hp
    exact h c₁ a c₂ l r hu
  · simp at e
    exact absurd e.2.2.2 hB

/-- A word of three slices is pushable if the marks between them are free. -/
theorem pushable_three {x y z : Slice Unit (NoCoupon Unit)}
    (h : ∀ (c₁ : List (TangleEnd Unit)) (a : TangleEnd Unit) (c₂ l r : List (TangleEnd Unit)),
      (x.tgt = c₁ ++ a :: c₂ → IsFree (l ++ (s ++ r)) (l ++ (x.tgt ++ r)) (l ++ (t ++ r))
        [x.whisker l r] [y.whisker l r, z.whisker l r] ⟨l ++ c₁, a, c₂ ++ r⟩) ∧
      (y.tgt = c₁ ++ a :: c₂ → IsFree (l ++ (s ++ r)) (l ++ (y.tgt ++ r)) (l ++ (t ++ r))
        [x.whisker l r, y.whisker l r] [z.whisker l r] ⟨l ++ c₁, a, c₂ ++ r⟩)) :
    Pushable s t [x, y, z] := by
  intro A B u c₁ a c₂ l r e hA hB hp hu
  rcases A with _ | ⟨x', _ | ⟨y', _ | ⟨z', A⟩⟩⟩
  · exact absurd rfl hA
  · obtain ⟨rfl, rfl⟩ : x = x' ∧ [y, z] = B := by simpa using e
    obtain ⟨-, rfl⟩ := hp
    exact (h c₁ a c₂ l r).1 hu
  · obtain ⟨rfl, rfl, rfl⟩ : x = x' ∧ y = y' ∧ [z] = B := by simpa using e
    obtain ⟨-, -, rfl⟩ := hp
    exact (h c₁ a c₂ l r).2 hu
  · simp at e
    exact absurd e.2.2.2.2 hB

theorem pushable_interchange (g h : Generator Unit (NoCoupon Unit))
    (m : List (TangleEnd Unit)) :
    Pushable (g.src ++ m ++ h.src) (g.tgt ++ m ++ h.tgt)
        [⟨[], g, m ++ h.src⟩, ⟨g.tgt ++ m, h, []⟩] ∧
      Pushable (g.src ++ m ++ h.src) (g.tgt ++ m ++ h.tgt)
        [⟨g.src ++ m, h, []⟩, ⟨[], g, m ++ h.tgt⟩] := by
  constructor <;> refine pushable_two fun c₁ a c₂ l r e => ?_
  · replace e : c₁ ++ a :: c₂ = g.tgt ++ (m ++ h.src) := by simpa [Slice.tgt] using e.symm
    rcases mark_cases (m := ⟨c₁, a, c₂⟩) e with ⟨l₂, e₁, e₂⟩ | ⟨d₁, d₂, e₁, e₂, e₃⟩ |
      ⟨r₁, e₁, e₂⟩ <;> simp only at e₁ e₂
    · subst e₂
      have := IsFree.up_left (s := l ++ (g.src ++ m ++ h.src ++ r))
        (t := l ++ (g.tgt ++ m ++ h.tgt ++ r)) (A := [⟨l, g, m ++ h.src ++ r⟩]) (B := [])
        (l₁ := l ++ c₁) (a := a) (l₂ := l₂ ++ m) (r := r) h
        (by refine .of_top ?_ ?_ <;> simp [e₁])
      simpa [e₁, Slice.tgt, Slice.whisker] using this
    · simp only at e₃
      subst e₂ e₃ e₁
      have := IsFree.up_left (s := l ++ (g.src ++ (d₁ ++ a :: d₂) ++ h.src ++ r))
        (t := l ++ (g.tgt ++ (d₁ ++ a :: d₂) ++ h.tgt ++ r))
        (A := [⟨l, g, (d₁ ++ a :: d₂) ++ h.src ++ r⟩]) (B := [])
        (l₁ := l ++ (g.tgt ++ d₁)) (a := a) (l₂ := d₂) (r := r) h
        (by refine .of_top ?_ ?_ <;> simp)
      simpa [Slice.tgt, Slice.whisker] using this
    · subst e₂
      have := IsFree.down_right (s := l ++ (g.src ++ m ++ h.src ++ r))
        (t := l ++ (g.tgt ++ m ++ h.tgt ++ r)) (A := []) (B := [⟨l ++ (g.tgt ++ m), h, r⟩])
        (l := l) (a := a) (r₁ := m ++ r₁) (r₂ := c₂ ++ r) g
        (by refine .of_bottom ?_ ?_ <;> simp [e₁])
      simpa [e₁, Slice.tgt, Slice.whisker] using this
  · replace e : c₁ ++ a :: c₂ = g.src ++ (m ++ h.tgt) := by simpa [Slice.tgt] using e.symm
    rcases mark_cases (m := ⟨c₁, a, c₂⟩) e with ⟨l₂, e₁, e₂⟩ | ⟨d₁, d₂, e₁, e₂, e₃⟩ |
      ⟨r₁, e₁, e₂⟩ <;> simp only at e₁ e₂
    · subst e₂
      have := IsFree.down_left (s := l ++ (g.src ++ m ++ h.src ++ r))
        (t := l ++ (g.tgt ++ m ++ h.tgt ++ r)) (A := []) (B := [⟨l, g, m ++ h.tgt ++ r⟩])
        (l₁ := l ++ c₁) (a := a) (l₂ := l₂ ++ m) (r := r) h
        (by refine .of_bottom ?_ ?_ <;> simp [e₁])
      simpa [e₁, Slice.tgt, Slice.whisker] using this
    · simp only at e₃
      subst e₂ e₃ e₁
      have := IsFree.down_left (s := l ++ (g.src ++ (d₁ ++ a :: d₂) ++ h.src ++ r))
        (t := l ++ (g.tgt ++ (d₁ ++ a :: d₂) ++ h.tgt ++ r))
        (A := []) (B := [⟨l, g, (d₁ ++ a :: d₂) ++ h.tgt ++ r⟩])
        (l₁ := l ++ (g.src ++ d₁)) (a := a) (l₂ := d₂) (r := r) h
        (by refine .of_bottom ?_ ?_ <;> simp)
      simpa [Slice.tgt, Slice.whisker] using this
    · subst e₂
      have := IsFree.up_right (s := l ++ (g.src ++ m ++ h.src ++ r))
        (t := l ++ (g.tgt ++ m ++ h.tgt ++ r)) (A := [⟨l ++ (g.src ++ m), h, r⟩]) (B := [])
        (l := l) (a := a) (r₁ := m ++ r₁) (r₂ := c₂ ++ r) g
        (by refine .of_top ?_ ?_ <;> simp [e₁])
      simpa [e₁, Slice.tgt, Slice.whisker] using this

/-- The places of a line of two ends. -/
theorem two_ends {x y a : TangleEnd Unit} {c₁ c₂ : List (TangleEnd Unit)}
    (h : [x, y] = c₁ ++ a :: c₂) :
    (c₁ = [] ∧ a = x ∧ c₂ = [y]) ∨ (c₁ = [x] ∧ a = y ∧ c₂ = []) := by
  rcases c₁ with _ | ⟨p, _ | ⟨q, c₁⟩⟩ <;> simp_all

/-- The places of a line of three ends. -/
theorem three_ends {x y z a : TangleEnd Unit} {c₁ c₂ : List (TangleEnd Unit)}
    (h : [x, y, z] = c₁ ++ a :: c₂) :
    (c₁ = [] ∧ a = x ∧ c₂ = [y, z]) ∨ (c₁ = [x] ∧ a = y ∧ c₂ = [z]) ∨
      (c₁ = [x, y] ∧ a = z ∧ c₂ = []) := by
  rcases c₁ with _ | ⟨p, _ | ⟨q, _ | ⟨v, c₁⟩⟩⟩ <;> simp_all

theorem pushable_crossingPair (a b : TangleEnd Unit) (o : Bool) :
    Pushable [a, b] [a, b] [⟨[], .crossing a b o, []⟩, ⟨[], .crossing b a !o, []⟩] := by
  refine pushable_two fun c₁ p c₂ l r e => ?_
  have hL : ∀ B : Word, IsFree (l ++ a :: b :: r) (l ++ a :: b :: r) (l ++ a :: b :: r) [] B
      ⟨l, a, b :: r⟩ ∧ IsFree (l ++ a :: b :: r) (l ++ a :: b :: r) (l ++ a :: b :: r) [] B
      ⟨l ++ [a], b, r⟩ := fun B => ⟨.of_bottom rfl rfl, .of_bottom rfl (by simp)⟩
  cases o
  · have h₀ := (hL (⟨l, .crossing a b false, r⟩ :: [⟨l, .crossing b a true, r⟩])).2.down_over_false
    have h₁ := (hL (⟨l, .crossing a b false, r⟩ :: [⟨l, .crossing b a true, r⟩])).1.down_under_false
      (hL _).2
    simp only [Slice.tgt, Generator.tgt, List.nil_append, List.append_nil] at e
    rcases two_ends e with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simpa [Slice.whisker, Slice.tgt, Generator.tgt] using h₀
    · simpa [Slice.whisker, Slice.tgt, Generator.tgt] using h₁
  · have h₁ := (hL (⟨l, .crossing a b true, r⟩ :: [⟨l, .crossing b a false, r⟩])).1.down_over
    have h₀ := (hL (⟨l, .crossing a b true, r⟩ :: [⟨l, .crossing b a false, r⟩])).2.down_under h₁
    simp only [Slice.tgt, Generator.tgt, List.nil_append, List.append_nil] at e
    rcases two_ends e with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simpa [Slice.whisker, Slice.tgt, Generator.tgt] using h₀
    · simpa [Slice.whisker, Slice.tgt, Generator.tgt] using h₁

theorem pushable_triangle_left (a b c : TangleEnd Unit) :
    Pushable [a, b, c] [c, b, a] [⟨[], .crossing a b true, [c]⟩, ⟨[b], .crossing a c true, []⟩,
      ⟨[], .crossing b c true, [a]⟩] := by
  refine pushable_three fun c₁ p c₂ l r => ?_
  let S := l ++ a :: b :: c :: r
  let T := l ++ c :: b :: a :: r
  let x : Slice Unit (NoCoupon Unit) := ⟨l, .crossing a b true, c :: r⟩
  let y : Slice Unit (NoCoupon Unit) := ⟨l ++ [b], .crossing a c true, r⟩
  let z : Slice Unit (NoCoupon Unit) := ⟨l, .crossing b c true, a :: r⟩
  have h₁₁ := (IsFree.of_bottom (s := S) (t := T) (B := x :: [y, z]) (u := l ++ a :: b :: (c :: r))
    (m := ⟨l, a, b :: c :: r⟩) rfl rfl).down_over
  have h₁₀ := (IsFree.of_bottom (s := S) (t := T) (B := x :: [y, z]) (u := l ++ a :: b :: (c :: r))
    (m := ⟨l ++ [a], b, c :: r⟩) rfl (by simp [S])).down_under h₁₁
  have h₁₂ := IsFree.down_right (s := S) (t := T) (A := []) (B := [y, z]) (l := l) (r₁ := [])
    (r₂ := r) (a := c) (.crossing a b true)
    (.of_bottom (by simp [S, Generator.src]) (by simp [S, Generator.src]))
  have h₂₂ := IsFree.down_over (s := S) (t := T) (A := [] ++ [x]) (B := [z]) (l := l ++ [b])
    (a := a) (b := c) (r := r) (by simpa [x, y, S] using h₁₁)
  have h₂₀ := IsFree.down_left (s := S) (t := T) (A := [] ++ [x]) (B := [z]) (l₁ := l) (l₂ := [])
    (a := b) (r := r) (.crossing a c true) (by simpa [x, y, S, Generator.src] using h₁₀)
  have h₂₁ := IsFree.down_under (s := S) (t := T) (A := [] ++ [x]) (B := [z]) (l := l ++ [b])
    (a := a) (b := c) (r := r) (by simpa [x, y, S, Generator.tgt] using h₁₂) h₂₂
  constructor <;> intro e <;> simp only [Slice.tgt, Generator.tgt, List.nil_append,
    List.append_nil, List.cons_append] at e <;>
    rcases three_ends e with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · simpa [x, y, z, S, T, Slice.whisker, Slice.tgt, Generator.tgt] using h₁₀
  · simpa [x, y, z, S, T, Slice.whisker, Slice.tgt, Generator.tgt] using h₁₁
  · simpa [x, y, z, S, T, Slice.whisker, Slice.tgt, Generator.tgt] using h₁₂
  · simpa [x, y, z, S, T, Slice.whisker, Slice.tgt, Generator.tgt] using h₂₀
  · simpa [x, y, z, S, T, Slice.whisker, Slice.tgt, Generator.tgt] using h₂₁
  · simpa [x, y, z, S, T, Slice.whisker, Slice.tgt, Generator.tgt] using h₂₂

theorem pushable_triangle_right (a b c : TangleEnd Unit) :
    Pushable [a, b, c] [c, b, a] [⟨[a], .crossing b c true, []⟩, ⟨[], .crossing a c true, [b]⟩,
      ⟨[c], .crossing a b true, []⟩] := by
  refine pushable_three fun c₁ p c₂ l r => ?_
  let S := l ++ a :: b :: c :: r
  let T := l ++ c :: b :: a :: r
  let x : Slice Unit (NoCoupon Unit) := ⟨l ++ [a], .crossing b c true, r⟩
  let y : Slice Unit (NoCoupon Unit) := ⟨l, .crossing a c true, b :: r⟩
  let z : Slice Unit (NoCoupon Unit) := ⟨l ++ [c], .crossing a b true, r⟩
  have h₁₀ := IsFree.down_left (s := S) (t := T) (A := []) (B := [y, z]) (l₁ := l) (l₂ := [])
    (a := a) (r := r) (.crossing b c true)
    (.of_bottom (by simp [S, Generator.src]) (by simp [S, Generator.src]))
  have h₁₂ := IsFree.down_over (s := S) (t := T) (A := []) (B := [y, z]) (l := l ++ [a])
    (a := b) (b := c) (r := r) (.of_bottom (by simp [S]) (by simp [S]))
  have h₁₁ := IsFree.down_under (s := S) (t := T) (A := []) (B := [y, z]) (l := l ++ [a])
    (a := b) (b := c) (r := r) (.of_bottom (by simp [S]) (by simp [S])) h₁₂
  have h₂₂ := IsFree.down_right (s := S) (t := T) (A := [] ++ [x]) (B := [z]) (l := l) (r₁ := [])
    (r₂ := r) (a := b) (.crossing a c true) (by simpa [x, y, S, Generator.src] using h₁₂)
  have h₂₁ := IsFree.down_over (s := S) (t := T) (A := [] ++ [x]) (B := [z]) (l := l)
    (a := a) (b := c) (r := b :: r) (by simpa [x, y, S, Generator.tgt] using h₁₀)
  have h₂₀ := IsFree.down_under (s := S) (t := T) (A := [] ++ [x]) (B := [z]) (l := l)
    (a := a) (b := c) (r := b :: r) (by simpa [x, y, S, Generator.tgt] using h₁₁) h₂₁
  constructor <;> intro e <;> simp only [Slice.tgt, Generator.tgt, List.nil_append,
    List.append_nil, List.cons_append] at e <;>
    rcases three_ends e with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · simpa [x, y, z, S, T, Slice.whisker, Slice.tgt, Generator.tgt] using h₁₀
  · simpa [x, y, z, S, T, Slice.whisker, Slice.tgt, Generator.tgt] using h₁₁
  · simpa [x, y, z, S, T, Slice.whisker, Slice.tgt, Generator.tgt] using h₁₂
  · simpa [x, y, z, S, T, Slice.whisker, Slice.tgt, Generator.tgt] using h₂₀
  · simpa [x, y, z, S, T, Slice.whisker, Slice.tgt, Generator.tgt] using h₂₁
  · simpa [x, y, z, S, T, Slice.whisker, Slice.tgt, Generator.tgt] using h₂₂

theorem pushable_slideCup (v a : TangleEnd Unit) (o : Bool) :
    Pushable [v] [a, a.flip, v] [⟨[v], .cup a, []⟩, ⟨[], .crossing v a o, [a.flip]⟩,
      ⟨[a], .crossing v a.flip o, []⟩] := by
  refine pushable_three fun c₁ p c₂ l r => ?_
  let S := l ++ v :: r
  let T := l ++ a :: a.flip :: v :: r
  let x : Slice Unit (NoCoupon Unit) := ⟨l ++ [v], .cup a, r⟩
  let y : Slice Unit (NoCoupon Unit) := ⟨l, .crossing v a o, a.flip :: r⟩
  let z : Slice Unit (NoCoupon Unit) := ⟨l ++ [a], .crossing v a.flip o, r⟩
  have h₁₀ := IsFree.down_left (s := S) (t := T) (A := []) (B := [y, z]) (l₁ := l) (l₂ := [])
    (a := v) (r := r) (.cup a)
    (.of_bottom (by simp [S, Generator.src]) (by simp [S, Generator.src]))
  have h₂₀ := IsFree.up_left (s := S) (t := T) (A := [x, y]) (B := []) (l₁ := l) (l₂ := [])
    (a := a) (r := r) (.crossing v a.flip o)
    (.of_top (by simp [T, Generator.tgt]) (by simp [T, Generator.tgt]))
  obtain ⟨h₂₁, h₂₂⟩ : IsFree S (l ++ a :: v :: a.flip :: r) T [x, y] [z]
      ⟨l ++ [a], v, a.flip :: r⟩ ∧ IsFree S (l ++ a :: v :: a.flip :: r) T [x, y] [z]
      ⟨l ++ [a, v], a.flip, r⟩ := by
    have top₀ : IsFree S (l ++ [a] ++ a.flip :: v :: r) T ([x, y] ++ [z]) []
        ⟨l ++ [a], a.flip, v :: r⟩ := .of_top (by simp [T]) (by simp [T])
    have top₁ : IsFree S (l ++ [a] ++ a.flip :: v :: r) T ([x, y] ++ [z]) []
        ⟨l ++ [a] ++ [a.flip], v, r⟩ := .of_top (by simp [T]) (by simp [T])
    cases o
    · exact ⟨by simpa [z] using top₁.up_under_false top₀, by simpa [z] using top₀.up_over_false⟩
    · exact ⟨by simpa [z] using top₁.up_over, by simpa [z] using top₀.up_under top₁⟩
  have h₁₂ := IsFree.up_right (s := S) (t := T) (A := [x]) (B := [z]) (l := l) (r₁ := [])
    (r₂ := r) (a := a.flip) (.crossing v a o) (by simpa [x, y, z, S, Generator.tgt] using h₂₂)
  have h₁₁ : IsFree S (l ++ v :: a :: a.flip :: r) T [x] [y, z] ⟨l ++ [v], a, a.flip :: r⟩ := by
    cases o
    · exact IsFree.up_over_false (l := l) (r := a.flip :: r)
        (by simpa [x, y, z, S, Generator.src] using h₂₀)
    · exact IsFree.up_under (l := l) (r := a.flip :: r)
        (by simpa [x, y, z, S, Generator.src] using h₂₀)
        (by simpa [x, y, z, S] using h₂₁)
  constructor <;> intro e <;> simp only [Slice.tgt, Generator.tgt, List.nil_append,
    List.append_nil, List.cons_append] at e <;>
    rcases three_ends e with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · simpa [x, y, z, S, T, Slice.whisker, Slice.tgt, Generator.tgt] using h₁₀
  · simpa [x, y, z, S, T, Slice.whisker, Slice.tgt, Generator.tgt] using h₁₁
  · simpa [x, y, z, S, T, Slice.whisker, Slice.tgt, Generator.src, Generator.tgt] using h₁₂
  · simpa [x, y, z, S, T, Slice.whisker, Slice.tgt, Generator.src, Generator.tgt] using h₂₀
  · simpa [x, y, z, S, T, Slice.whisker, Slice.tgt, Generator.tgt] using h₂₁
  · simpa [x, y, z, S, T, Slice.whisker, Slice.tgt, Generator.tgt] using h₂₂

theorem pushable_slideCap (v a : TangleEnd Unit) (o : Bool) :
    Pushable [v, a, a.flip] [v] [⟨[], .crossing v a o, [a.flip]⟩,
      ⟨[a], .crossing v a.flip o, []⟩, ⟨[], .cap a, [v]⟩] := by
  refine pushable_three fun c₁ p c₂ l r => ?_
  let S := l ++ v :: a :: a.flip :: r
  let T := l ++ v :: r
  let x : Slice Unit (NoCoupon Unit) := ⟨l, .crossing v a o, a.flip :: r⟩
  let y : Slice Unit (NoCoupon Unit) := ⟨l ++ [a], .crossing v a.flip o, r⟩
  let z : Slice Unit (NoCoupon Unit) := ⟨l, .cap a, v :: r⟩
  have h₁₂ := IsFree.down_right (s := S) (t := T) (A := []) (B := [y, z]) (l := l) (r₁ := [])
    (r₂ := r) (a := a.flip) (.crossing v a o)
    (.of_bottom (by simp [S, Generator.src]) (by simp [S, Generator.src]))
  obtain ⟨h₁₀, h₁₁⟩ : IsFree S (l ++ a :: v :: a.flip :: r) T [x] [y, z]
      ⟨l, a, v :: a.flip :: r⟩ ∧ IsFree S (l ++ a :: v :: a.flip :: r) T [x] [y, z]
      ⟨l ++ [a], v, a.flip :: r⟩ := by
    have b₀ : IsFree S (l ++ v :: a :: (a.flip :: r)) T [] (x :: [y, z])
        ⟨l, v, a :: a.flip :: r⟩ := .of_bottom rfl rfl
    have b₁ : IsFree S (l ++ v :: a :: (a.flip :: r)) T [] (x :: [y, z])
        ⟨l ++ [v], a, a.flip :: r⟩ := .of_bottom rfl (by simp [S])
    cases o
    · exact ⟨by simpa [x] using b₁.down_over_false, by simpa [x] using b₀.down_under_false b₁⟩
    · exact ⟨by simpa [x] using b₁.down_under b₀.down_over, by simpa [x] using b₀.down_over⟩
  have h₂₀ := IsFree.down_left (s := S) (t := T) (A := [x]) (B := [z]) (l₁ := l) (l₂ := [])
    (a := a) (r := r) (.crossing v a.flip o) (by simpa [x, y, z, S, Generator.src] using h₁₀)
  obtain ⟨h₂₁, h₂₂⟩ : IsFree S (l ++ a :: a.flip :: v :: r) T [x, y] [z]
      ⟨l ++ [a], a.flip, v :: r⟩ ∧ IsFree S (l ++ a :: a.flip :: v :: r) T [x, y] [z]
      ⟨l ++ [a, a.flip], v, r⟩ := by
    have c₀ : IsFree S (l ++ [a] ++ v :: a.flip :: r) T [x] (y :: [z])
        ⟨l ++ [a], v, a.flip :: r⟩ := by simpa using h₁₁
    have c₁ : IsFree S (l ++ [a] ++ v :: a.flip :: r) T [x] (y :: [z])
        ⟨l ++ [a] ++ [v], a.flip, r⟩ := by
      simpa [x, y, z, S, Generator.tgt] using h₁₂
    cases o
    · exact ⟨by simpa [y] using c₁.down_over_false, by simpa [y] using c₀.down_under_false c₁⟩
    · exact ⟨by simpa [y] using c₁.down_under c₀.down_over, by simpa [y] using c₀.down_over⟩
  constructor <;> intro e <;> simp only [Slice.tgt, Generator.tgt, List.nil_append,
    List.append_nil, List.cons_append] at e <;>
    rcases three_ends e with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · simpa [x, y, z, S, T, Slice.whisker, Slice.tgt, Generator.tgt] using h₁₀
  · simpa [x, y, z, S, T, Slice.whisker, Slice.tgt, Generator.tgt] using h₁₁
  · simpa [x, y, z, S, T, Slice.whisker, Slice.tgt, Generator.tgt] using h₁₂
  · simpa [x, y, z, S, T, Slice.whisker, Slice.tgt, Generator.tgt] using h₂₀
  · simpa [x, y, z, S, T, Slice.whisker, Slice.tgt, Generator.tgt] using h₂₁
  · simpa [x, y, z, S, T, Slice.whisker, Slice.tgt, Generator.tgt] using h₂₂

theorem pushable_zigzagLeft (a : TangleEnd Unit) :
    Pushable [a] [a] [⟨[a], .cup a.flip, []⟩, ⟨[], .cap a, [a]⟩] := by
  refine pushable_two fun c₁ p c₂ l r e => ?_
  let x : Slice Unit (NoCoupon Unit) := ⟨l ++ [a], .cup a.flip, r⟩
  let z : Slice Unit (NoCoupon Unit) := ⟨l, .cap a, a :: r⟩
  have h₀ := IsFree.down_left (s := l ++ a :: r) (t := l ++ a :: r) (A := []) (B := [z]) (l₁ := l)
    (l₂ := []) (a := a) (r := r) (.cup a.flip)
    (.of_bottom (by simp [Generator.src]) (by simp [Generator.src]))
  have h₂ := IsFree.up_right (s := l ++ a :: r) (t := l ++ a :: r) (A := [x]) (B := []) (l := l)
    (r₁ := []) (r₂ := r) (a := a) (.cap a)
    (.of_top (by simp [Generator.tgt]) (by simp [Generator.tgt]))
  have h₁ : IsFree (l ++ a :: r) (l ++ a :: a.flip :: a :: r) (l ++ a :: r) [x] [z]
      ⟨l ++ [a], a.flip, a :: r⟩ :=
    isFree_cap_right (l := l) (r := a :: r) (by simpa [x, z, Generator.tgt] using h₀)
  simp only [Slice.tgt, Generator.tgt, List.nil_append, List.append_nil, List.cons_append,
    TangleEnd.flip_flip] at e
  rcases three_ends e with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · simpa [x, z, Slice.whisker, Slice.tgt, Generator.tgt] using h₀
  · simpa [x, z, Slice.whisker, Slice.tgt, Generator.tgt] using h₁
  · simpa [x, z, Slice.whisker, Slice.tgt, Generator.src, Generator.tgt] using h₂

theorem pushable_zigzagRight (a : TangleEnd Unit) :
    Pushable [a] [a] [⟨[], .cup a, [a]⟩, ⟨[a], .cap a.flip, []⟩] := by
  refine pushable_two fun c₁ p c₂ l r e => ?_
  let x : Slice Unit (NoCoupon Unit) := ⟨l, .cup a, a :: r⟩
  let z : Slice Unit (NoCoupon Unit) := ⟨l ++ [a], .cap a.flip, r⟩
  have h₂ := IsFree.down_right (s := l ++ a :: r) (t := l ++ a :: r) (A := []) (B := [z]) (l := l)
    (r₁ := []) (r₂ := r) (a := a) (.cup a)
    (.of_bottom (by simp [Generator.src]) (by simp [Generator.src]))
  have h₀ := IsFree.up_left (s := l ++ a :: r) (t := l ++ a :: r) (A := [x]) (B := []) (l₁ := l)
    (l₂ := []) (a := a) (r := r) (.cap a.flip)
    (.of_top (by simp [Generator.tgt]) (by simp [Generator.tgt]))
  have h₁ := isFree_cup_right (s := l ++ a :: r) (t := l ++ a :: r) (A := []) (B := [z]) (a := a)
    (l := l) (r := a :: r) (by simpa [x, z, Generator.src] using h₀)
  simp only [Slice.tgt, Generator.tgt, List.nil_append, List.cons_append] at e
  rcases three_ends e with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · simpa [x, z, Slice.whisker, Slice.tgt, Generator.src, Generator.tgt] using h₀
  · simpa [x, z, Slice.whisker, Slice.tgt, Generator.tgt] using h₁
  · simpa [x, z, Slice.whisker, Slice.tgt, Generator.tgt] using h₂

theorem pushable_curl_right (a : TangleEnd Unit) (o : Bool) :
    Pushable [a] [a] [⟨[a], .cup a, []⟩, ⟨[], .crossing a a o, [a.flip]⟩,
      ⟨[a], .cap a, []⟩] := by
  refine pushable_three fun c₁ p c₂ l r => ?_
  let S := l ++ a :: r
  let x : Slice Unit (NoCoupon Unit) := ⟨l ++ [a], .cup a, r⟩
  let y : Slice Unit (NoCoupon Unit) := ⟨l, .crossing a a o, a.flip :: r⟩
  let z : Slice Unit (NoCoupon Unit) := ⟨l ++ [a], .cap a, r⟩
  have h₁₀ : IsFree S (l ++ a :: a :: a.flip :: r) S [x] [y, z] ⟨l, a, a :: a.flip :: r⟩ := by
    simpa [x, y, z, S, Generator.tgt] using IsFree.down_left (s := S) (t := S) (A := [])
      (B := [y, z]) (l₁ := l) (l₂ := []) (a := a) (r := r) (.cup a)
      (.of_bottom (by simp [S, Generator.src]) (by simp [S, Generator.src]))
  have h₂₀ : IsFree S (l ++ a :: a :: a.flip :: r) S [x, y] [z] ⟨l, a, a :: a.flip :: r⟩ := by
    simpa [x, y, z, S, Generator.src] using IsFree.up_left (s := S) (t := S) (A := [x, y])
      (B := []) (l₁ := l) (l₂ := []) (a := a) (r := r) (.cap a)
      (.of_top (by simp [S, Generator.tgt]) (by simp [S, Generator.tgt]))
  obtain ⟨h₁₁, h₁₂, h₂₁, h₂₂⟩ :
      IsFree S (l ++ a :: a :: a.flip :: r) S [x] [y, z] ⟨l ++ [a], a, a.flip :: r⟩ ∧
      IsFree S (l ++ a :: a :: a.flip :: r) S [x] [y, z] ⟨l ++ [a, a], a.flip, r⟩ ∧
      IsFree S (l ++ a :: a :: a.flip :: r) S [x, y] [z] ⟨l ++ [a], a, a.flip :: r⟩ ∧
      IsFree S (l ++ a :: a :: a.flip :: r) S [x, y] [z] ⟨l ++ [a, a], a.flip, r⟩ := by
    cases o
    · have h₁₁ := IsFree.up_over_false (s := S) (t := S) (A := [x]) (B := [z]) (l := l) (a := a)
        (b := a) (r := a.flip :: r) h₂₀
      have h₁₂ := isFree_cup_right (s := S) (t := S) (A := []) (B := [y, z]) (a := a)
        (l := l ++ [a]) (r := r) (by simpa [x, y, S] using h₁₁)
      have h₂₂ := IsFree.down_right (s := S) (t := S) (A := [x]) (B := [z]) (l := l) (r₁ := [])
        (r₂ := r) (a := a.flip) (.crossing a a false)
        (by simpa [x, y, S, Generator.src] using h₁₂)
      have h₂₁ := isFree_cap_left (s := S) (t := S) (A := [x, y]) (B := []) (a := a)
        (l := l ++ [a]) (r := r) (by simpa [x, y, z, S, Generator.tgt] using h₂₂)
      refine ⟨h₁₁, ?_, ?_, ?_⟩
      · simpa [x, y, z, S] using h₁₂
      · simpa [x, y, z, S] using h₂₁
      · simpa [x, y, z, S, Generator.tgt] using h₂₂
    · have h₂₁ := IsFree.down_over (s := S) (t := S) (A := [x]) (B := [z]) (l := l) (a := a)
        (b := a) (r := a.flip :: r) h₁₀
      have h₂₂ := isFree_cap_right (s := S) (t := S) (A := [x, y]) (B := []) (a := a)
        (l := l ++ [a]) (r := r) (by simpa [x, y, z, S] using h₂₁)
      have h₁₂ := IsFree.up_right (s := S) (t := S) (A := [x]) (B := [z]) (l := l) (r₁ := [])
        (r₂ := r) (a := a.flip) (.crossing a a true)
        (by simpa [x, y, z, S, Generator.tgt] using h₂₂)
      have h₁₁ := isFree_cup_left (s := S) (t := S) (A := []) (B := [y, z]) (a := a)
        (l := l ++ [a]) (r := r) (by simpa [x, y, z, S, Generator.src] using h₁₂)
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [x, y, z, S] using h₁₁
      · simpa [x, y, z, S, Generator.src] using h₁₂
      · simpa [x, y, z, S] using h₂₁
      · simpa [x, y, z, S] using h₂₂
  constructor <;> intro e <;> simp only [Slice.tgt, Generator.tgt, List.nil_append,
    List.append_nil, List.cons_append] at e <;>
    rcases three_ends e with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · simpa [x, y, z, S, Slice.whisker, Slice.tgt, Generator.tgt] using h₁₀
  · simpa [x, y, z, S, Slice.whisker, Slice.tgt, Generator.tgt] using h₁₁
  · simpa [x, y, z, S, Slice.whisker, Slice.tgt, Generator.tgt] using h₁₂
  · simpa [x, y, z, S, Slice.whisker, Slice.tgt, Generator.tgt] using h₂₀
  · simpa [x, y, z, S, Slice.whisker, Slice.tgt, Generator.tgt] using h₂₁
  · simpa [x, y, z, S, Slice.whisker, Slice.tgt, Generator.tgt] using h₂₂

theorem pushable_curl_left (a : TangleEnd Unit) (o : Bool) :
    Pushable [a] [a] [⟨[], .cup a.flip, [a]⟩, ⟨[a.flip], .crossing a a o, []⟩,
      ⟨[], .cap a.flip, [a]⟩] := by
  refine pushable_three fun c₁ p c₂ l r => ?_
  let S := l ++ a :: r
  let x : Slice Unit (NoCoupon Unit) := ⟨l, .cup a.flip, a :: r⟩
  let y : Slice Unit (NoCoupon Unit) := ⟨l ++ [a.flip], .crossing a a o, r⟩
  let z : Slice Unit (NoCoupon Unit) := ⟨l, .cap a.flip, a :: r⟩
  have h₁₂ : IsFree S (l ++ a.flip :: a :: a :: r) S [x] [y, z] ⟨l ++ [a.flip, a], a, r⟩ := by
    simpa [x, y, z, S, Generator.tgt] using IsFree.down_right (s := S) (t := S) (A := [])
      (B := [y, z]) (l := l) (r₁ := []) (r₂ := r) (a := a) (.cup a.flip)
      (.of_bottom (by simp [S, Generator.src]) (by simp [S, Generator.src]))
  have h₂₂ : IsFree S (l ++ a.flip :: a :: a :: r) S [x, y] [z] ⟨l ++ [a.flip, a], a, r⟩ := by
    simpa [x, y, z, S, Generator.src] using IsFree.up_right (s := S) (t := S) (A := [x, y])
      (B := []) (l := l) (r₁ := []) (r₂ := r) (a := a) (.cap a.flip)
      (.of_top (by simp [S, Generator.tgt]) (by simp [S, Generator.tgt]))
  obtain ⟨h₁₀, h₁₁, h₂₀, h₂₁⟩ :
      IsFree S (l ++ a.flip :: a :: a :: r) S [x] [y, z] ⟨l, a.flip, a :: a :: r⟩ ∧
      IsFree S (l ++ a.flip :: a :: a :: r) S [x] [y, z] ⟨l ++ [a.flip], a, a :: r⟩ ∧
      IsFree S (l ++ a.flip :: a :: a :: r) S [x, y] [z] ⟨l, a.flip, a :: a :: r⟩ ∧
      IsFree S (l ++ a.flip :: a :: a :: r) S [x, y] [z] ⟨l ++ [a.flip], a, a :: r⟩ := by
    cases o
    · have h₂₁ := IsFree.down_over_false (s := S) (t := S) (A := [x]) (B := [z])
        (l := l ++ [a.flip]) (a := a) (b := a) (r := r) (by simpa [x, y, z, S] using h₁₂)
      have h₂₀ := isFree_cap_left (s := S) (t := S) (A := [x, y]) (B := []) (a := a.flip)
        (l := l) (r := a :: r) (by simpa [x, y, z, S] using h₂₁)
      have h₁₀ := IsFree.up_left (s := S) (t := S) (A := [x]) (B := [z]) (l₁ := l) (l₂ := [])
        (a := a.flip) (r := r) (.crossing a a false)
        (by simpa [x, y, z, S, Generator.tgt] using h₂₀)
      have h₁₁ := isFree_cup_right (s := S) (t := S) (A := []) (B := [y, z]) (a := a.flip)
        (l := l) (r := a :: r) (by simpa [x, y, z, S, Generator.src] using h₁₀)
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [x, y, z, S, Generator.src] using h₁₀
      · simpa [x, y, z, S] using h₁₁
      · simpa [x, y, z, S] using h₂₀
      · simpa [x, y, z, S] using h₂₁
    · have h₁₁ := IsFree.up_over (s := S) (t := S) (A := [x]) (B := [z]) (l := l ++ [a.flip])
        (a := a) (b := a) (r := r) (by simpa [x, y, z, S] using h₂₂)
      have h₁₀ := isFree_cup_left (s := S) (t := S) (A := []) (B := [y, z]) (a := a.flip)
        (l := l) (r := a :: r) (by simpa [x, y, z, S] using h₁₁)
      have h₂₀ := IsFree.down_left (s := S) (t := S) (A := [x]) (B := [z]) (l₁ := l) (l₂ := [])
        (a := a.flip) (r := r) (.crossing a a true)
        (by simpa [x, y, z, S, Generator.src] using h₁₀)
      have h₂₁ := isFree_cap_right (s := S) (t := S) (A := [x, y]) (B := []) (a := a.flip)
        (l := l) (r := a :: r) (by simpa [x, y, z, S, Generator.tgt] using h₂₀)
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [x, y, z, S] using h₁₀
      · simpa [x, y, z, S] using h₁₁
      · simpa [x, y, z, S, Generator.tgt] using h₂₀
      · simpa [x, y, z, S] using h₂₁
  constructor <;> intro e <;> simp only [Slice.tgt, Generator.tgt, List.nil_append,
    List.append_nil, List.cons_append, TangleEnd.flip_flip] at e <;>
    rcases three_ends e with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · simpa [x, y, z, S, Slice.whisker, Slice.tgt, Generator.tgt] using h₁₀
  · simpa [x, y, z, S, Slice.whisker, Slice.tgt, Generator.tgt] using h₁₁
  · simpa [x, y, z, S, Slice.whisker, Slice.tgt, Generator.tgt] using h₁₂
  · simpa [x, y, z, S, Slice.whisker, Slice.tgt, Generator.tgt] using h₂₀
  · simpa [x, y, z, S, Slice.whisker, Slice.tgt, Generator.tgt] using h₂₁
  · simpa [x, y, z, S, Slice.whisker, Slice.tgt, Generator.tgt] using h₂₂

/-- Both sides of a move of plain diagrams are pushable. -/
theorem pushable_move {w w' : Word} (m : PlainMove w w') {s t : List (TangleEnd Unit)}
    (hw : IsPath s w t) (hw' : IsPath s w' t) : Pushable s t w ∧ Pushable s t w' := by
  have short : ∀ {s t : List (TangleEnd Unit)} {v : Word}, v.length ≤ 1 → Pushable s t v :=
    pushable_of_length_le_one
  have ends : ∀ {v : Word} {s s' t t' : List (TangleEnd Unit)}, IsPath s v t → IsPath s' v t' →
      v ≠ [] → s = s' ∧ t = t' := by
    intro v s s' t t' h h' hv
    induction v generalizing s s' with
    | nil => exact absurd rfl hv
    | cons x v ih =>
      refine ⟨h.1.symm.trans h'.1, ?_⟩
      cases v with
      | nil => exact h.2.symm.trans h'.2
      | cons y v => exact (ih h.2 h'.2 (by simp)).2
  cases m with
  | turaev h =>
    cases h with
    | interchange g h m =>
      obtain ⟨rfl, rfl⟩ := ends hw (s' := g.src ++ m ++ h.src) (t' := g.tgt ++ m ++ h.tgt)
        (by simp [IsPath, Slice.src, Slice.tgt]) (by simp)
      exact pushable_interchange g h m
    | curl a o =>
      obtain ⟨rfl, rfl⟩ := ends hw (s' := [a]) (t' := [a])
        (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) (by simp)
      exact ⟨pushable_curl_right a o, pushable_curl_left a o⟩
    | crossingPair a b o =>
      obtain ⟨rfl, rfl⟩ := ends hw (s' := [a, b]) (t' := [a, b])
        (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) (by simp)
      exact ⟨pushable_crossingPair a b o, short (by simp)⟩
    | triangle a b c =>
      obtain ⟨rfl, rfl⟩ := ends hw (s' := [a, b, c]) (t' := [c, b, a])
        (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) (by simp)
      exact ⟨pushable_triangle_left a b c, pushable_triangle_right a b c⟩
    | zigzagLeft a =>
      obtain ⟨rfl, rfl⟩ := ends hw (s' := [a]) (t' := [a])
        (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) (by simp)
      exact ⟨pushable_zigzagLeft a, short (by simp)⟩
    | zigzagRight a =>
      obtain ⟨rfl, rfl⟩ := ends hw (s' := [a]) (t' := [a])
        (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) (by simp)
      exact ⟨pushable_zigzagRight a, short (by simp)⟩
    | slideCup x a o =>
      obtain ⟨rfl, rfl⟩ := ends hw (s' := [x]) (t' := [a, a.flip, x])
        (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) (by simp)
      exact ⟨pushable_slideCup x a o, short (by simp)⟩
    | slideCap x a o =>
      obtain ⟨rfl, rfl⟩ := ends hw (s' := [x, a, a.flip]) (t' := [x])
        (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) (by simp)
      exact ⟨pushable_slideCap x a o, short (by simp)⟩
  | uncurl a o =>
    obtain ⟨rfl, rfl⟩ := ends hw (s' := [a]) (t' := [a])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) (by simp)
    exact ⟨pushable_curl_right a o, short (by simp)⟩

/-- A marked word over one side of a move inside further slices is refined by one over the other
side. -/
theorem exists_refines_of_step {before after w w' : Word} {S T : List (TangleEnd Unit)}
    {l r : List (TangleEnd Unit)} (m : PlainMove w w' ∨ PlainMove w' w)
    {E : List Item} (hE : IsItemsPath S E T)
    (eE : erase E = before ++ (w.map (Slice.whisker · l r) ++ after))
    (hp : IsPath S (before ++ (w.map (Slice.whisker · l r) ++ after)) T)
    (hp' : IsPath S (before ++ (w'.map (Slice.whisker · l r) ++ after)) T) :
    ∃ E' : List Item, erase E' = before ++ (w'.map (Slice.whisker · l r) ++ after) ∧
      Refines S T E E' := by
  obtain ⟨Ea, E₁, rfl, eEa, eE₁⟩ := exists_split_erase E before _ eE
  obtain ⟨Ew, Eb, rfl, eEw, eEb⟩ := exists_split_erase E₁ _ after eE₁
  obtain ⟨P, hEa, hE₁⟩ := hE.split
  obtain ⟨Q, hEw, hEb⟩ := hE₁.split
  have hPw : IsPath P (w.map (Slice.whisker · l r)) Q := eEw ▸ hEw.isPath_erase
  have det : ∀ (v : Word) {s t t' : List (TangleEnd Unit)}, IsPath s v t → IsPath s v t' →
      t = t' := by
    intro v
    induction v with
    | nil => exact fun h h' => h.symm.trans h'
    | cons x v ih => exact fun h h' => ih h.2 h'.2
  have hPw' : IsPath P (w'.map (Slice.whisker · l r)) Q := by
    obtain ⟨P', hb, h'⟩ := isPath_append_iff.1 hp'
    obtain rfl := det _ hb (eEa ▸ hEa.isPath_erase)
    obtain ⟨Q', hw', hafter⟩ := isPath_append_iff.1 h'
    have src : ∀ (v : Word) {s s' : List (TangleEnd Unit)}, IsPath s v T → IsPath s' v T →
        s = s' := by
      intro v
      induction v with
      | nil => exact fun h h' => h.trans h'.symm
      | cons x v _ => exact fun h h' => h.1.symm.trans h'.1
    exact src _ hafter (eEb ▸ hEb.isPath_erase) ▸ hw'
  obtain ⟨s, t, hws, hws', hPe, hQe⟩ : ∃ s t, IsPath s w t ∧ IsPath s w' t ∧
      P = l ++ (s ++ r) ∧ Q = l ++ (t ++ r) := by
    have lift : ∀ {v : Word} {P Q : List (TangleEnd Unit)}, IsPath P (v.map
        (Slice.whisker · l r)) Q → v ≠ [] →
        ∃ s t, IsPath s v t ∧ P = l ++ (s ++ r) ∧ Q = l ++ (t ++ r) := by
      intro v
      induction v with
      | nil => exact fun _ h => absurd rfl h
      | cons x v ih =>
        intro P Q h _
        obtain ⟨h₁, h₂⟩ := h
        cases v with
        | nil => exact ⟨x.src, x.tgt, ⟨rfl, rfl⟩, by rw [← h₁, Slice.src_whisker],
            by rw [← h₂, Slice.tgt_whisker]⟩
        | cons y v =>
          obtain ⟨s, t, hp, e₁, e₂⟩ := ih h₂ (by simp)
          refine ⟨x.src, t, ⟨rfl, ?_⟩, by rw [← h₁, Slice.src_whisker], e₂⟩
          rw [Slice.tgt_whisker] at e₁
          have : x.tgt = s := List.append_cancel_right (List.append_cancel_left e₁)
          exact this ▸ hp
    have ne : ∀ {v v' : Word}, PlainMove v v' → v ≠ [] := fun m e => by
      subst e
      cases m with
      | turaev h => cases h
    rcases m with m | m
    · obtain ⟨s, t, hs, e₁, e₂⟩ := lift hPw (ne m)
      refine ⟨s, t, hs, ?_, e₁, e₂⟩
      cases hw0 : w' with
      | nil =>
        subst hw0
        have : P = Q := hPw'
        rw [e₁, e₂] at this
        exact List.append_cancel_right (List.append_cancel_left this)
      | cons y v =>
        subst hw0
        obtain ⟨s', t', hs', e₁', e₂'⟩ := lift hPw' (by simp)
        rw [e₁] at e₁'
        rw [e₂] at e₂'
        have := List.append_cancel_right (List.append_cancel_left e₁')
        have := List.append_cancel_right (List.append_cancel_left e₂')
        subst_vars
        exact hs'
    · obtain ⟨s, t, hs', e₁, e₂⟩ := lift hPw' (ne m)
      refine ⟨s, t, ?_, hs', e₁, e₂⟩
      cases hw0 : w with
      | nil =>
        subst hw0
        have : P = Q := hPw
        rw [e₁, e₂] at this
        exact List.append_cancel_right (List.append_cancel_left this)
      | cons y v =>
        subst hw0
        obtain ⟨s', t', hs, e₁', e₂'⟩ := lift hPw (by simp)
        rw [e₁] at e₁'
        rw [e₂] at e₂'
        have := List.append_cancel_right (List.append_cancel_left e₁')
        have := List.append_cancel_right (List.append_cancel_left e₂')
        subst_vars
        exact hs
  subst hPe hQe
  have hpush : Pushable s t w := by
    rcases m with m | m
    · exact (pushable_move m hws hws').1
    · exact (pushable_move m hws' hws).2
  obtain ⟨Mb, Mt, hr⟩ := hpush.exists_refines hws l r hEw eEw
  have e : PlainIsotopic (l ++ (s ++ r)) (l ++ (t ++ r)) (w'.map (Slice.whisker · l r))
      (w.map (Slice.whisker · l r)) := by
    rcases m with m | m
    · exact (PlainIsotopic.whisker ⟨hws', hws, (Relation.EqvGen.rel _ _
        ⟨[], [], w, w', [], [], m, by simp, by simp⟩).symm⟩ l r)
    · exact (PlainIsotopic.whisker ⟨hws', hws, Relation.EqvGen.rel _ _
        ⟨[], [], w', w, [], [], m, by simp, by simp⟩⟩ l r)
  obtain ⟨v, pb, ptail⟩ := hr.2.1.split
  have ev := pb.line_eq
  rw [← ev] at pb ptail
  obtain ⟨v', -, pt⟩ := ptail.split
  have ev' := pt.line_eq
  rw [ev'] at pt
  have h₂ := (refines_slices e).replace pb pt
  refine ⟨Ea ++ ((marks Mb ++ (slices (w'.map (Slice.whisker · l r)) ++ marks Mt)) ++ Eb), ?_, ?_⟩
  · simp only [erase_append, erase_marks, erase_slices, eEa, eEb, List.nil_append,
      List.append_assoc]
  · exact (hr.trans h₂).replace hEa hEb

/-- A marked word over a word is refined by one over any isotopic word. -/
theorem exists_refines_of_plainIsotopic {S T : List (TangleEnd Unit)} {w w' : Word}
    (e : PlainIsotopic S T w w') {E : List Item} (hE : IsItemsPath S E T) (eE : erase E = w) :
    ∃ E' : List Item, erase E' = w' ∧ Refines S T E E' := by
  obtain ⟨hw, hw', h⟩ := e
  suffices key : ∀ d d' : SlicedTangle Unit (NoCoupon Unit) S T,
      Relation.EqvGen (Step PlainMove) d d' →
      (∀ E, IsItemsPath S E T → erase E = d.slices →
        ∃ E', erase E' = d'.slices ∧ Refines S T E E') ∧
      (∀ E, IsItemsPath S E T → erase E = d'.slices →
        ∃ E', erase E' = d.slices ∧ Refines S T E E') from (key _ _ h).1 E hE eE
  intro d d' h
  induction h with
  | rel x y hxy =>
    obtain ⟨b, a, v, v', l, r, hm, hx, hy⟩ := hxy
    constructor
    · intro F hF eF
      rw [hy]
      exact exists_refines_of_step (.inl hm) hF (eF.trans hx) (hx ▸ x.isPath) (hy ▸ y.isPath)
    · intro F hF eF
      rw [hx]
      exact exists_refines_of_step (.inr hm) hF (eF.trans hy) (hy ▸ y.isPath) (hx ▸ x.isPath)
  | refl x => exact ⟨fun F hF eF => ⟨F, eF, .refl hF⟩, fun F hF eF => ⟨F, eF, .refl hF⟩⟩
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' =>
    constructor
    · intro F hF eF
      obtain ⟨F', eF', h₁⟩ := ih.1 F hF eF
      obtain ⟨F'', eF'', h₂⟩ := ih'.1 F' h₁.2.1 eF'
      exact ⟨F'', eF'', h₁.trans h₂⟩
    · intro F hF eF
      obtain ⟨F', eF', h₁⟩ := ih'.2 F hF eF
      obtain ⟨F'', eF'', h₂⟩ := ih.2 F' h₁.2.1 eF'
      exact ⟨F'', eF'', h₁.trans h₂⟩

end Canon.SlicedTangle.Marked
