import Canon.Other.Proofs.Knot.Tangle.NumberedDiagram
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Loose
import Canon.Other.Proofs.Lemmas.Knot.Tangle.MoveColours

/-!
# Lifts of coloured words and connectedness of colours

A word is colour-connected when no finer colouring of it has two colours over one: each colour is
that of one component. The moves of plain isotopy lift along every change of colours, so they keep
this property.
-/

namespace Canon

universe u u' v

namespace SlicedTangle

variable {κ : Type u} {κ' : Type u'}

/-- Colouring commutes with adding vertical strands. -/
theorem Slice.colourStrands_whisker {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
    (f : κ' → κ) (x : Slice κ' (NoCoupon κ')) (l r : List (TangleEnd κ')) :
    ((x.whisker l r).colourStrands f : Slice κ Coupon) =
      (x.colourStrands f).whisker (l.map (Prod.map f _root_.id))
        (r.map (Prod.map f _root_.id)) := by
  simp [Slice.colourStrands, Slice.whisker]

theorem Generator.src_colourStrands {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
    (f : κ' → κ) (g : Generator κ' (NoCoupon κ')) :
    (g.colourStrands f : Generator κ Coupon).src = g.src.map (Prod.map f _root_.id) := by
  cases g with
  | coupon box => exact nomatch box
  | _ => simp [Generator.colourStrands, Generator.src, TangleEnd.flip]

theorem Generator.tgt_colourStrands {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
    (f : κ' → κ) (g : Generator κ' (NoCoupon κ')) :
    (g.colourStrands f : Generator κ Coupon).tgt = g.tgt.map (Prod.map f _root_.id) := by
  cases g with
  | coupon box => exact nomatch box
  | _ => simp [Generator.colourStrands, Generator.tgt, TangleEnd.flip]

/-- A word with new colours. -/
abbrev recolour (f : κ' → κ) (w : List (Slice κ' (NoCoupon κ'))) : List (Slice κ (NoCoupon κ)) :=
  w.map (Slice.colourStrands f)

/-- A word has no finer colouring with two colours over one colour. -/
def ColourConnected (w : List (Slice κ (NoCoupon κ))) : Prop :=
  ∀ ⦃κ₁ : Type u⦄ (f : κ₁ → κ) (v : List (Slice κ₁ (NoCoupon κ₁))),
    IsPath [] v [] → recolour f v = w →
      ∀ x ∈ v, ∀ a ∈ x.tgt, ∀ y ∈ v, ∀ b ∈ y.tgt, f a.1 = f b.1 → a.1 = b.1

variable {f : κ' → κ}

theorem map_flip (f : κ' → κ) (a : TangleEnd κ') :
    Prod.map f _root_.id a.flip = TangleEnd.flip (Prod.map f _root_.id a) := rfl

theorem flip_injective {a b : TangleEnd κ} (h : a.flip = b.flip) : a = b := by
  rw [← TangleEnd.flip_flip a, h, TangleEnd.flip_flip]

theorem exists_of_colourStrands_eq_crossing {x : Slice κ' (NoCoupon κ')}
    {l r : List (TangleEnd κ)} {a b : TangleEnd κ} {o : Bool}
    (h : (x.colourStrands f : Slice κ (NoCoupon κ)) = ⟨l, .crossing a b o, r⟩) :
    ∃ l' a' b' r', x = ⟨l', .crossing a' b' o, r'⟩ ∧ l'.map (Prod.map f _root_.id) = l ∧
      Prod.map f _root_.id a' = a ∧ Prod.map f _root_.id b' = b ∧
        r'.map (Prod.map f _root_.id) = r := by
  obtain ⟨l', g, r'⟩ := x
  simp only [Slice.colourStrands, Slice.mk.injEq] at h
  cases g with
  | coupon box => exact nomatch box
  | crossing a' b' o' =>
    simp only [Generator.colourStrands, Generator.crossing.injEq] at h
    obtain ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl⟩ := h
    exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl⟩
  | cup a' | cap a' => simp [Generator.colourStrands] at h

theorem exists_of_colourStrands_eq_cup {x : Slice κ' (NoCoupon κ')}
    {l r : List (TangleEnd κ)} {a : TangleEnd κ}
    (h : (x.colourStrands f : Slice κ (NoCoupon κ)) = ⟨l, .cup a, r⟩) :
    ∃ l' a' r', x = ⟨l', .cup a', r'⟩ ∧ l'.map (Prod.map f _root_.id) = l ∧
      Prod.map f _root_.id a' = a ∧ r'.map (Prod.map f _root_.id) = r := by
  obtain ⟨l', g, r'⟩ := x
  simp only [Slice.colourStrands, Slice.mk.injEq] at h
  cases g with
  | coupon box => exact nomatch box
  | cup a' =>
    simp only [Generator.colourStrands, Generator.cup.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨_, _, _, rfl, rfl, rfl, rfl⟩
  | crossing a' b' o' | cap a' => simp [Generator.colourStrands] at h

theorem exists_of_colourStrands_eq_cap {x : Slice κ' (NoCoupon κ')}
    {l r : List (TangleEnd κ)} {a : TangleEnd κ}
    (h : (x.colourStrands f : Slice κ (NoCoupon κ)) = ⟨l, .cap a, r⟩) :
    ∃ l' a' r', x = ⟨l', .cap a', r'⟩ ∧ l'.map (Prod.map f _root_.id) = l ∧
      Prod.map f _root_.id a' = a ∧ r'.map (Prod.map f _root_.id) = r := by
  obtain ⟨l', g, r'⟩ := x
  simp only [Slice.colourStrands, Slice.mk.injEq] at h
  cases g with
  | coupon box => exact nomatch box
  | cap a' =>
    simp only [Generator.colourStrands, Generator.cap.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨_, _, _, rfl, rfl, rfl, rfl⟩
  | crossing a' b' o' | cup a' => simp [Generator.colourStrands] at h

/-- Two distant events of a lift commute. -/
theorem exists_lift_interchange {g h : Generator κ (NoCoupon κ)} {m : List (TangleEnd κ)}
    {s₁ t₁ : List (TangleEnd κ')} {v : List (Slice κ' (NoCoupon κ'))} (hv : IsPath s₁ v t₁) :
    (recolour f v = [⟨[], g, m ++ h.src⟩, ⟨g.tgt ++ m, h, []⟩] →
      ∃ v', recolour f v' = [⟨g.src ++ m, h, []⟩, ⟨[], g, m ++ h.tgt⟩] ∧ IsPath s₁ v' t₁ ∧
        PlainMove v v') ∧
    (recolour f v = [⟨g.src ++ m, h, []⟩, ⟨[], g, m ++ h.tgt⟩] →
      ∃ v', recolour f v' = [⟨[], g, m ++ h.src⟩, ⟨g.tgt ++ m, h, []⟩] ∧ IsPath s₁ v' t₁ ∧
        PlainMove v' v) := by
  constructor <;> intro e
  · obtain ⟨x, xs, rfl, hx, e'⟩ := List.map_eq_cons_iff.1 e
    obtain ⟨y, ys, rfl, hy, e''⟩ := List.map_eq_cons_iff.1 e'
    obtain rfl := List.map_eq_nil_iff.1 e''
    obtain ⟨l₁, g₁, r₁⟩ := x
    obtain ⟨l₂, h₁, r₂⟩ := y
    simp only [Slice.colourStrands, Slice.mk.injEq, List.map_eq_nil_iff] at hx hy
    obtain ⟨rfl, rfl, hr₁⟩ := hx
    obtain ⟨hl₂, rfl, rfl⟩ := hy
    obtain ⟨hs, hm, ht⟩ := hv
    simp only [Slice.src, Slice.tgt, List.nil_append, List.append_nil] at hs hm ht
    rw [Generator.tgt_colourStrands] at hl₂
    obtain ⟨A, m₁, rfl, hA, rfl⟩ := List.map_eq_append_iff.1 hl₂
    rw [List.append_assoc] at hm
    obtain ⟨rfl, rfl⟩ := List.append_inj hm (by simpa using congrArg List.length hA)
    refine ⟨[⟨g₁.src ++ m₁, h₁, []⟩, ⟨[], g₁, m₁ ++ h₁.tgt⟩], ?_, ?_,
      .turaev (.interchange g₁ h₁ m₁)⟩
    · simp [recolour, Slice.colourStrands, Generator.src_colourStrands,
        Generator.tgt_colourStrands]
    · subst hs ht
      simp [IsPath, Slice.src, Slice.tgt]
  · obtain ⟨y, xs, rfl, hy, e'⟩ := List.map_eq_cons_iff.1 e
    obtain ⟨x, ys, rfl, hx, e''⟩ := List.map_eq_cons_iff.1 e'
    obtain rfl := List.map_eq_nil_iff.1 e''
    obtain ⟨l₁, g₁, r₁⟩ := x
    obtain ⟨l₂, h₁, r₂⟩ := y
    simp only [Slice.colourStrands, Slice.mk.injEq, List.map_eq_nil_iff] at hx hy
    obtain ⟨rfl, rfl, hr₁⟩ := hx
    obtain ⟨hl₂, rfl, rfl⟩ := hy
    obtain ⟨hs, hm, ht⟩ := hv
    simp only [Slice.src, Slice.tgt, List.nil_append, List.append_nil] at hs hm ht
    rw [Generator.src_colourStrands] at hl₂
    obtain ⟨A, m₁, rfl, hA, rfl⟩ := List.map_eq_append_iff.1 hl₂
    rw [List.append_assoc] at hm
    obtain ⟨rfl, rfl⟩ := List.append_inj hm.symm (by simpa using congrArg List.length hA)
    refine ⟨[⟨[], g₁, m₁ ++ h₁.src⟩, ⟨g₁.tgt ++ m₁, h₁, []⟩], ?_, ?_,
      .turaev (.interchange g₁ h₁ m₁)⟩
    · simp [recolour, Slice.colourStrands, Generator.src_colourStrands,
        Generator.tgt_colourStrands]
    · subst hs ht
      simp [IsPath, Slice.src, Slice.tgt]

/-- Either word of a move of plain isotopy, lifted along a change of colours, is carried to a lift
of the other one by a move. -/
theorem exists_lift_plainMove {w w' : List (Slice κ (NoCoupon κ))} (m : PlainMove w w')
    {s t : List (TangleEnd κ)} (hw : IsPath s w t) (hw' : IsPath s w' t)
    {s₁ t₁ : List (TangleEnd κ')} {v : List (Slice κ' (NoCoupon κ'))}
    (hs : s₁.map (Prod.map f _root_.id) = s) (hv : IsPath s₁ v t₁) :
    (recolour f v = w → ∃ v', recolour f v' = w' ∧ IsPath s₁ v' t₁ ∧ PlainMove v v') ∧
      (recolour f v = w' → ∃ v', recolour f v' = w ∧ IsPath s₁ v' t₁ ∧ PlainMove v' v) := by
  have nil : ∀ {w : List (Slice κ (NoCoupon κ))}, recolour f v = [] → v = [] ∧ s₁ = t₁ :=
    fun e => by
      obtain rfl := List.map_eq_nil_iff.1 e
      exact ⟨rfl, hv⟩
  cases m with
  | uncurl a o =>
    constructor <;> intro e
    · obtain ⟨x, e₁, rfl, hx, e₁'⟩ := List.map_eq_cons_iff.1 e
      obtain ⟨y, e₂, rfl, hy, e₂'⟩ := List.map_eq_cons_iff.1 e₁'
      obtain ⟨z, e₃, rfl, hz, e₃'⟩ := List.map_eq_cons_iff.1 e₂'
      obtain rfl := List.map_eq_nil_iff.1 e₃'
      obtain ⟨l, a₁, r, rfl, hl, ha, hr⟩ := exists_of_colourStrands_eq_cup hx
      obtain ⟨l', a₂, b₂, r', rfl, hl', -, -, hr'⟩ := exists_of_colourStrands_eq_crossing hy
      obtain ⟨l'', a₃, r'', rfl, hl'', -, hr''⟩ := exists_of_colourStrands_eq_cap hz
      simp only [List.map_eq_singleton_iff, List.map_eq_nil_iff] at hl hr hl' hr' hl'' hr''
      obtain ⟨c, rfl, -⟩ := hl
      obtain ⟨d, rfl, -⟩ := hr'
      obtain ⟨e₀, rfl, -⟩ := hl''
      subst hr hl' hr''
      simp only [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, List.nil_append,
        List.cons_append, List.append_nil, List.cons.injEq, and_true] at hv
      obtain ⟨rfl, hv, hv', rfl⟩ := hv
      obtain ⟨rfl, rfl, rfl⟩ := hv
      obtain ⟨rfl, rfl, h⟩ := hv'
      obtain rfl := flip_injective h
      exact ⟨[], rfl, rfl, .uncurl _ _⟩
    · obtain ⟨rfl, rfl⟩ := nil (w := []) e
      obtain rfl : s = [a] := hw.1.symm.trans (by simp [Slice.src, Generator.src])
      obtain ⟨a₁, rfl, rfl⟩ := List.map_eq_singleton_iff.1 hs
      refine ⟨_, ?_, ?_, .uncurl a₁ o⟩
      · simp [recolour, Slice.colourStrands, Generator.colourStrands, map_flip]
      · simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  | turaev m =>
    cases m with
    | interchange g h k => exact exists_lift_interchange hv
    | curl a o =>
      constructor <;> intro e
      · obtain ⟨x, e₁, rfl, hx, e₁'⟩ := List.map_eq_cons_iff.1 e
        obtain ⟨y, e₂, rfl, hy, e₂'⟩ := List.map_eq_cons_iff.1 e₁'
        obtain ⟨z, e₃, rfl, hz, e₃'⟩ := List.map_eq_cons_iff.1 e₂'
        obtain rfl := List.map_eq_nil_iff.1 e₃'
        obtain ⟨l, a₁, r, rfl, hl, ha, hr⟩ := exists_of_colourStrands_eq_cup hx
        obtain ⟨l', a₂, b₂, r', rfl, hl', -, -, hr'⟩ := exists_of_colourStrands_eq_crossing hy
        obtain ⟨l'', a₃, r'', rfl, hl'', -, hr''⟩ := exists_of_colourStrands_eq_cap hz
        simp only [List.map_eq_singleton_iff, List.map_eq_nil_iff] at hl hr hl' hr' hl'' hr''
        obtain ⟨c, rfl, -⟩ := hl
        obtain ⟨d, rfl, -⟩ := hr'
        obtain ⟨e₀, rfl, -⟩ := hl''
        subst hr hl' hr''
        simp only [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, List.nil_append,
          List.cons_append, List.append_nil, List.cons.injEq, and_true] at hv
        obtain ⟨rfl, hv, hv', rfl⟩ := hv
        obtain ⟨rfl, rfl, rfl⟩ := hv
        obtain ⟨rfl, rfl, h⟩ := hv'
        obtain rfl := flip_injective h
        refine ⟨_, ?_, ?_, .turaev (.curl _ _)⟩
        · simp [recolour, Slice.colourStrands, Generator.colourStrands, map_flip, ha]
        · simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
      · obtain ⟨x, e₁, rfl, hx, e₁'⟩ := List.map_eq_cons_iff.1 e
        obtain ⟨y, e₂, rfl, hy, e₂'⟩ := List.map_eq_cons_iff.1 e₁'
        obtain ⟨z, e₃, rfl, hz, e₃'⟩ := List.map_eq_cons_iff.1 e₂'
        obtain rfl := List.map_eq_nil_iff.1 e₃'
        obtain ⟨l, a₁, r, rfl, hl, ha, hr⟩ := exists_of_colourStrands_eq_cup hx
        obtain ⟨l', a₂, b₂, r', rfl, hl', -, hb, hr'⟩ := exists_of_colourStrands_eq_crossing hy
        obtain ⟨l'', a₃, r'', rfl, hl'', -, hr''⟩ := exists_of_colourStrands_eq_cap hz
        simp only [List.map_eq_singleton_iff, List.map_eq_nil_iff] at hl hr hl' hr' hl'' hr''
        obtain ⟨c, rfl, -⟩ := hr
        obtain ⟨d, rfl, -⟩ := hl'
        obtain ⟨e₀, rfl, -⟩ := hr''
        subst hl hr' hl''
        simp only [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, List.nil_append,
          List.cons_append, List.append_nil, List.cons.injEq, and_true] at hv
        obtain ⟨rfl, hv, hv', rfl⟩ := hv
        obtain ⟨b₁, rfl⟩ : ∃ b₁, a₁ = TangleEnd.flip b₁ :=
          ⟨a₁.flip, (TangleEnd.flip_flip a₁).symm⟩
        simp only [TangleEnd.flip_flip] at hv
        obtain ⟨rfl, rfl, rfl⟩ := hv
        obtain ⟨rfl, h, rfl⟩ := hv'
        rw [TangleEnd.flip_flip] at h
        subst h
        refine ⟨_, ?_, ?_, .turaev (.curl _ _)⟩
        · simp [recolour, Slice.colourStrands, Generator.colourStrands, map_flip, hb]
        · simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
    | crossingPair a b o =>
      constructor <;> intro e
      · obtain ⟨x, e₁, rfl, hx, e₁'⟩ := List.map_eq_cons_iff.1 e
        obtain ⟨y, e₂, rfl, hy, e₂'⟩ := List.map_eq_cons_iff.1 e₁'
        obtain rfl := List.map_eq_nil_iff.1 e₂'
        obtain ⟨l, a₁, b₁, r, rfl, hl, -, -, hr⟩ := exists_of_colourStrands_eq_crossing hx
        obtain ⟨l', a₂, b₂, r', rfl, hl', -, -, hr'⟩ := exists_of_colourStrands_eq_crossing hy
        simp only [List.map_eq_nil_iff] at hl hr hl' hr'
        subst hl hr hl' hr'
        simp only [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, List.nil_append,
          List.append_nil, List.cons.injEq, and_true] at hv
        obtain ⟨rfl, ⟨rfl, rfl⟩, rfl⟩ := hv
        exact ⟨[], rfl, rfl, .turaev (.crossingPair _ _ _)⟩
      · obtain ⟨rfl, rfl⟩ := nil (w := []) e
        obtain rfl : s = [a, b] := hw.1.symm.trans (by simp [Slice.src, Generator.src])
        obtain ⟨a₁, s', rfl, rfl, hs'⟩ := List.map_eq_cons_iff.1 hs
        obtain ⟨b₁, rfl, rfl⟩ := List.map_eq_singleton_iff.1 hs'
        refine ⟨_, ?_, ?_, .turaev (.crossingPair a₁ b₁ o)⟩
        · simp [recolour, Slice.colourStrands, Generator.colourStrands]
        · simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
    | triangle a b c =>
      constructor <;> intro e
      · obtain ⟨x, e₁, rfl, hx, e₁'⟩ := List.map_eq_cons_iff.1 e
        obtain ⟨y, e₂, rfl, hy, e₂'⟩ := List.map_eq_cons_iff.1 e₁'
        obtain ⟨z, e₃, rfl, hz, e₃'⟩ := List.map_eq_cons_iff.1 e₂'
        obtain rfl := List.map_eq_nil_iff.1 e₃'
        obtain ⟨l, a₁, b₁, r, rfl, hl, ha, hb, hr⟩ := exists_of_colourStrands_eq_crossing hx
        obtain ⟨l', a₂, c₂, r', rfl, hl', -, hc, hr'⟩ := exists_of_colourStrands_eq_crossing hy
        obtain ⟨l'', b₃, c₃, r'', rfl, hl'', -, -, hr''⟩ := exists_of_colourStrands_eq_crossing hz
        simp only [List.map_eq_singleton_iff, List.map_eq_nil_iff] at hl hr hl' hr' hl'' hr''
        obtain ⟨p, rfl, -⟩ := hr
        obtain ⟨q, rfl, -⟩ := hl'
        obtain ⟨q', rfl, -⟩ := hr''
        subst hl hr' hl''
        simp only [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, List.nil_append,
          List.cons_append, List.append_nil, List.cons.injEq, and_true] at hv
        obtain ⟨rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl⟩ := hv
        refine ⟨_, ?_, ?_, .turaev (.triangle _ _ _)⟩
        · simp [recolour, Slice.colourStrands, Generator.colourStrands, ha, hb, hc]
        · simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
      · obtain ⟨x, e₁, rfl, hx, e₁'⟩ := List.map_eq_cons_iff.1 e
        obtain ⟨y, e₂, rfl, hy, e₂'⟩ := List.map_eq_cons_iff.1 e₁'
        obtain ⟨z, e₃, rfl, hz, e₃'⟩ := List.map_eq_cons_iff.1 e₂'
        obtain rfl := List.map_eq_nil_iff.1 e₃'
        obtain ⟨l, b₁, c₁, r, rfl, hl, hb, hc, hr⟩ := exists_of_colourStrands_eq_crossing hx
        obtain ⟨l', a₂, c₂, r', rfl, hl', ha, -, hr'⟩ := exists_of_colourStrands_eq_crossing hy
        obtain ⟨l'', a₃, b₃, r'', rfl, hl'', -, -, hr''⟩ := exists_of_colourStrands_eq_crossing hz
        simp only [List.map_eq_singleton_iff, List.map_eq_nil_iff] at hl hr hl' hr' hl'' hr''
        obtain ⟨p, rfl, -⟩ := hl
        obtain ⟨q, rfl, -⟩ := hr'
        obtain ⟨q', rfl, -⟩ := hl''
        subst hr hl' hr''
        simp only [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, List.nil_append,
          List.cons_append, List.append_nil, List.cons.injEq, and_true] at hv
        obtain ⟨rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl⟩ := hv
        refine ⟨_, ?_, ?_, .turaev (.triangle _ _ _)⟩
        · simp [recolour, Slice.colourStrands, Generator.colourStrands, ha, hb, hc]
        · simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
    | zigzagLeft a =>
      constructor <;> intro e
      · obtain ⟨x, e₁, rfl, hx, e₁'⟩ := List.map_eq_cons_iff.1 e
        obtain ⟨y, e₂, rfl, hy, e₂'⟩ := List.map_eq_cons_iff.1 e₁'
        obtain rfl := List.map_eq_nil_iff.1 e₂'
        obtain ⟨l, a₁, r, rfl, hl, -, hr⟩ := exists_of_colourStrands_eq_cup hx
        obtain ⟨l', a₂, r', rfl, hl', -, hr'⟩ := exists_of_colourStrands_eq_cap hy
        simp only [List.map_eq_singleton_iff, List.map_eq_nil_iff] at hl hr hl' hr'
        obtain ⟨p, rfl, -⟩ := hl
        obtain ⟨q, rfl, -⟩ := hr'
        subst hr hl'
        simp only [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, List.nil_append,
          List.cons_append, List.append_nil, List.cons.injEq, and_true] at hv
        obtain ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl⟩ := hv
        simp only [TangleEnd.flip_flip]
        exact ⟨[], rfl, rfl, .turaev (.zigzagLeft _)⟩
      · obtain ⟨rfl, rfl⟩ := nil (w := []) e
        obtain rfl : s = [a] := hw.1.symm.trans (by simp [Slice.src, Generator.src])
        obtain ⟨a₁, rfl, rfl⟩ := List.map_eq_singleton_iff.1 hs
        refine ⟨_, ?_, ?_, .turaev (.zigzagLeft a₁)⟩
        · simp [recolour, Slice.colourStrands, Generator.colourStrands, map_flip]
        · simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
    | zigzagRight a =>
      constructor <;> intro e
      · obtain ⟨x, e₁, rfl, hx, e₁'⟩ := List.map_eq_cons_iff.1 e
        obtain ⟨y, e₂, rfl, hy, e₂'⟩ := List.map_eq_cons_iff.1 e₁'
        obtain rfl := List.map_eq_nil_iff.1 e₂'
        obtain ⟨l, a₁, r, rfl, hl, -, hr⟩ := exists_of_colourStrands_eq_cup hx
        obtain ⟨l', a₂, r', rfl, hl', -, hr'⟩ := exists_of_colourStrands_eq_cap hy
        simp only [List.map_eq_singleton_iff, List.map_eq_nil_iff] at hl hr hl' hr'
        obtain ⟨p, rfl, -⟩ := hr
        obtain ⟨q, rfl, -⟩ := hl'
        subst hl hr'
        simp only [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, List.nil_append,
          List.cons_append, List.append_nil, List.cons.injEq, and_true] at hv
        obtain ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl⟩ := hv
        simp only [TangleEnd.flip_flip]
        exact ⟨[], rfl, by simp [IsPath], .turaev (.zigzagRight _)⟩
      · obtain ⟨rfl, rfl⟩ := nil (w := []) e
        obtain rfl : s = [a] := hw.1.symm.trans (by simp [Slice.src, Generator.src])
        obtain ⟨a₁, rfl, rfl⟩ := List.map_eq_singleton_iff.1 hs
        refine ⟨_, ?_, ?_, .turaev (.zigzagRight a₁)⟩
        · simp [recolour, Slice.colourStrands, Generator.colourStrands, map_flip]
        · simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
    | slideCup x a o =>
      constructor <;> intro e
      · obtain ⟨p, e₁, rfl, hp, e₁'⟩ := List.map_eq_cons_iff.1 e
        obtain ⟨q, e₂, rfl, hq, e₂'⟩ := List.map_eq_cons_iff.1 e₁'
        obtain ⟨z, e₃, rfl, hz, e₃'⟩ := List.map_eq_cons_iff.1 e₂'
        obtain rfl := List.map_eq_nil_iff.1 e₃'
        obtain ⟨l, a₁, r, rfl, hl, ha, hr⟩ := exists_of_colourStrands_eq_cup hp
        obtain ⟨l', x₂, a₂, r', rfl, hl', hx, -, hr'⟩ := exists_of_colourStrands_eq_crossing hq
        obtain ⟨l'', x₃, a₃, r'', rfl, hl'', -, -, hr''⟩ := exists_of_colourStrands_eq_crossing hz
        simp only [List.map_eq_singleton_iff, List.map_eq_nil_iff] at hl hr hl' hr' hl'' hr''
        obtain ⟨c, rfl, -⟩ := hl
        obtain ⟨d, rfl, -⟩ := hr'
        obtain ⟨e₀, rfl, -⟩ := hl''
        subst hr hl' hr''
        simp only [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, List.nil_append,
          List.cons_append, List.append_nil, List.cons.injEq, and_true] at hv
        obtain ⟨rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl⟩ := hv
        refine ⟨_, ?_, ?_, .turaev (.slideCup _ _ _)⟩
        · simp [recolour, Slice.colourStrands, Generator.colourStrands, ha, hx]
        · simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
      · obtain ⟨p, e₁, rfl, hp, e₁'⟩ := List.map_eq_cons_iff.1 e
        obtain rfl := List.map_eq_nil_iff.1 e₁'
        obtain ⟨l, a₁, r, rfl, hl, ha, hr⟩ := exists_of_colourStrands_eq_cup hp
        simp only [List.map_eq_singleton_iff, List.map_eq_nil_iff] at hl hr
        obtain ⟨c, rfl, hc⟩ := hr
        subst hl
        simp only [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, List.nil_append,
          List.cons_append] at hv
        obtain ⟨rfl, rfl⟩ := hv
        refine ⟨_, ?_, ?_, .turaev (.slideCup c a₁ o)⟩
        · simp [recolour, Slice.colourStrands, Generator.colourStrands, map_flip, ha, hc]
        · simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
    | slideCap x a o =>
      constructor <;> intro e
      · obtain ⟨p, e₁, rfl, hp, e₁'⟩ := List.map_eq_cons_iff.1 e
        obtain ⟨q, e₂, rfl, hq, e₂'⟩ := List.map_eq_cons_iff.1 e₁'
        obtain ⟨z, e₃, rfl, hz, e₃'⟩ := List.map_eq_cons_iff.1 e₂'
        obtain rfl := List.map_eq_nil_iff.1 e₃'
        obtain ⟨l, x₁, a₁, r, rfl, hl, hx, ha, hr⟩ := exists_of_colourStrands_eq_crossing hp
        obtain ⟨l', x₂, a₂, r', rfl, hl', -, -, hr'⟩ := exists_of_colourStrands_eq_crossing hq
        obtain ⟨l'', a₃, r'', rfl, hl'', -, hr''⟩ := exists_of_colourStrands_eq_cap hz
        simp only [List.map_eq_singleton_iff, List.map_eq_nil_iff] at hl hr hl' hr' hl'' hr''
        obtain ⟨c, rfl, -⟩ := hr
        obtain ⟨d, rfl, -⟩ := hl'
        obtain ⟨e₀, rfl, -⟩ := hr''
        subst hl hr' hl''
        simp only [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, List.nil_append,
          List.cons_append, List.append_nil, List.cons.injEq, and_true] at hv
        obtain ⟨rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl⟩ := hv
        refine ⟨_, ?_, ?_, .turaev (.slideCap _ _ _)⟩
        · simp [recolour, Slice.colourStrands, Generator.colourStrands, ha, hx]
        · simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
      · obtain ⟨p, e₁, rfl, hp, e₁'⟩ := List.map_eq_cons_iff.1 e
        obtain rfl := List.map_eq_nil_iff.1 e₁'
        obtain ⟨l, a₁, r, rfl, hl, ha, hr⟩ := exists_of_colourStrands_eq_cap hp
        simp only [List.map_eq_singleton_iff, List.map_eq_nil_iff] at hl hr
        obtain ⟨c, rfl, hc⟩ := hl
        subst hr
        simp only [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, List.nil_append,
          List.cons_append, List.append_nil] at hv
        obtain ⟨rfl, rfl⟩ := hv
        refine ⟨_, ?_, ?_, .turaev (.slideCap c a₁ o)⟩
        · simp [recolour, Slice.colourStrands, Generator.colourStrands, map_flip, ha, hc]
        · simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]

/-- In a move of plain isotopy every strand has the colour of an end of the two boundary lines. -/
theorem coloursFrom_of_plainMove {w w' : List (Slice κ (NoCoupon κ))} (m : PlainMove w w')
    {s t : List (TangleEnd κ)} (h : IsPath s w t) : ColoursFrom s t (w ++ w') := by
  cases m with
  | turaev m => exact coloursFrom_of_move m h
  | uncurl a o =>
    obtain ⟨rfl, -, -, rfl⟩ := h
    intro x hx b hb
    simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;>
      simp [Slice.tgt, Slice.src, Generator.src, Generator.tgt, TangleEnd.flip] at hb ⊢
    · rcases hb with rfl | rfl <;> rfl
    · rcases hb with rfl | rfl <;> rfl
    · rw [hb]

/-- A path of a word with vertical strands on both sides is a path of the word with vertical
strands on both sides. -/
theorem exists_isPath_of_map_whisker : ∀ {v : List (Slice κ (NoCoupon κ))}, v ≠ [] →
    ∀ {l r S T : List (TangleEnd κ)}, IsPath S (v.map (Slice.whisker · l r)) T →
      ∃ s t, IsPath s v t ∧ S = l ++ (s ++ r) ∧ T = l ++ (t ++ r)
  | [], h, _, _, _, _, _ => absurd rfl h
  | [x], _, l, r, S, T, h =>
    ⟨x.src, x.tgt, ⟨rfl, rfl⟩, by rw [← h.1, Slice.src_whisker],
      (show (x.whisker l r).tgt = T from h.2).symm.trans (Slice.tgt_whisker x l r)⟩
  | x :: y :: v, _, l, r, S, T, h => by
    obtain ⟨s, t, hp, hs, hT⟩ := exists_isPath_of_map_whisker (List.cons_ne_nil y v) h.2
    rw [Slice.tgt_whisker] at hs
    obtain rfl : x.tgt = s := List.append_cancel_right (List.append_cancel_left hs)
    exact ⟨x.src, t, ⟨rfl, hp⟩, by rw [← h.1, Slice.src_whisker], hT⟩

/-- The two words of a move in a diagram run between the same lines. -/
theorem plainMove_window {v v' : List (Slice κ (NoCoupon κ))} (m : PlainMove v v')
    {l r S T T' : List (TangleEnd κ)} (h : IsPath S (v.map (Slice.whisker · l r)) T)
    (h' : IsPath S (v'.map (Slice.whisker · l r)) T') :
    ∃ s t, IsPath s v t ∧ IsPath s v' t ∧ S = l ++ (s ++ r) ∧ T = l ++ (t ++ r) := by
  have hv : v ≠ [] := by
    rcases m with ⟨m⟩ | _
    · cases m <;> simp
    · simp
  obtain ⟨s, t, hp, rfl, rfl⟩ := exists_isPath_of_map_whisker hv h
  refine ⟨s, t, hp, ?_, rfl, rfl⟩
  by_cases hv' : v' = []
  · subst hv'
    rcases m with ⟨m⟩ | _
    · cases m
      case crossingPair | zigzagLeft | zigzagRight =>
        simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt] at hp ⊢
        simp [← hp.1, ← hp.2]
    · simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt] at hp ⊢
      simp [← hp.1, ← hp.2]
  · obtain ⟨s', t', hp', hs', -⟩ := exists_isPath_of_map_whisker hv' h'
    obtain rfl : s = s' := List.append_cancel_right (List.append_cancel_left hs')
    refine (show t' = t from ?_) ▸ hp'
    -- both words of a move lead to the same line
    rcases m with ⟨m⟩ | _
    · cases m
      case interchange g h k =>
        obtain ⟨-, -, rfl⟩ := hp
        obtain ⟨-, -, rfl⟩ := hp'
        simp [Slice.tgt]
      all_goals
        first
          | exact absurd rfl hv'
          | (simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt] at hp hp'
             exact hp'.2.symm.trans hp.2)
    · exact absurd rfl hv'

/-- A lift of a word with vertical strands on both sides is a lift of the word with vertical
strands on both sides. -/
theorem exists_lift_whisker : ∀ {w : List (Slice κ (NoCoupon κ))} {s t : List (TangleEnd κ)},
    IsPath s w t → ∀ (l r : List (TangleEnd κ)) {v : List (Slice κ' (NoCoupon κ'))}
      {S T : List (TangleEnd κ')}, IsPath S v T → recolour f v = w.map (Slice.whisker · l r) →
      ∀ {l₁ s₁ r₁ : List (TangleEnd κ')}, S = l₁ ++ (s₁ ++ r₁) →
        l₁.map (Prod.map f _root_.id) = l → s₁.map (Prod.map f _root_.id) = s →
        r₁.map (Prod.map f _root_.id) = r →
        ∃ v' t₁, IsPath s₁ v' t₁ ∧ recolour f v' = w ∧ v = v'.map (Slice.whisker · l₁ r₁) ∧
          T = l₁ ++ (t₁ ++ r₁)
  | [], s, t, h, l, r, v, S, T, hv, e, l₁, s₁, r₁, hS, _, _, _ => by
    obtain rfl := List.map_eq_nil_iff.1 e
    exact ⟨[], s₁, rfl, rfl, rfl, (show S = T from hv).symm.trans hS⟩
  | ⟨xl, g, xr⟩ :: w, s, t, h, l, r, v, S, T, hv, e, l₁, s₁, r₁, hS, hl, hs, hr => by
    obtain ⟨⟨L, g₁, R⟩, v, rfl, hx, e'⟩ := List.map_eq_cons_iff.1 e
    simp only [Slice.colourStrands, Slice.whisker, Slice.mk.injEq] at hx
    obtain ⟨hL, rfl, hR⟩ := hx
    obtain ⟨hsrc, hv⟩ := hv
    obtain ⟨hws, hw⟩ := h
    obtain ⟨La, L', rfl, hLa, rfl⟩ := List.map_eq_append_iff.1 hL
    obtain ⟨R', Ra, rfl, rfl, hRa⟩ := List.map_eq_append_iff.1 hR
    simp only [Slice.src, hS, List.append_assoc] at hsrc
    obtain ⟨rfl, h'⟩ := List.append_inj hsrc (by
      simpa using congrArg List.length (hLa.trans hl.symm))
    simp only [← List.append_assoc] at h'
    obtain ⟨rfl, rfl⟩ := List.append_inj' h' (by
      simpa using congrArg List.length (hRa.trans hr.symm))
    obtain ⟨v', t₁, hp, hv', rfl, hT⟩ := exists_lift_whisker hw l r hv e'
      (l₁ := La) (s₁ := L' ++ (g₁.tgt ++ R')) (r₁ := Ra) (by simp [Slice.tgt]) hl
      (by simp [Slice.tgt, Generator.tgt_colourStrands]) hr
    refine ⟨⟨L', g₁, R'⟩ :: v', t₁, ⟨by simp [Slice.src], hp⟩, ?_, ?_, hT⟩
    · simp [recolour, Slice.colourStrands, ← hv']
    · simp [Slice.whisker]

end SlicedTangle

end Canon
