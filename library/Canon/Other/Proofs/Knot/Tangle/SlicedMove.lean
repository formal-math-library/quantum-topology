import Canon.Other.Proofs.Knot.Tangle.Sliced

/-!
# Turaev moves on sliced diagrams

Two sliced diagrams present isotopic framed tangles when they differ by Turaev moves: commuting
distant events, straightening a strand, moving a strand across a minimum or a maximum, the second
and third Reidemeister moves and the framed first move, which carries a curl from one side of its
strand to the other.
-/

namespace Canon

universe u v

namespace SlicedTangle

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {s t u : List (TangleEnd κ)}

open Generator in
/-- The Turaev moves for framed oriented tangles, as pairs of short words of slices.


-/
inductive Move : List (Slice κ Coupon) → List (Slice κ Coupon) → Prop
  /-- Distant events commute. -/
  | interchange (g h : Generator κ Coupon) (m : List (TangleEnd κ)) :
      Move [⟨[], g, m ++ h.src⟩, ⟨g.tgt ++ m, h, []⟩] [⟨g.src ++ m, h, []⟩, ⟨[], g, m ++ h.tgt⟩]
  /-- The framed first move. -/
  | curl (a : TangleEnd κ) (o : Bool) :
      Move [⟨[a], cup a, []⟩, ⟨[], crossing a a o, [a.flip]⟩, ⟨[a], cap a, []⟩]
        [⟨[], cup a.flip, [a]⟩, ⟨[a.flip], crossing a a o, []⟩, ⟨[], cap a.flip, [a]⟩]
  /-- The second move. -/
  | crossingPair (a b : TangleEnd κ) (o : Bool) :
      Move [⟨[], crossing a b o, []⟩, ⟨[], crossing b a !o, []⟩] []
  /-- The third move. -/
  | triangle (a b c : TangleEnd κ) :
      Move
        [⟨[], crossing a b true, [c]⟩, ⟨[b], crossing a c true, []⟩, ⟨[], crossing b c true, [a]⟩]
        [⟨[a], crossing b c true, []⟩, ⟨[], crossing a c true, [b]⟩, ⟨[c], crossing a b true, []⟩]
  /-- Straightening a strand with the maximum on the left. -/
  | zigzagLeft (a : TangleEnd κ) :
      Move [⟨[a], cup a.flip, []⟩, ⟨[], cap a, [a]⟩] []
  /-- Straightening a strand with the maximum on the right. -/
  | zigzagRight (a : TangleEnd κ) :
      Move [⟨[], cup a, [a]⟩, ⟨[a], cap a.flip, []⟩] []
  /-- A strand passes over or under a minimum. -/
  | slideCup (x a : TangleEnd κ) (o : Bool) :
      Move [⟨[x], cup a, []⟩, ⟨[], crossing x a o, [a.flip]⟩, ⟨[a], crossing x a.flip o, []⟩]
        [⟨[], cup a, [x]⟩]
  /-- A strand passes over or under a maximum. -/
  | slideCap (x a : TangleEnd κ) (o : Bool) :
      Move [⟨[], crossing x a o, [a.flip]⟩, ⟨[a], crossing x a.flip o, []⟩, ⟨[], cap a, [x]⟩]
        [⟨[x], cap a, []⟩]

/-- The word that carries the strand `x` from the left of the ends `s` to their right, on top of
all of them when `o` holds and under all of them otherwise. -/
def passRight (x : TangleEnd κ) (o : Bool) : List (TangleEnd κ) → List (Slice κ Coupon)
  | [] => []
  | a :: s => ⟨[], .crossing x a o, s⟩ :: (passRight x o s).map (Slice.whisker · [a] [])

/-- The ends of the same strands seen after a half turn: reversed in order and in direction. -/
def dualEnds (s : List (TangleEnd κ)) : List (TangleEnd κ) := (s.map TangleEnd.flip).reverse

/-- Nested minima, creating the ends `s` followed by their duals. -/
def cupsWord : List (TangleEnd κ) → List (Slice κ Coupon)
  | [] => []
  | a :: s => ⟨[], .cup a, []⟩ :: (cupsWord s).map (Slice.whisker · [a] [a.flip])

/-- Nested maxima, closing up the ends `s` followed by their duals. -/
def capsWord : List (TangleEnd κ) → List (Slice κ Coupon)
  | [] => []
  | a :: s => (capsWord s).map (Slice.whisker · [a] [a.flip]) ++ [⟨[], .cap a, []⟩]

/-- The moves that isotopy needs for coupons: a strand passes over or under a coupon, and a coupon
turned half round to the right is the same as one turned half round to the left. There are none
when there are no coupons. -/
def CouponRule (w w' : List (Slice κ Coupon)) : Prop :=
  (∃ (s t : List (TangleEnd κ)) (box : Coupon s t) (x : TangleEnd κ) (o : Bool),
    w = ⟨[x], .coupon box, []⟩ :: passRight x o t ∧
      w' = passRight x o s ++ [⟨[], .coupon box, [x]⟩]) ∨
  (∃ (s t : List (TangleEnd κ)) (box : Coupon s t),
    w =
      ((cupsWord s).map (Slice.whisker · (dualEnds t) []) ++
        ⟨dualEnds t, .coupon box, dualEnds s⟩ ::
          (capsWord (dualEnds t)).map (Slice.whisker · [] (dualEnds s))) ∧
    w' =
      ((cupsWord (dualEnds s)).map (Slice.whisker · [] (dualEnds t)) ++
        ⟨dualEnds s, .coupon box, dualEnds t⟩ ::
          (capsWord t).map (Slice.whisker · (dualEnds s) [])))

/-- A strand passes over or under a coupon. -/
theorem CouponRule.slide {s t : List (TangleEnd κ)} (box : Coupon s t) (x : TangleEnd κ)
    (o : Bool) :
    CouponRule (⟨[x], .coupon box, []⟩ :: passRight x o t)
      (passRight x o s ++ [⟨[], .coupon box, [x]⟩]) :=
  Or.inl ⟨s, t, box, x, o, rfl, rfl⟩

/-- A coupon turns fully round in the plane. -/
theorem CouponRule.turn {s t : List (TangleEnd κ)} (box : Coupon s t) :
    CouponRule
        ((cupsWord s).map (Slice.whisker · (dualEnds t) []) ++
          ⟨dualEnds t, .coupon box, dualEnds s⟩ ::
            (capsWord (dualEnds t)).map (Slice.whisker · [] (dualEnds s)))
        ((cupsWord (dualEnds s)).map (Slice.whisker · [] (dualEnds t)) ++
          ⟨dualEnds s, .coupon box, dualEnds t⟩ ::
            (capsWord t).map (Slice.whisker · (dualEnds s) [])) :=
  Or.inr ⟨s, t, box, rfl, rfl⟩

/-- The moves that generate isotopy: the Turaev moves and those for coupons. -/
def IsotopyMove (w w' : List (Slice κ Coupon)) : Prop := Move w w' ∨ CouponRule w w'

variable (R : List (Slice κ Coupon) → List (Slice κ Coupon) → Prop)

/-- One diagram becomes the other on replacing, somewhere in the word and with any vertical
strands on both sides, the left word of a related pair by the right one. -/
def Step (d d' : SlicedTangle κ Coupon s t) : Prop :=
  ∃ (before after w w' : List (Slice κ Coupon)) (l r : List (TangleEnd κ)), R w w' ∧
    d.slices = before ++ (w.map (Slice.whisker · l r) ++ after) ∧
    d'.slices = before ++ (w'.map (Slice.whisker · l r) ++ after)

/-- The equivalence of diagrams generated by local replacements from a set of pairs of words. -/
def LocallyEquivalent : SlicedTangle κ Coupon s t → SlicedTangle κ Coupon s t → Prop :=
  Relation.EqvGen (Step R)

/-- Two sliced diagrams are isotopic as framed diagrams: finitely many Turaev moves and coupon
moves, done in either direction, carry one to the other.


-/
def Equivalent (d d' : SlicedTangle κ Coupon s t) : Prop := LocallyEquivalent IsotopyMove d d'

variable {R}

theorem locallyEquivalent_equivalence :
    Equivalence (LocallyEquivalent (s := s) (t := t) R) :=
  Relation.EqvGen.is_equivalence _

theorem LocallyEquivalent.map {s' t' : List (TangleEnd κ)}
    (f : SlicedTangle κ Coupon s t → SlicedTangle κ Coupon s' t')
    (hf : ∀ d d', Step R d d' → Step R (f d) (f d')) {d d' : SlicedTangle κ Coupon s t}
    (h : LocallyEquivalent R d d') : LocallyEquivalent R (f d) (f d') := by
  induction h with
  | rel x y h => exact .rel _ _ (hf x y h)
  | refl x => exact .refl _
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans _ _ _ ih'

theorem Step.comp_left (e : SlicedTangle κ Coupon u s) {d d' : SlicedTangle κ Coupon s t}
    (h : Step R d d') : Step R (e.comp d) (e.comp d') := by
  obtain ⟨b, a, w, w', l, r, hR, hd, hd'⟩ := h
  exact ⟨e.slices ++ b, a, w, w', l, r, hR, by simp [hd], by simp [hd']⟩

theorem Step.comp_right {d d' : SlicedTangle κ Coupon s t} (h : Step R d d')
    (e : SlicedTangle κ Coupon t u) : Step R (d.comp e) (d'.comp e) := by
  obtain ⟨b, a, w, w', l, r, hR, hd, hd'⟩ := h
  exact ⟨b, a ++ e.slices, w, w', l, r, hR, by simp [hd], by simp [hd']⟩

theorem Step.whiskerLeft (m : List (TangleEnd κ)) {d d' : SlicedTangle κ Coupon s t}
    (h : Step R d d') : Step R (d.whiskerLeft m) (d'.whiskerLeft m) := by
  obtain ⟨b, a, w, w', l, r, hR, hd, hd'⟩ := h
  exact ⟨b.map (Slice.whisker · m []), a.map (Slice.whisker · m []), w, w', m ++ l, r, hR,
    by simp [hd, Function.comp_def, Slice.whisker_whisker],
    by simp [hd', Function.comp_def, Slice.whisker_whisker]⟩

theorem Step.whiskerRight {d d' : SlicedTangle κ Coupon s t} (h : Step R d d')
    (m : List (TangleEnd κ)) : Step R (d.whiskerRight m) (d'.whiskerRight m) := by
  obtain ⟨b, a, w, w', l, r, hR, hd, hd'⟩ := h
  exact ⟨b.map (Slice.whisker · [] m), a.map (Slice.whisker · [] m), w, w', l, r ++ m, hR,
    by simp [hd, Function.comp_def, Slice.whisker_whisker],
    by simp [hd', Function.comp_def, Slice.whisker_whisker]⟩

theorem LocallyEquivalent.comp {d d' : SlicedTangle κ Coupon s t}
    {e e' : SlicedTangle κ Coupon t u} (hd : LocallyEquivalent R d d')
    (he : LocallyEquivalent R e e') : LocallyEquivalent R (d.comp e) (d'.comp e') :=
  (hd.map (·.comp e) fun _ _ h => h.comp_right e).trans _ _ _
    (he.map d'.comp fun _ _ h => h.comp_left d')

theorem LocallyEquivalent.whiskerLeft (m : List (TangleEnd κ))
    {d d' : SlicedTangle κ Coupon s t} (h : LocallyEquivalent R d d') :
    LocallyEquivalent R (d.whiskerLeft m) (d'.whiskerLeft m) :=
  h.map (SlicedTangle.whiskerLeft m) fun _ _ h => h.whiskerLeft m

theorem LocallyEquivalent.whiskerRight {d d' : SlicedTangle κ Coupon s t}
    (h : LocallyEquivalent R d d') (m : List (TangleEnd κ)) :
    LocallyEquivalent R (d.whiskerRight m) (d'.whiskerRight m) :=
  h.map (·.whiskerRight m) fun _ _ h => h.whiskerRight m

end SlicedTangle

end Canon
