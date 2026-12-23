import Canon.Other.Proofs.Knot.Tangle.NumberedDiagram
import Canon.Other.Proofs.Knot.Tangle.SlicedMove

/-!
# Turaev moves and colourings

Giving the strands of the two sides of a Turaev move new colours gives a Turaev move, so isotopic
diagrams without coupons stay isotopic with new colours.
-/

namespace Canon.SlicedTangle

universe u u' v'

variable {κ : Type u} {κ' : Type u'} {Coupon' : List (TangleEnd κ') → List (TangleEnd κ') → Type v'}

/-- A Turaev move of plain words gives one of coloured words. -/
theorem Move.colourStrands (f : κ → κ') {w w' : List (Slice κ (NoCoupon κ))} (m : Move w w') :
    Move (w.map (Slice.colourStrands (Coupon := Coupon') f)) (w'.map (Slice.colourStrands f)) := by
  cases m with
  | interchange g h k =>
    have e : ∀ g : Generator κ (NoCoupon κ),
        (g.colourStrands f : Generator κ' Coupon').src = g.src.map (Prod.map f _root_.id) ∧
          (g.colourStrands f : Generator κ' Coupon').tgt = g.tgt.map (Prod.map f _root_.id) := by
      intro g
      cases g with
      | coupon box => exact nomatch box
      | _ => simp [Generator.colourStrands, Generator.src, Generator.tgt, TangleEnd.flip]
    simpa [Slice.colourStrands, (e g).1, (e g).2, (e h).1, (e h).2] using
      Move.interchange (g.colourStrands (Coupon := Coupon') f) (h.colourStrands f)
        (k.map (Prod.map f _root_.id))
  | curl a o => exact .curl (Prod.map f _root_.id a) o
  | crossingPair a b o => exact .crossingPair (Prod.map f _root_.id a) (Prod.map f _root_.id b) o
  | triangle a b c =>
    exact .triangle (Prod.map f _root_.id a) (Prod.map f _root_.id b) (Prod.map f _root_.id c)
  | zigzagLeft a => exact .zigzagLeft (Prod.map f _root_.id a)
  | zigzagRight a => exact .zigzagRight (Prod.map f _root_.id a)
  | slideCup x a o => exact .slideCup (Prod.map f _root_.id x) (Prod.map f _root_.id a) o
  | slideCap x a o => exact .slideCap (Prod.map f _root_.id x) (Prod.map f _root_.id a) o

/-- Isotopic diagrams without coupons stay isotopic with new colours. -/
theorem Equivalent.colourStrands (f : κ → κ') {s t : List (TangleEnd κ)}
    {d d' : SlicedTangle κ (NoCoupon κ) s t} (h : d.Equivalent d') :
    (d.colourStrands f : SlicedTangle κ' Coupon' _ _).Equivalent (d'.colourStrands f) := by
  induction h with
  | rel x y hxy =>
    obtain ⟨b, a, w, w', l, r, hm, hx, hy⟩ := hxy
    obtain hm | ⟨_, _, box, _⟩ | ⟨_, _, box, _⟩ := hm
    · exact .rel _ _ ⟨b.map (Slice.colourStrands f), a.map (Slice.colourStrands f),
        w.map (Slice.colourStrands f), w'.map (Slice.colourStrands f),
        l.map (Prod.map f _root_.id), r.map (Prod.map f _root_.id), Or.inl (hm.colourStrands f),
        by simp [SlicedTangle.colourStrands, hx, Slice.colourStrands, Slice.whisker],
        by simp [SlicedTangle.colourStrands, hy, Slice.colourStrands, Slice.whisker]⟩
    · exact nomatch box
    · exact nomatch box
  | refl x => exact .refl _
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans _ _ _ ih'

end Canon.SlicedTangle
