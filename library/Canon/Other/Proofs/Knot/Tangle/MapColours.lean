import Canon.Other.Proofs.Knot.Tangle.Sliced

/-!
# Changing the colours of sliced diagrams

A map of colours, with a compatible map of coupons, turns a sliced diagram into one with the new
colours and coupons, of the same shape.
-/

namespace Canon.SlicedTangle

universe u u' v v'

variable {κ : Type u} {κ' : Type u'} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {Coupon' : List (TangleEnd κ') → List (TangleEnd κ') → Type v'} (f : κ → κ')
  (g : ∀ {s t : List (TangleEnd κ)}, Coupon s t →
    Coupon' (s.map (Prod.map f _root_.id)) (t.map (Prod.map f _root_.id)))

/-- An elementary tangle with new colours and coupons. -/
def Generator.mapColours : Generator κ Coupon → Generator κ' Coupon'
  | .crossing a b o => .crossing (Prod.map f _root_.id a) (Prod.map f _root_.id b) o
  | .cup a => .cup (Prod.map f _root_.id a)
  | .cap a => .cap (Prod.map f _root_.id a)
  | .coupon box => .coupon (g box)

/-- A slice with new colours and coupons. -/
def Slice.mapColours (x : Slice κ Coupon) : Slice κ' Coupon' :=
  ⟨x.left.map (Prod.map f _root_.id), x.gen.mapColours f g, x.right.map (Prod.map f _root_.id)⟩

theorem Slice.src_mapColours (x : Slice κ Coupon) :
    (x.mapColours f g).src = x.src.map (Prod.map f _root_.id) := by
  obtain ⟨l, c, r⟩ := x
  cases c <;>
    simp [Slice.mapColours, Slice.src, Generator.mapColours, Generator.src, TangleEnd.flip]

theorem Slice.tgt_mapColours (x : Slice κ Coupon) :
    (x.mapColours f g).tgt = x.tgt.map (Prod.map f _root_.id) := by
  obtain ⟨l, c, r⟩ := x
  cases c <;>
    simp [Slice.mapColours, Slice.tgt, Generator.mapColours, Generator.tgt, TangleEnd.flip]

theorem IsPath.mapColours : ∀ {s t : List (TangleEnd κ)} {w : List (Slice κ Coupon)},
    IsPath s w t → IsPath (s.map (Prod.map f _root_.id)) (w.map (Slice.mapColours f g))
      (t.map (Prod.map f _root_.id))
  | _, _, [], h => congrArg (List.map (Prod.map f _root_.id)) h
  | _, _, x :: _, h => ⟨by rw [Slice.src_mapColours, h.1],
      by rw [Slice.tgt_mapColours]; exact IsPath.mapColours h.2⟩

/-- The diagram of the same shape with the colour `f c` in place of `c` on every strand and the
coupon `g box` in place of `box`.
-/
def mapColours {s t : List (TangleEnd κ)} (d : SlicedTangle κ Coupon s t) :
    SlicedTangle κ' Coupon' (s.map (Prod.map f _root_.id)) (t.map (Prod.map f _root_.id)) :=
  ⟨d.slices.map (Slice.mapColours f g), d.isPath.mapColours f g⟩

end Canon.SlicedTangle
