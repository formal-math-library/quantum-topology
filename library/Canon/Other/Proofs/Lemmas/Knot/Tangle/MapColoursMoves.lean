import Canon.Other.Proofs.Knot.Tangle.MapColours
import Canon.Other.Proofs.Knot.Tangle.SlicedMove

/-!
# Changing colours respects isotopy of diagrams

Moves are drawn alike in all colours, so isotopic diagrams stay isotopic when their colours and
coupons are changed.

## Main results

* `Canon.SlicedTangle.Equivalent.mapColours`
-/

namespace Canon.SlicedTangle

universe u u' v v'

variable {κ : Type u} {κ' : Type u'} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {Coupon' : List (TangleEnd κ') → List (TangleEnd κ') → Type v'} (f : κ → κ')
  (g : ∀ {s t : List (TangleEnd κ)}, Coupon s t →
    Coupon' (s.map (Prod.map f _root_.id)) (t.map (Prod.map f _root_.id)))

theorem Slice.mapColours_whisker (x : Slice κ Coupon) (l m : List (TangleEnd κ)) :
    (x.whisker l m).mapColours f g = (x.mapColours f g).whisker (l.map (Prod.map f _root_.id))
      (m.map (Prod.map f _root_.id)) := by
  simp [Slice.mapColours, Slice.whisker]

theorem map_mapColours_whisker (w : List (Slice κ Coupon)) (l m : List (TangleEnd κ)) :
    (w.map (Slice.whisker · l m)).map (Slice.mapColours f g) =
      (w.map (Slice.mapColours f g)).map (Slice.whisker · (l.map (Prod.map f _root_.id))
        (m.map (Prod.map f _root_.id))) := by
  simp [List.map_map, Function.comp_def, Slice.mapColours_whisker f g]

theorem dualEnds_map (s : List (TangleEnd κ)) :
    dualEnds (s.map (Prod.map f _root_.id)) = (dualEnds s).map (Prod.map f _root_.id) := by
  simp [dualEnds, List.map_map, List.map_reverse, TangleEnd.flip, Function.comp_def]

theorem map_mapColours_passRight (x : TangleEnd κ) (o : Bool) : ∀ s : List (TangleEnd κ),
    (passRight x o s).map (Slice.mapColours f g) =
      passRight (Prod.map f _root_.id x) o (s.map (Prod.map f _root_.id))
  | [] => rfl
  | a :: s => by
    simp [passRight, map_mapColours_whisker f g, map_mapColours_passRight x o s, Slice.mapColours,
      Generator.mapColours]

theorem map_mapColours_cupsWord : ∀ s : List (TangleEnd κ),
    (cupsWord s).map (Slice.mapColours f g) = cupsWord (s.map (Prod.map f _root_.id))
  | [] => rfl
  | a :: s => by
    simp [cupsWord, map_mapColours_whisker f g, map_mapColours_cupsWord s, Slice.mapColours,
      Generator.mapColours, TangleEnd.flip]

theorem map_mapColours_capsWord : ∀ s : List (TangleEnd κ),
    (capsWord s).map (Slice.mapColours f g) = capsWord (s.map (Prod.map f _root_.id))
  | [] => rfl
  | a :: s => by
    simp [capsWord, map_mapColours_whisker f g, map_mapColours_capsWord s, Slice.mapColours,
      Generator.mapColours, TangleEnd.flip]

theorem Generator.src_mapColours (x : Generator κ Coupon) :
    (x.mapColours f g).src = x.src.map (Prod.map f _root_.id) := by
  cases x <;> simp [Generator.mapColours, Generator.src, TangleEnd.flip]

theorem Generator.tgt_mapColours (x : Generator κ Coupon) :
    (x.mapColours f g).tgt = x.tgt.map (Prod.map f _root_.id) := by
  cases x <;> simp [Generator.mapColours, Generator.tgt, TangleEnd.flip]

theorem Move.mapColours {w w' : List (Slice κ Coupon)} (h : Move w w') :
    Move (w.map (Slice.mapColours f g)) (w'.map (Slice.mapColours f g)) := by
  cases h with
  | interchange x y m =>
    simpa [Slice.mapColours, Generator.src_mapColours f g, Generator.tgt_mapColours f g] using
      Move.interchange (x.mapColours f g) (y.mapColours f g) (m.map (Prod.map f _root_.id))
  | curl a o => exact Move.curl (Prod.map f _root_.id a) o
  | crossingPair a b o =>
    exact Move.crossingPair (Prod.map f _root_.id a) (Prod.map f _root_.id b) o
  | triangle a b c =>
    exact Move.triangle (Prod.map f _root_.id a) (Prod.map f _root_.id b) (Prod.map f _root_.id c)
  | zigzagLeft a => exact Move.zigzagLeft (Prod.map f _root_.id a)
  | zigzagRight a => exact Move.zigzagRight (Prod.map f _root_.id a)
  | slideCup x a o => exact Move.slideCup (Prod.map f _root_.id x) (Prod.map f _root_.id a) o
  | slideCap x a o => exact Move.slideCap (Prod.map f _root_.id x) (Prod.map f _root_.id a) o

theorem CouponRule.mapColours {w w' : List (Slice κ Coupon)} (h : CouponRule w w') :
    CouponRule (w.map (Slice.mapColours f g)) (w'.map (Slice.mapColours f g)) := by
  obtain ⟨s, t, box, x, o, rfl, rfl⟩ | ⟨s, t, box, rfl, rfl⟩ := h
  · simpa [map_mapColours_passRight f g, Slice.mapColours, Generator.mapColours] using
      CouponRule.slide (g box) (Prod.map f _root_.id x) o
  · simpa [map_mapColours_cupsWord f g, map_mapColours_capsWord f g, map_mapColours_whisker f g,
      dualEnds_map f, Slice.mapColours, Generator.mapColours] using CouponRule.turn (g box)

/-- Isotopic diagrams are isotopic with changed colours. -/
theorem Equivalent.mapColours {s t : List (TangleEnd κ)} {d d' : SlicedTangle κ Coupon s t}
    (h : Equivalent d d') : Equivalent (d.mapColours f g) (d'.mapColours f g) := by
  induction h with
  | rel d d' h =>
    obtain ⟨b, a, w, w', l, m, hw, hd, hd'⟩ := h
    refine .rel _ _ ⟨b.map (Slice.mapColours f g), a.map (Slice.mapColours f g),
      w.map (Slice.mapColours f g), w'.map (Slice.mapColours f g),
      l.map (Prod.map f _root_.id), m.map (Prod.map f _root_.id),
      hw.imp (Move.mapColours f g) (CouponRule.mapColours f g), ?_, ?_⟩
    · simp [SlicedTangle.mapColours, hd, map_mapColours_whisker f g]
    · simp [SlicedTangle.mapColours, hd', map_mapColours_whisker f g]
  | refl d => exact .refl _
  | symm d d' _ ih => exact ih.symm
  | trans d d' d'' _ _ ih ih' => exact ih.trans _ _ _ ih'

end Canon.SlicedTangle
