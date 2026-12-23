import Canon.Lemmas.Tangle.WordWrithe
import Canon.Published3.Tangle.Writhe

/-!
# The sign of the crossing of a slab

The word of a tangle diagram is a list of slabs: a crossing, a cup or a cap between passive strands,
where `true` stands for a strand that runs downwards. A slab is a simple tangle in the official
sense, where `true` stands for a strand that runs upwards, with one colour and without coupons. The
sign of the crossing of a slab is the official sign of this crossing.

## Main definitions

* `Published3.Links.SlabSign.slabEquiv`: the slabs are the simple tangles with one colour and
  without coupons.

## Main results

* `Published3.Links.SlabSign.slabSign_eq_sign`: the two signs agree.
* `Published3.Links.SlabSign.sum_slabSign_eq_writhe`: the sum of the signs of the slabs of a word is
  the official writhe.
-/

open Autonomous.WordCat TangleB Diagram.Layered

namespace Published3.Links.SlabSign

/-- The end of a strand with a given sign: `true` stands for a strand that runs downwards, and the
end of such a strand has the direction `false`. -/
def endEquiv : Bool ≃ TangleEnd Unit :=
  Equiv.boolNot.trans (Equiv.punitProd Bool).symm

/-- A crossing, a cup or a cap as an elementary tangle: the strand that comes from the lower left
passes over in both or in none. -/
def genEquiv : Gen RibbonCat.sig ≃ ElementaryTangle Unit PEmpty.{1} where
  toFun
    | .box (p, s, t) => Piece.cross (endEquiv s) (endEquiv t) p
    | .cup s => Piece.cup (endEquiv s)
    | .cap s => Piece.cap (endEquiv s)
  invFun
    | .inr (.inl a) => .cap (endEquiv.symm a)
    | .inr (.inr (.inl a)) => .cup (endEquiv.symm a)
    | .inr (.inr (.inr (a, b, p))) => .box (p, endEquiv.symm a, endEquiv.symm b)
  left_inv g := by
    rcases g with ⟨p, s, t⟩ | s | s <;> simp [Piece.cross, Piece.cup, Piece.cap]
  right_inv g := by
    rcases g with ⟨⟨⟩⟩ | a | a | ⟨a, b, p⟩ <;> simp [Piece.cross, Piece.cup, Piece.cap]

/-- The slabs are the simple tangles with one colour and without coupons. -/
def slabEquiv : Slab RibbonCat.sig ≃ SimpleTangle Unit PEmpty.{1} where
  toFun x := (x.left.map endEquiv, genEquiv x.gen, x.right.map endEquiv)
  invFun l := ⟨l.1.map endEquiv.symm, genEquiv.symm l.2.1, l.2.2.map endEquiv.symm⟩
  left_inv x := by simp
  right_inv l := by simp

/-- The strands below a slab are the ends below the simple tangle. -/
theorem bottom_slabEquiv (x : Slab RibbonCat.sig) :
    SimpleTangle.bottom PEmpty.elim (slabEquiv x) = x.src.map endEquiv := by
  obtain ⟨l, ⟨p, s, t⟩ | s | s, r⟩ := x <;>
    simp [SimpleTangle.bottom, ElementaryTangle.bottom, slabEquiv, genEquiv, Piece.cross, Piece.cup,
      Piece.cap, Piece.dom, Slab.src, Gen.dom, TangleEnd.flip, endEquiv]

/-- The strands above a slab are the ends above the simple tangle. -/
theorem top_slabEquiv (x : Slab RibbonCat.sig) :
    SimpleTangle.top PEmpty.elim (slabEquiv x) = x.tgt.map endEquiv := by
  obtain ⟨l, ⟨p, s, t⟩ | s | s, r⟩ := x <;>
    simp [SimpleTangle.top, ElementaryTangle.top, slabEquiv, genEquiv, Piece.cross, Piece.cup,
      Piece.cap, Piece.cod, Slab.tgt, Gen.cod, TangleEnd.flip, endEquiv]

/-- **The sign of a slab.** The sign of the crossing of a slab is the official sign of the
elementary tangle in it, and both are zero for a cup and for a cap. -/
theorem slabSign_eq_sign (x : Slab RibbonCat.sig) :
    slabSign x = ElementaryTangle.sign (slabEquiv x).2.1 := by
  obtain ⟨l, ⟨p, s, t⟩ | s | s, r⟩ := x
  · cases p <;> cases s <;> cases t <;> rfl
  · rfl
  · rfl

/-- A word of slabs between two words of signs is a sliced diagram. -/
theorem isPath_map_slabEquiv {u v : List Bool} {w : List (Slab RibbonCat.sig)}
    (h : Autonomous.WordCat.IsPath (S := RibbonCat.sig) u w v) :
    Diagram.Layered.IsPath TangleEnd.flip PEmpty.elim PEmpty.elim (u.map endEquiv)
      (w.map slabEquiv) (v.map endEquiv) := by
  induction w generalizing u with
  | nil => exact congrArg _ h
  | cons x w ih =>
    refine ⟨(congrArg _ h.1).trans (bottom_slabEquiv x).symm, ?_⟩
    have e : Layer.cod TangleEnd.flip PEmpty.elim (slabEquiv x) = x.tgt.map endEquiv :=
      top_slabEquiv x
    exact e ▸ ih h.2

/-- **The writhe of a word.** The sum of the signs of the slabs of a word is the official writhe of
the sliced diagram. -/
theorem sum_slabSign_eq_writhe {u v : List Bool} {w : List (Slab RibbonCat.sig)}
    (h : Autonomous.WordCat.IsPath (S := RibbonCat.sig) u w v) :
    (w.map slabSign).sum = SlicedTangle.writhe ⟨w.map slabEquiv, isPath_map_slabEquiv h⟩ := by
  change _ = ((w.map slabEquiv).map fun l => ElementaryTangle.sign l.2.1).sum
  rw [List.map_map]
  exact congrArg (fun f => (w.map f).sum) (funext slabSign_eq_sign)

end Published3.Links.SlabSign
