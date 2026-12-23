import Canon.Other.Proofs.Knot.Framed.Blackboard
import Canon.Other.Proofs.Knot.Tangle.SlicedCode

/-!
# Diagrams numbered by the components of a framed link

A coupon-free sliced diagram whose strands are labelled by the component numbers of a framed link
presents the numbered link when it draws the link with every label on its own component. Such a
diagram can then be coloured component by component.

## Main definitions

* `Canon.SlicedTangle.colourStrands`
* `Canon.SlicedTangle.IsNumberedDiagram`
-/

noncomputable section

namespace Canon

universe u u' v

namespace SlicedTangle

variable {κ : Type u} {κ' : Type u'} {Coupon : List (TangleEnd κ') → List (TangleEnd κ') → Type v}

/-- An elementary tangle without coupon with new colours. -/
def Generator.colourStrands (f : κ → κ') :
    Generator κ (NoCoupon κ) → Generator κ' Coupon
  | .crossing a b o => .crossing (Prod.map f _root_.id a) (Prod.map f _root_.id b) o
  | .cup a => .cup (Prod.map f _root_.id a)
  | .cap a => .cap (Prod.map f _root_.id a)
  | .coupon box => nomatch box

/-- A slice without coupon with new colours. -/
def Slice.colourStrands (f : κ → κ') (x : Slice κ (NoCoupon κ)) : Slice κ' Coupon :=
  ⟨x.left.map (Prod.map f _root_.id), x.gen.colourStrands f, x.right.map (Prod.map f _root_.id)⟩

theorem Slice.src_colourStrands (f : κ → κ') (x : Slice κ (NoCoupon κ)) :
    (x.colourStrands f : Slice κ' Coupon).src = x.src.map (Prod.map f _root_.id) := by
  obtain ⟨l, g, r⟩ := x
  cases g with
  | coupon box => exact nomatch box
  | _ => simp [Slice.colourStrands, Slice.src, Generator.colourStrands, Generator.src,
      TangleEnd.flip]

theorem Slice.tgt_colourStrands (f : κ → κ') (x : Slice κ (NoCoupon κ)) :
    (x.colourStrands f : Slice κ' Coupon).tgt = x.tgt.map (Prod.map f _root_.id) := by
  obtain ⟨l, g, r⟩ := x
  cases g with
  | coupon box => exact nomatch box
  | _ => simp [Slice.colourStrands, Slice.tgt, Generator.colourStrands, Generator.tgt,
      TangleEnd.flip]

theorem IsPath.colourStrands (f : κ → κ') :
    ∀ {s t : List (TangleEnd κ)} {w : List (Slice κ (NoCoupon κ))}, IsPath s w t →
      IsPath (s.map (Prod.map f _root_.id)) (w.map (Slice.colourStrands (Coupon := Coupon) f))
        (t.map (Prod.map f _root_.id))
  | _, _, [], h => congrArg (List.map (Prod.map f _root_.id)) h
  | _, _, x :: _, h => ⟨by rw [Slice.src_colourStrands, h.1],
      by rw [Slice.tgt_colourStrands]; exact IsPath.colourStrands f h.2⟩

/-- The coloured ribbon graph obtained from a diagram without coupons by giving every strand
labelled `i` the colour `f i`, directions kept.


-/
def colourStrands (f : κ → κ') {s t : List (TangleEnd κ)}
    (d : SlicedTangle κ (NoCoupon κ) s t) :
    SlicedTangle κ' Coupon (s.map (Prod.map f _root_.id)) (t.map (Prod.map f _root_.id)) :=
  ⟨d.slices.map (Slice.colourStrands f), d.isPath.colourStrands f⟩

/-- The labels of the two strands at the crossing of a slice, the upper strand first. -/
def Slice.crossingLabels (x : Slice κ (NoCoupon κ)) : Option (κ × κ) :=
  match x.gen with
  | .crossing a b o => some (if o then (a.1, b.1) else (b.1, a.1))
  | _ => none

/-- The labels at the crossings of a diagram, from the bottom to the top, the upper strand
first. -/
def crossingLabels {s t : List (TangleEnd κ)} (d : SlicedTangle κ (NoCoupon κ) s t) :
    List (κ × κ) :=
  d.slices.filterMap Slice.crossingLabels

end SlicedTangle

/-- A sliced diagram labelled by the component numbers of the oriented framed link `F` is a
numbered diagram of it: it is the projection of a link that is isotopic to `F`, blackboard framed,
by an isotopy which carries the component on which each strand lies to the component that the
strand's label names, and every number occurs as a label.


-/
def SlicedTangle.IsNumberedDiagram {F : SpatialFramedLink}
    (d : SlicedTangle (Fin F.numComponents) (SlicedTangle.NoCoupon (Fin F.numComponents))
      ([] : List (Fin F.numComponents × Bool)) ([] : List (Fin F.numComponents × Bool))) :
    Prop :=
  ∃ (L : Link) (hL : L.IsGeneric)
    (strand : Fin d.linkDiagram.numCrossings × Bool → Fin L.numComponents × ℝ)
    (e : Fin L.numComponents ≃ Fin F.numComponents),
    d.linkDiagram.IsProjectionVia L strand ∧
      (L.blackboard hL.immersed).IsIsotopicVia F e ∧
      (∀ c : Fin d.linkDiagram.numCrossings, d.crossingLabels[c.1]? =
        some (e (strand (c, true)).1, e (strand (c, false)).1)) ∧
      ∀ i : Fin F.numComponents, ∃ x ∈ d.slices, ∃ a ∈ x.src ++ x.tgt, a.1 = i

end Canon
