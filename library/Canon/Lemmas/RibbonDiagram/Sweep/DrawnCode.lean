import Canon.Lemmas.RibbonDiagram.Sweep.Drawn

/-!
# The link diagram of a closed diagram without coupons

Whether a diagram has a coupon is decided by inspection (`RibbonDiagramB.LinkPicture.NoCoupon`
is decidable), and a closed diagram `L` without coupons draws the link diagram of its picture:
`RibbonDiagramB.LinkPicture.linkCode_eq_of_noCoupon` names the value of `linkCode L`.  The
conditions under which the picture has a link diagram hold by the theorems on sweeps, so that the
numbers of a drawn diagram can be computed without checking them again.
-/

universe v u

open CategoryTheory

namespace RibbonDiagramB

namespace LinkPicture

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Whether a diagram has no coupon is decided by going through its pieces. -/
instance NoCoupon.decidable : {X Y : FreeMonoidalCategory (C × Bool)} →
    (f : RibbonDiagramB C X Y) → Decidable (NoCoupon f)
  | _, _, RibbonDiagramB.id _ => isTrue trivial
  | _, _, RibbonDiagramB.comp f g =>
    @instDecidableAnd _ _ (NoCoupon.decidable f) (NoCoupon.decidable g)
  | _, _, RibbonDiagramB.tensor f g =>
    @instDecidableAnd _ _ (NoCoupon.decidable f) (NoCoupon.decidable g)
  | _, _, RibbonDiagramB.struct _ => isTrue trivial
  | _, _, RibbonDiagramB.crossing _ _ => isTrue trivial
  | _, _, RibbonDiagramB.crossingInv _ _ => isTrue trivial
  | _, _, RibbonDiagramB.twist _ => isTrue trivial
  | _, _, RibbonDiagramB.twistInv _ => isTrue trivial
  | _, _, RibbonDiagramB.cup _ => isTrue trivial
  | _, _, RibbonDiagramB.cap _ => isTrue trivial
  | _, _, RibbonDiagramB.coupon _ _ _ => isFalse fun h => h

variable (L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit)

/-- In the picture of a closed diagram without coupons every arc joins two ends of crossings. -/
theorem edge_edge_draw (hL : NoCoupon L) (d) :
    (draw L [] (0, [], fun x => x, [], true)).2.edge
      ((draw L [] (0, [], fun x => x, [], true)).2.edge d) = d :=
  (edge_pairs (paired_draw_closed L hL).1).1 d

/-- In the picture of a closed diagram without coupons the two ends of an arc are different. -/
theorem edge_ne_draw (hL : NoCoupon L) (d) :
    (draw L [] (0, [], fun x => x, [], true)).2.edge d ≠ d :=
  (edge_pairs (paired_draw_closed L hL).1).2.1 d

/-- In the picture of a closed diagram without coupons an arc leaves one of its ends and arrives
at the other. -/
theorem out_edge_draw (hL : NoCoupon L) (d) :
    (draw L [] (0, [], fun x => x, [], true)).2.out
      ((draw L [] (0, [], fun x => x, [], true)).2.edge d) =
        !(draw L [] (0, [], fun x => x, [], true)).2.out d :=
  (edge_pairs (paired_draw_closed L hL).1).2.2 d

/-- The link diagram drawn by a closed diagram without coupons: the diagram of its picture, with
the directions and the colours of the strands. -/
theorem linkCode_eq_of_noCoupon (hL : NoCoupon L) :
    linkCode L = some
      ⟨(draw L [] (0, [], fun x => x, [], true)).2.diagram (edge_edge_draw L hL)
          (edge_ne_draw L hL) (isPlanarPairing_draw L hL),
        (draw L [] (0, [], fun x => x, [], true)).2.orientation (edge_edge_draw L hL)
          (edge_ne_draw L hL) (isPlanarPairing_draw L hL) (out_edge_draw L hL),
        (draw L [] (0, [], fun x => x, [], true)).2.componentColour (edge_edge_draw L hL)
          (edge_ne_draw L hL) (isPlanarPairing_draw L hL)⟩ := by
  unfold linkCode LinkState.toCode
  rw [dif_pos ⟨(paired_draw_closed L hL).2, edge_edge_draw L hL, edge_ne_draw L hL,
    out_edge_draw L hL⟩]
  rfl

end LinkPicture

end RibbonDiagramB
