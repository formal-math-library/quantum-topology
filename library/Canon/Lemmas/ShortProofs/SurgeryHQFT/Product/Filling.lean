/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Product.Rows

/-!
# Fillings coloured by products

A second colouring of the graph of a filling by objects of degree `1` gives a filling in the
`G`-centre with the same graph, coloured by the products of the two colours.  It has the same
surgery presentations.

## Main definitions

* `ShortProofs.SurgeryHQFT.prodFilling`: the filling coloured by products.
* `ShortProofs.SurgeryHQFT.SurgeryPresentation.toProd`: its presentations.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT FieldTheoryResults.SurgeryHQFT
open TensorCat.Grading (Crossing Anchor)

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsIdempotentComplete C]
  {S : BraidedGCrossed k G C} (a : ∀ g, Anchor k S.grading g)
  (cr : ∀ (g : G) (A : S.grading.GCentre), Crossing S.grading g A)
  {φ : FundamentalGroup.Concat X x ≃* G} (P : Filling S φ) (A : NeutralDecoration P)

/-- The colouring of the graph by the products of the two colours. -/
def prodColouring : Colouring (Crossing.structure' a cr) φ P.graph P.map where
  arcTrack := P.colouring.arcTrack
  couponTrack := P.colouring.couponTrack
  degree := P.colouring.degree
  degree_eq := P.colouring.degree_eq
  colour := prodColour S P.colouring.colour A.colour A.colour_mem
  colour_mem e := prodObj_mem S (P.colouring.colour_mem e) (A.colour_mem e)
  inElem := P.colouring.inElem
  inElem_eq := P.colouring.inElem_eq
  outElem := P.colouring.outElem
  outElem_eq := P.colouring.outElem_eq
  hom := prodHom S P.colouring.colour A.colour A.colour_mem a cr P.colouring.inputs
    P.colouring.outputs P.colouring.hom A.hom

/-- The filling coloured by the products of the two colours. -/
def prodFilling : Filling (Crossing.structure' a cr) φ where
  bare := P.bare
  isEmpty₀ := P.isEmpty₀
  graph := P.graph
  map := P.map
  map_basepoint := P.map_basepoint
  colouring := prodColouring a cr P A

/-- The coupons have the same first slots. -/
theorem firstSlot_prod {α : Type*} : ∀ (r : List (Fin P.graph.coupons ⊕ α)) (c : Fin P.graph.coupons),
    (prodFilling a cr P A).firstSlot r c = P.firstSlot r c
  | [], _ => rfl
  | .inl c' :: r, c => by
    change (if c' = c then 0 else P.graph.size c' + (prodFilling a cr P A).firstSlot r c) =
      if c' = c then 0 else P.graph.size c' + P.firstSlot r c
    rw [firstSlot_prod r c]
  | .inr _ :: r, c => congrArg (1 + ·) (firstSlot_prod r c)

/-- A presentation of a filling presents the filling coloured by products. -/
def SurgeryPresentation.toProd (Q : SurgeryPresentation P) :
    SurgeryPresentation (prodFilling a cr P A) where
  slots := Q.slots
  components := Q.components
  word := Q.word
  segments := Q.segments
  segments_perm := Q.segments_perm
  shift := Q.shift
  linkDegree := Q.linkDegree
  length_eq := Q.length_eq
  row_eq := Q.row_eq
  slot := Q.slot
  slot_eq e := (Q.slot_eq e).trans (congrArg (· + (e.2 : ℕ)) (firstSlot_prod a cr P A _ _).symm)
  turns := Q.turns
  turns_pos := Q.turns_pos
  turns_end := Q.turns_end
  turns_between := Q.turns_between
  componentSlot := Q.componentSlot
  componentSlot_label := Q.componentSlot_label
  componentSlot_unique := Q.componentSlot_unique
  cover := Q.cover
  link := Q.link
  link_eq := Q.link_eq
  tube := Q.tube
  framing_eq := Q.framing_eq
  surgery := Q.surgery
  isSurgeryMap := Q.isSurgeryMap
  coupon_eq c q hq := (Q.coupon_eq c q hq).trans (congrArg
    (fun n => Q.surgery (Knot.stereoInv (drawnCoupon Q.slots n (P.graph.size c) q)))
      (firstSlot_prod a cr P A _ _).symm)
  arc_eq := Q.arc_eq
  viewed := Q.viewed
  homotopy := Q.homotopy
  viewed_high := Q.viewed_high
  meridian := Q.meridian
  shift_eq c := by
    erw [firstSlot_prod a cr P A Q.segments c]
    exact Q.shift_eq c

end ShortProofs.SurgeryHQFT

end
