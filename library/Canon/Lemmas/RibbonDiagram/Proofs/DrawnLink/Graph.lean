/-
Sliced diagrams of a coloured framed link and of an expression for it are isotopic.
-/
import Canon.Bridge.Proofs.SpinModular.Link.WeightedValue
import Canon.DGGPR.StateSpace.Proofs.Words.Unique
import Canon.Lemmas.Links2.Proofs.RibbonGraph.ColouredLink
import Canon.Lemmas.Links2.Proofs.RibbonGraph.DrawnGraph
import Canon.Lemmas.Links2.Proofs.RibbonGraph.Underlying
import Canon.Lemmas.Links2.Proofs.RibbonTangles.DrawnWord
import Canon.Lemmas.Links3.Proofs.RibbonGraph.DiagramImage
import Canon.Lyubashenko.Proofs.Bichrome.PresentedColours

/-!
# Two sliced diagrams of a coloured framed link

A closed ribbon diagram without coupons that is a coloured framed link in space has sliced diagrams
of two kinds: the slices of an expression for the ribbon diagram, and the diagrams of the framed
link whose strands are numbered by its components.  Here both are shown to be isotopic.

## Main results

* `RibbonDiagramB.DrawnLink.equivalent_colourStrands`: the two diagrams are isotopic.
-/

universe v u

open CategoryTheory MonoidalCategory
open Canon Canon.SlicedTangle
open RibbonGraphB (Boundary Diagram InManifold)
open RibbonDiagramB.OtherBridge (forgetWord)
open Lyubashenko.Bichrome (idTransfer)
open Published2.Links.RibbonTangles (IsDrawnBy)
open Published2.Links.RibbonGraph (IsNormalTo)

noncomputable section

namespace RibbonDiagramB.DrawnLink

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  [BraidedCategory V] [Canon.RibbonCategory V]
  {E : Diagram (Boundary.empty : Boundary V) Boundary.empty}
  {L : RibbonDiagramB V FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
  {κ : Type*} {w : SlicedTangle κ (NoCoupon κ) [] []} {f : κ → V}

/-- Let the expression `L` for the closed ribbon diagram `E` be drawn by the slices `w` with the
colours `f`, and let `E` be in space the framed link `F` with the colours `c`.  Then every numbered
diagram of `F`, with the colours `c`, is isotopic to `w` with the colours `f`. -/
theorem equivalent_colourStrands {F : SpatialFramedLink} (hE : E.IsPresentedBy L)
    (hL : IsDrawnBy L (w.slices.map (Slice.colourStrands f)))
    {N : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) F.numComponents}
    (hN : IsNormalTo F.toFramedLink N) {c : Fin F.numComponents → V}
    (hU : Export.IsUnionWithLink (InManifold.void _) N c (Published3.Links.spaceGraph E))
    {d : SlicedTangle (Fin F.numComponents) (NoCoupon (Fin F.numComponents)) [] []}
    (hd : d.IsNumberedDiagram) :
    Equivalent (d.colourStrands c : SlicedTangle V (NoCoupon V) [] []) (w.colourStrands f) := by
  obtain ⟨dL, hdL, hs⟩ := hL
  obtain ⟨R⟩ := E.exists_realisation
  obtain ⟨G₀, h₀, hdraw⟩ := DGGPR.exists_isDrawing_of_isPresentedBy hE hdL R
  have hP := Published2.Links.RibbonGraph.hasPicture_ofGraph_iff.1
    ((Published2.Links.RibbonGraph.hasPicture_toRibbonGraph_iff (L := F.toFramedLink)
      (c := c)).2 ⟨N, hN, hU⟩)
  obtain ⟨φ, hφ⟩ := Published2.Links.RibbonGraph.exists_isUprightIn_of_isPictureOf hP
  have h₁ := Published2.Links.RibbonGraph.isIsotopic_embedded hφ hP R
  obtain ⟨T, d₀, hT, hd₀, hnum⟩ := F.exists_isIsotopic_isDrawing_isNumberedDiagram
  let g : ∀ {s t : List (TangleEnd (Fin F.numComponents))},
      NoCoupon (Fin F.numComponents) s t →
        CouponColour V (s.map (Prod.map c _root_.id)) (t.map (Prod.map c _root_.id)) :=
    fun b => b.elim
  have hT' : (F.toFramedLink.toRibbonGraph c).IsIsotopic (T.substitute c g) := by
    refine .trans _ _ _ ?_ hT.substitute
    exact .rel _ _ (ClosedEmbeddedRibbonGraph.IsotopyStep.of_hasPieces
      ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl,
      fun i => i.elim0, fun c => c.elim0, fun _ _ => rfl, fun i => i.elim0, fun c => c.elim0⟩)
  have hd' : Skein.IsDrawing (Skein.RibbonPicture.ofGraph (T.substitute c g).1)
      (d₀.mapColours c g) := by
    rw [Skein.RibbonPicture.ofGraph_substitute]
    exact hd₀.mapColours
  have key : Equivalent (d₀.mapColours c g) ((idTransfer V).mapDiagram (forgetWord dL)) := by
    refine Skein.RibbonLevel.equivalent_of_isIsotopic_of_isDrawing ?_ hd' hdraw
    refine .trans _ _ _ (.symm _ _ hT') (.trans _ _ _ h₁ ?_)
    rw [← Diagram.colourLabelling_eq_labelling] at h₀
    exact h₀
  refine ((hd.equivalent hnum).colourStrands (Coupon' := NoCoupon V) c).trans _ _ _
    (Published2.Links.RibbonTangles.equivalent_of_lift key ?_ ?_)
  · rw [colourStrands, mapColours, List.map_map]
    refine List.map_congr_left fun x _ => ?_
    obtain ⟨l, g, r⟩ := x
    cases g with
    | coupon box => exact box.elim
    | _ => rfl
  · rw [Lyubashenko.Bichrome.slices_mapDiagram_idTransfer]
    refine Eq.trans ?_ (congrArg (List.map OtherBridge.forgetSlice) hs.symm)
    rw [colourStrands, List.map_map, List.map_map]
    refine List.map_congr_left fun x _ => ?_
    obtain ⟨l, g, r⟩ := x
    cases g with
    | coupon box => exact box.elim
    | _ => rfl

end RibbonDiagramB.DrawnLink
