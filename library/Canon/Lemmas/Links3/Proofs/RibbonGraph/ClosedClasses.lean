/-
Closed ribbon graphs over the plane are determined by their sliced diagrams.
-/
import Canon.Bridge.Proofs.CGP.Picture.OneWord.Blend
import Canon.Lemmas.SharedLemmasB.Proofs.SlicedExpression
import Canon.Lemmas.FurtherNotions.Proofs.RibbonPresentation
import Canon.Lyubashenko.Proofs.Bichrome.WordsDrawn
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.ClosedDrawing

/-!
# Closed ribbon graphs with equivalent sliced diagrams are isotopic

Closed ribbon graphs over the plane, drawn by equivalent sliced diagrams, are isotopic.  So an
isotopy class of closed ribbon graphs is the same as a class of closed sliced diagrams.

## Main results

* `Published3.Links.ClosedClasses.isIsotopic_of_isClassOf`
-/

noncomputable section

open CategoryTheory Set
open Canon (CouponColour RibbonCategory SkeinDiagram SkeinObject ClosedRibbonGraphDiagram)
open Canon.RibbonGraphCategory (IsClassOf cubePoint)
open Canon.Skein (IsDrawing RibbonPicture)
open Canon.Skein.RibbonLevel
open Canon.Skein.SlabDiagram (slabPoint)
open Canon.SlicedTangle (DiagramCategory Equivalent)
open Lyubashenko.Bichrome (idTransfer slices_mapDiagram_idTransfer exists_isDrawing_of_figure_eq)
open RibbonDiagramB.OtherBridge
open RibbonGraphB (Boundary Diagram)

universe v u

namespace Published3.Links.ClosedClasses

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  [BraidedCategory V] [RibbonCategory V]

/-- Closed graphs in space that are drawn by equivalent sliced diagrams are isotopic. -/
theorem isIsotopic_of_equivalent {d d' : ClosedRibbonGraphDiagram V} (h : Equivalent d d')
    {T T' : ClosedGraph V} (hT : IsDrawing (RibbonPicture.ofGraph T.1) d)
    (hT' : IsDrawing (RibbonPicture.ofGraph T'.1) d') : T.IsIsotopic T' := by
  obtain ⟨D, hD⟩ := RibbonDiagramB.isDrawn
    (rowsExpression (bracketWord d).slices (bracketWord d).isPath)
  obtain ⟨D', hD'⟩ := RibbonDiagramB.isDrawn
    (rowsExpression (bracketWord d').slices (bracketWord d').isPath)
  obtain ⟨R⟩ := Diagram.exists_realisation D
  obtain ⟨R'⟩ := Diagram.exists_realisation D'
  have hw : ∀ x : ClosedRibbonGraphDiagram V, forgetWord (bracketWord x) = x := fun x =>
    Canon.SlicedTangle.ext (slices_forget_bracketWord x)
  have hs : sliced (rowsExpression (bracketWord d).slices (bracketWord d).isPath) =
      sliced (rowsExpression (bracketWord d').slices (bracketWord d').isPath) := by
    rw [sliced_rowsExpression, sliced_rowsExpression, hw, hw]
    exact congrArg (fun m => CategoryStruct.comp (eqToHom _) (CategoryStruct.comp m (eqToHom _)))
      (Quotient.sound h)
  have hiso := ((FurtherNotions.RibbonPresentation.isotopicB_iff_isDeformableTo hD hD').1
    (SharedLemmasB.sliced_eq_iff.1 hs)).isIsotopic (Lab := fun K => (idTransfer V).labelling K)
      (F := id) RibbonGraphB.isEmbeddingOn_ofCoords3 (fun p => RibbonGraphB.preserves_ofCoords3 p)
      (fun _ _ => rfl) (fun K K' _ _ he ha => (idTransfer V).labelling_lab_eq K K' he ha) R R'
  obtain ⟨G, hG, hd⟩ := exists_isDrawing_of_figure_eq _ D R hD
  obtain ⟨G', hG', hd'⟩ := exists_isDrawing_of_figure_eq _ D' R' hD'
  have hid : ∀ x : ClosedRibbonGraphDiagram V,
      (idTransfer V).mapDiagram (forgetWord (bracketWord x)) = x := fun x =>
    Canon.SlicedTangle.ext ((slices_mapDiagram_idTransfer _).trans (slices_forget_bracketWord x))
  rw [hid] at hd hd'
  exact .trans _ _ _ (Canon.Skein.OneWord.isIsotopic_of_isDrawing hT hd) (.trans _ _ _
    (.symm _ _ hG) (.trans _ _ _ hiso (.trans _ _ _ hG'
      (Canon.Skein.OneWord.isIsotopic_of_isDrawing hd' hT'))))

omit [BraidedCategory V] [RibbonCategory V] in
/-- A closed ribbon graph over the plane is isotopic to the diagram of its graph in space. -/
theorem isIsotopic_closedDiagram_spaceGraph
    (U : SkeinDiagram (SkeinObject.noPoints V) (SkeinObject.noPoints V))
    (hU : ∀ z ∈ (spaceGraph U).1.image, |z 1| < 1) :
    U.IsIsotopic (closedDiagram (spaceGraph U) hU) := by
  refine SkeinDiagram.isIsotopic_of_picture_eq ?_
  rw [← picture_map_slabPoint (closedDiagram (spaceGraph U) hU).picture, picture_closedDiagram]
  exact ((congrArg (RibbonPicture.map slabPoint) (ofGraph_cubeTangle U)).trans
    (picture_map_slabPoint U.picture)).symm

/-- **Closed ribbon graphs over the plane with one class of sliced diagrams are isotopic.** -/
theorem isIsotopic_of_isClassOf
    {T T' : SkeinDiagram (SkeinObject.noPoints V) (SkeinObject.noPoints V)} {c}
    (h : IsClassOf c T) (h' : IsClassOf c T') : T.IsIsotopic T' := by
  obtain ⟨U, d, hU, hd, hc⟩ := h
  obtain ⟨U', d', hU', hd', hc'⟩ := h'
  rw [← ofGraph_cubeTangle] at hd hd'
  have hlt : ∀ z ∈ (spaceGraph U).1.image, |z 1| < 1 := fun z hz =>
    abs_lt_of_isDrawing hd (by rwa [RibbonPicture.points_ofGraph])
  have hlt' : ∀ z ∈ (spaceGraph U').1.image, |z 1| < 1 := fun z hz =>
    abs_lt_of_isDrawing hd' (by rwa [RibbonPicture.points_ofGraph])
  have hiso : (spaceGraph U).IsIsotopic (spaceGraph U') :=
    isIsotopic_of_equivalent (Quotient.exact (hc.trans hc'.symm)) hd hd'
  exact .trans _ _ _ hU (.trans _ _ _ (isIsotopic_closedDiagram_spaceGraph U hlt) (.trans _ _ _
    (isIsotopic_closedDiagram_squeezed _ hlt) (.trans _ _ _ (isIsotopic_closedDiagram hiso)
      (.symm _ _ (.trans _ _ _ hU' (.trans _ _ _ (isIsotopic_closedDiagram_spaceGraph U' hlt')
        (isIsotopic_closedDiagram_squeezed _ hlt')))))))

end Published3.Links.ClosedClasses
