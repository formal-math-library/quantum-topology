import Canon.Bridge.Proofs.CGP.Picture.Drawn
import Canon.Bridge.Proofs.CGP.Picture.Slices

/-!
# Words of any ribbon category are drawn

The identity of a ribbon category keeps twist and duals.  So the graph in space of a drawing of
the expression of a closed word, labelled by the colours of the diagram, is isotopic to a graph
drawn by the word.

## Main definitions

* `Lyubashenko.Bichrome.idTransfer`: the identity functor as a transfer of ribbon categories.

## Main results

* `Lyubashenko.Bichrome.slices_mapDiagram_idTransfer`: it changes no word.
* `Lyubashenko.Bichrome.exists_isDrawing_of_figure_eq`: words are drawn.
-/

open CategoryTheory MonoidalCategory Set
open scoped Manifold ContDiff

noncomputable section

namespace Lyubashenko.Bichrome

open Canon Canon.SlicedTangle CGP.Bridge
open RibbonDiagramB.OtherBridge (BracketedColour rowsExpression forgetWord)
open RibbonSkein.OtherBridge

universe v u

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C]

/-- The identity keeps the twist and the duals. -/
def idTransfer : RibbonTransfer (𝟭 C) where
  dual X := Iso.refl _
  map_coevaluation X := by simp
  map_evaluation X := by simp
  map_twist X := rfl

variable {C}

theorem endsIso_idTransfer : ∀ s : List (TangleEnd C),
    (idTransfer C).endsIso s = eqToIso rfl
  | [] => by ext; simp [RibbonTransfer.endsIso]; rfl
  | a :: s => by
    have h : (idTransfer C).endIso a = eqToIso (by obtain ⟨X, _ | _⟩ := a <;> rfl) := by
      obtain ⟨X, _ | _⟩ := a <;> rfl
    ext
    simp [RibbonTransfer.endsIso, h, endsIso_idTransfer s]
    rfl

theorem translateCoupon_idTransfer {s t : List (TangleEnd C)} (f : CouponColour C s t) :
    Canon.CouponLabel.mk (Coupon := CouponColour C) _ _ ((idTransfer C).translateCoupon f) =
      ⟨s, t, f⟩ := by
  have key : ∀ (s' t' : List (TangleEnd C)) (hs : s' = s) (ht : t' = t)
      (f' : CouponColour C s' t'),
      f' = eqToHom (congrArg (endsObject id) hs) ≫ f ≫ eqToHom (congrArg (endsObject id) ht.symm) →
        Canon.CouponLabel.mk (Coupon := CouponColour C) s' t' f' = ⟨s, t, f⟩ := by
    rintro _ _ rfl rfl _ rfl
    simp
  refine key _ _ (List.map_id s) (List.map_id t) _ ?_
  simp [RibbonTransfer.translateCoupon, RibbonTransfer.mapCoupon, endsIso_idTransfer]
  erw [Category.id_comp]

/-- The identity changes no word. -/
theorem slices_mapDiagram_idTransfer {s t : List (TangleEnd C)}
    (d : SlicedTangle C (CouponColour C) s t) :
    ((idTransfer C).mapDiagram d).slices = d.slices := by
  refine (List.map_congr_left fun x _ => ?_).trans (List.map_id _)
  obtain ⟨l, g, r⟩ := x
  show (⟨l.map _, _, r.map _⟩ : Slice C (CouponColour C)) = ⟨l, g, r⟩
  have hid : ∀ l : List (TangleEnd C), l.map (Prod.map (𝟭 C).obj _root_.id) = l :=
    fun l => List.map_id l
  rw [hid, hid]
  refine congrArg (Slice.mk l · r) ?_
  cases g with
  | crossing a b o => rfl
  | cup a => rfl
  | cap a => rfl
  | coupon box =>
    exact congrArg (fun a : CouponLabel C (CouponColour C) => Generator.coupon a.box)
      (translateCoupon_idTransfer box)

/-- **Words are drawn**: the graph of a drawing of the expression of a closed word is isotopic
to a graph drawn by the word. -/
theorem exists_isDrawing_of_figure_eq (d : SlicedTangle C (BracketedColour C) [] [])
    (D : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
      RibbonGraphB.Boundary.empty) (R : D.Realisation)
    (hD : D.figure = (rowsExpression d.slices d.isPath).figure) :
    ∃ G : Canon.Skein.RibbonLevel.ClosedGraph C,
      ClosedEmbeddedRibbonGraph.IsIsotopic (R.embedded ((idTransfer C).labelling D.colouring)
          RibbonGraphB.isEmbeddingOn_ofCoords3 (subset_univ _) D.not_isFree_empty) G ∧
        Skein.IsDrawing (Skein.RibbonPicture.ofGraph G.1)
          ((idTransfer C).mapDiagram (forgetWord d)) := by
  obtain ⟨T, hT⟩ := Skein.RibbonLevel.exists_graph_isDrawing (forgetWord d)
  have himg : T.1.image ⊆ Skein.columnBox (-1) 1 := fun z hz => by
    rw [← Skein.RibbonPicture.points_ofGraph] at hz
    exact ⟨(hT.1 z hz).1.le, (hT.1 z hz).2.2.le, abs_le.1 (hT.1 z hz).2.1⟩
  obtain ⟨T₁, η, hη, h₁, hw⟩ :=
    (isColumnWord_of_isDrawing hT).exists_straightWord isPositiveEmbedding_id_euclidean
  obtain ⟨T₂, h₂, F, hF, hshow⟩ := exists_showsFigure_rowsExpression
    isPositiveEmbedding_id_euclidean
    (fun x => (exists_showsFigure_bracketedSlice isPositiveEmbedding_id_euclidean x).imp
      fun F hF => ⟨hF.1, fun T hab hx => hF.2 T hab hx fun _ _ _ _ _ _ => ⟨_, rfl⟩⟩)
    d.slices d.isPath (a := -1) (b := 1) (by norm_num) hw
  obtain ⟨D', -, hD', -⟩ := id hF
  obtain ⟨R'⟩ := RibbonGraphB.Diagram.exists_realisation
    (D' : RibbonGraphB.Diagram
      (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C) RibbonGraphB.Boundary.empty)
  have hdef : D.IsDeformableTo D' :=
    RibbonGraphB.Diagram.Isomorphic.isDeformableTo
      (Relation.EqvGen.symm _ _ (hF.isomorphic hD' hD))
      RibbonGraphB.Boundary.isCentred_empty RibbonGraphB.Boundary.isCentred_empty
  have hisoD := hdef.isIsotopic (Lab := fun K => (idTransfer C).labelling K) (F := id)
    RibbonGraphB.isEmbeddingOn_ofCoords3 (fun p => RibbonGraphB.preserves_ofCoords3 p)
    (fun _ _ => rfl)
    (fun K K' _ _ he ha => (idTransfer C).labelling_lab_eq K K' he ha) R R'
  refine ⟨T.substitute (𝟭 C).obj (idTransfer C).translateCoupon, ?_,
    (idTransfer C).isDrawing_substitute hT⟩
  have h := (h₁.mono (Skein.columnBox_subset (a := -1) (b := 1) (by linarith)
    (by linarith))).trans h₂
  rw [← hD'] at hshow
  exact .trans _ _ _ hisoD (.trans _ _ _
    ((idTransfer C).isIsotopic_of_showsFigure R' (h.image_subset himg) hshow)
    (.symm _ _ h.1.substitute))

end Lyubashenko.Bichrome

end
