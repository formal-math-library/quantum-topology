import Canon.Bridge.Proofs.CGP.Exists.Cut
import Canon.Bridge.Proofs.CGP.Picture.OneWord.Blend
import Canon.Lyubashenko.Proofs.Bichrome.WordsDrawn
import Canon.Other.Proofs.Lemmas.Skein.RibbonDrawing.LoopColour
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# Drawings of equivalent words have the same strands

The colours with one further point are the objects of a ribbon category with one morphism between
any two objects.  Words are drawn in it, so graphs drawn by equivalent words have, for any colours
and coupons, strands with the same colours.

## Main definitions

* `Lyubashenko.Bichrome.Palette`: colours with a unit, all joined by unique morphisms.

## Main results

* `Lyubashenko.Bichrome.exists_strandEquiv_of_equivalent`: equivalent words draw the same strands.
-/

open CategoryTheory MonoidalCategory Set
open scoped Manifold ContDiff

noncomputable section

namespace Lyubashenko.Bichrome

open Canon Canon.SlicedTangle
open RibbonDiagramB.OtherBridge (bracketBox bracketWord forgetWord rowsExpression rowsReading
  slices_forget_bracketWord rowsValue_rowsExpression isomorphic_of_rowsValue_eq)

universe w v

/-- Colours with a unit, and one morphism between any two of them. -/
def Palette (κ : Type w) : Type w := Codiscrete (Option κ)

namespace Palette

variable {κ : Type w}

/-- A colour as a point of the palette. -/
def ofColour (c : κ) : Palette κ := Codiscrete.mk (some c)

theorem ofColour_injective : Function.Injective (ofColour : κ → Palette κ) := fun _ _ h =>
  Option.some.inj (congrArg Codiscrete.as h)

/-- The point that is no colour. -/
def unit : Palette κ := Codiscrete.mk none

instance : Category.{0} (Palette κ) := inferInstanceAs (Category (Codiscrete (Option κ)))

instance (x y : Palette κ) : Unique (x ⟶ y) := inferInstanceAs (Unique Unit)

/-- Any two points are isomorphic. -/
def iso (x y : Palette κ) : x ≅ y where
  hom := default
  inv := default

instance : MonoidalCategoryStruct (Palette κ) where
  tensorObj _ _ := unit
  whiskerLeft _ _ _ _ := default
  whiskerRight _ _ := default
  tensorUnit := unit
  associator _ _ _ := iso _ _
  leftUnitor _ := iso _ _
  rightUnitor _ := iso _ _

instance : MonoidalCategory (Palette κ) where
  tensorHom_def _ _ := Subsingleton.elim _ _
  id_tensorHom_id _ _ := Subsingleton.elim _ _
  tensorHom_comp_tensorHom _ _ _ _ := Subsingleton.elim _ _
  whiskerLeft_id _ _ := Subsingleton.elim _ _
  id_whiskerRight _ _ := Subsingleton.elim _ _
  associator_naturality _ _ _ := Subsingleton.elim _ _
  leftUnitor_naturality _ := Subsingleton.elim _ _
  rightUnitor_naturality _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _

instance : BraidedCategory (Palette κ) where
  braiding _ _ := iso _ _
  braiding_naturality_right _ _ _ _ := Subsingleton.elim _ _
  braiding_naturality_left _ _ := Subsingleton.elim _ _
  hexagon_forward _ _ _ := Subsingleton.elim _ _
  hexagon_reverse _ _ _ := Subsingleton.elim _ _

instance : RightRigidCategory (Palette κ) where
  rightDual X :=
    { rightDual := X
      exact :=
        { coevaluation' := default
          evaluation' := default
          coevaluation_evaluation' := Subsingleton.elim _ _
          evaluation_coevaluation' := Subsingleton.elim _ _ } }

instance : Canon.RibbonCategory (Palette κ) where
  twist _ := iso _ _
  twist_naturality _ := Subsingleton.elim _ _
  twist_tensor _ _ := Subsingleton.elim _ _
  twist_rightDual _ := Subsingleton.elim _ _

end Palette

/-- **Drawings of equivalent words have the same strands with the same colours.** -/
theorem exists_strandEquiv_of_equivalent {κ : Type w}
    {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
    {d d' : SlicedTangle κ Coupon [] []} (h : Equivalent d d')
    {T T' : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hT : Skein.IsDrawing (Skein.RibbonPicture.ofGraph T.1) d)
    (hT' : Skein.IsDrawing (Skein.RibbonPicture.ofGraph T'.1) d') :
    ∃ (eL : Fin T.1.numLoops ≃ Fin T'.1.numLoops) (eE : Fin T.1.numEdges ≃ Fin T'.1.numEdges),
      ∀ e, T'.1.strandColour (Equiv.sumCongr eL eE e) = T.1.strandColour e := by
  let g : ∀ {s t : List (TangleEnd κ)}, Coupon s t → CouponColour (Palette κ)
      (s.map (Prod.map Palette.ofColour _root_.id)) (t.map (Prod.map Palette.ofColour _root_.id)) :=
    fun {s t} _ => (default : endsObject _root_.id (s.map (Prod.map Palette.ofColour _root_.id)) ⟶
      endsObject _root_.id (t.map (Prod.map Palette.ofColour _root_.id)))
  set S := T.substitute Palette.ofColour g
  set S' := T'.substitute Palette.ofColour g
  set e : ClosedRibbonGraphDiagram (Palette κ) := d.mapColours Palette.ofColour g
  set e' : ClosedRibbonGraphDiagram (Palette κ) := d'.mapColours Palette.ofColour g
  have hS : Skein.IsDrawing (Skein.RibbonPicture.ofGraph S.1) e := by
    rw [Skein.RibbonPicture.ofGraph_substitute]; exact hT.mapColours
  have hS' : Skein.IsDrawing (Skein.RibbonPicture.ofGraph S'.1) e' := by
    rw [Skein.RibbonPicture.ofGraph_substitute]; exact hT'.mapColours
  obtain ⟨D, hD⟩ := RibbonDiagramB.isDrawn
    (rowsExpression (bracketWord e).slices (bracketWord e).isPath)
  obtain ⟨D', hD'⟩ := RibbonDiagramB.isDrawn
    (rowsExpression (bracketWord e').slices (bracketWord e').isPath)
  obtain ⟨R⟩ := RibbonGraphB.Diagram.exists_realisation D
  obtain ⟨R'⟩ := RibbonGraphB.Diagram.exists_realisation D'
  have hrows : rowsReading.value (rowsExpression (bracketWord e).slices (bracketWord e).isPath) =
      rowsReading.value (rowsExpression (bracketWord e').slices (bracketWord e').isPath) := by
    rw [rowsValue_rowsExpression, rowsValue_rowsExpression]
    exact congrArg (fun m => CategoryStruct.comp (eqToHom _) (CategoryStruct.comp m (eqToHom _)))
      (Quotient.sound
      (Equivalent.mapColours _root_.id (fun {_ _} f => bracketBox f)
        (Equivalent.mapColours Palette.ofColour g h)))
  have hiso := ((isomorphic_of_rowsValue_eq hrows hD hD').isDeformableTo
      RibbonGraphB.Boundary.isCentred_empty RibbonGraphB.Boundary.isCentred_empty).isIsotopic
    (Lab := fun K => (idTransfer (Palette κ)).labelling K) (F := id)
    RibbonGraphB.isEmbeddingOn_ofCoords3 (fun p => RibbonGraphB.preserves_ofCoords3 p)
    (fun _ _ => rfl)
    (fun K K' _ _ he ha => (idTransfer (Palette κ)).labelling_lab_eq K K' he ha) R R'
  obtain ⟨G, hG, hGd⟩ := exists_isDrawing_of_figure_eq _ D R hD
  obtain ⟨G', hG', hGd'⟩ := exists_isDrawing_of_figure_eq _ D' R' hD'
  have hfg : ∀ x : ClosedRibbonGraphDiagram (Palette κ),
      (idTransfer (Palette κ)).mapDiagram (forgetWord (bracketWord x)) = x := fun x =>
    SlicedTangle.ext ((slices_mapDiagram_idTransfer _).trans (slices_forget_bracketWord x))
  rw [hfg] at hGd hGd'
  obtain ⟨eL, eE, hcol⟩ := (show S.IsIsotopic S' from
    .trans _ _ _ (Skein.OneWord.isIsotopic_of_isDrawing hS hGd) (.trans _ _ _ (.symm _ _ hG)
      (.trans _ _ _ hiso (.trans _ _ _ hG'
        (Skein.OneWord.isIsotopic_of_isDrawing hGd' hS'))))).exists_strandEquiv
  refine ⟨eL, eE, fun x => ?_⟩
  have hx := hcol x
  rcases x with i | i <;> exact Palette.ofColour_injective hx

end Lyubashenko.Bichrome

end
