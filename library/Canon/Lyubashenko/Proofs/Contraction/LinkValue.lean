import Canon.Other.Proofs.Lemmas.Knot.Tangle.LabelledNumbering
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedEquivalence
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedExistence
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedReversal
import Canon.Lyubashenko.Proofs.Contraction.Reversal

/-!
# The contraction of a framed link

The contraction of a diagram does not see the labels of its strands.  With an element that is
fixed by the reversals of the legs it depends only on the framed link, without orientation or
numbering of its components, that the diagram draws.

## Main definitions

* `Lyubashenko.Contraction.linkVal`: the contraction of a framed link.

## Main results

* `Lyubashenko.Contraction.linkVal_eq`: every diagram of the link gives it.
* `Lyubashenko.Contraction.linkVal_congr`: isotopic links without orientation have one.
-/

open CategoryTheory MonoidalCategory ExactPairing Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat

noncomputable section

namespace Lyubashenko.Contraction

universe w w' v u

/-- The events do not see the labels. -/
theorem evs_colourStrands {κ : Type w} {κ' : Type w'} (g : κ → κ')
    (s : List (Slice κ (NoCoupon κ))) :
    evs (s.map (Slice.colourStrands (Coupon := NoCoupon κ') g)) = evs s := by
  simp only [evs, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  obtain ⟨l, x, r⟩ := x
  cases x with
  | coupon box => exact nomatch box
  | _ => simp [Slice.colourStrands, Generator.colourStrands, evOf]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]
  {F : C} (j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F) (α : 𝟙_ C ⟶ F)

/-- The contraction of a framed link, at some diagram numbered by its components. -/
def linkVal (L : SpatialFramedLink) : lineObj ([] : List (TangleEnd C)) ⟶ 𝟙_ C :=
  zv j α (evs L.exists_isNumberedDiagram.choose.slices) []

variable {j α}

/-- Labelled diagrams of links that are isotopic without orientation have one contraction. -/
theorem zv_evs_eq_of_isIsotopicUnoriented (hj : IsRightDualCoend F j) (hα : IsReversalFixed j α)
    {L L' : SpatialFramedLink} {m m' : ℕ} {d : SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []}
    {d' : SlicedTangle (Fin m') (NoCoupon (Fin m')) [] []} (hd : d.IsComponentLabelled)
    (hd' : d'.IsComponentLabelled) (hLL : L.IsIsotopicUnoriented L')
    (h : d.linkDiagram.RepresentsFramed L) (h' : d'.linkDiagram.RepresentsFramed L') :
    zv j α (evs d.slices) [] = zv j α (evs d'.slices) [] := by
  obtain ⟨r, hr⟩ := hLL
  obtain ⟨σ, hσ⟩ := hd.exists_isNumberedDiagram h
  have hflip := hσ.redirect r
  obtain ⟨ρ, hρ⟩ := hflip.isComponentLabelled.exists_isNumberedDiagram
    (hflip.representsFramed.of_isIsotopic hr)
  obtain ⟨σ', hσ'⟩ := hd'.exists_isNumberedDiagram h'
  have e := zv_evs_eq_of_equivalent (α := α) hj (hρ.equivalent hσ')
  have e₂ := zv_evs_redirect hj hα _root_.id r
    (d.colourStrands (Coupon := NoCoupon (Fin L.numComponents)) σ)
  simp only [SlicedTangle.colourStrands, evs_colourStrands] at e e₂
  exact e₂.symm.trans e

/-- Every labelled diagram of a link gives its contraction. -/
theorem linkVal_eq (hj : IsRightDualCoend F j) (hα : IsReversalFixed j α) {L : SpatialFramedLink}
    {m : ℕ} {d : SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []} (hd : d.IsComponentLabelled)
    (h : d.linkDiagram.RepresentsFramed L) : linkVal j α L = zv j α (evs d.slices) [] :=
  zv_evs_eq_of_isIsotopicUnoriented hj hα
    L.exists_isNumberedDiagram.choose_spec.isComponentLabelled hd
    (SpatialFramedLink.isIsotopicUnoriented_refl L)
    L.exists_isNumberedDiagram.choose_spec.representsFramed h

/-- Links that are isotopic without orientation have one contraction. -/
theorem linkVal_congr (hj : IsRightDualCoend F j) (hα : IsReversalFixed j α)
    {L L' : SpatialFramedLink} (hLL : L.IsIsotopicUnoriented L') :
    linkVal j α L = linkVal j α L' :=
  zv_evs_eq_of_isIsotopicUnoriented hj hα
    L.exists_isNumberedDiagram.choose_spec.isComponentLabelled
    L'.exists_isNumberedDiagram.choose_spec.isComponentLabelled hLL
    L.exists_isNumberedDiagram.choose_spec.representsFramed
    L'.exists_isNumberedDiagram.choose_spec.representsFramed

end Lyubashenko.Contraction
