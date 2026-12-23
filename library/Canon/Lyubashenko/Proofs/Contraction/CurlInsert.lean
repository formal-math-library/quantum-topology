import Canon.Other.Proofs.Lemmas.Knot.CodeValue.NumberedDiagram
import Canon.Other.Proofs.Lemmas.Knot.Tangle.FramingRecovery
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedConnected
import Canon.Lyubashenko.Proofs.Contraction.LinkValue

/-!
# One more turn of a framing

The contraction of a link with one more turn on a component is that of any diagram of the link
with a positive curl put on a strand of that component.

## Main results

* `Lyubashenko.Contraction.linkVal_insertCurl`
-/

open CategoryTheory MonoidalCategory ExactPairing Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat

noncomputable section

namespace Lyubashenko.Contraction

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F}

/-- A positive curl on a strand turns the framing of its component once more. -/
theorem linkVal_insertCurl (hj : IsRightDualCoend F j) (hα : IsReversalFixed j α)
    {L : SpatialFramedLink} {φ : Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    {hφ : ∀ i, IsFraming (L.curve i) (φ i)}
    {d : SlicedTangle (Fin L.numComponents) (NoCoupon (Fin L.numComponents)) [] []}
    (hd : d.IsNumberedDiagram) {x y : List (Slice (Fin L.numComponents) (NoCoupon _))}
    {l r : List (TangleEnd (Fin L.numComponents))} {a : TangleEnd (Fin L.numComponents)}
    (e : WordIsotopic [] [] d.slices (x ++ y)) (hx : IsPath [] x (l ++ a :: r))
    (hy : IsPath (l ++ a :: r) y [])
    (hfr : ∀ k, (⟨L.toLink, φ, hφ⟩ : SpatialFramedLink).framingNumber k = L.framingNumber k +
      if a.1 = k then 1 else 0) :
    linkVal j α ⟨L.toLink, φ, hφ⟩ = zv j α (evs (insertAt x l a r y true)) [] := by
  obtain ⟨dφ, hdφ⟩ := (⟨L.toLink, φ, hφ⟩ : SpatialFramedLink).exists_isNumberedDiagram
  have hp : PlainIsotopic [] [] dφ.slices d.slices :=
    plainIsotopic_of_isNumberedDiagram hdφ hd
  have hins : IsInsertion a.1 true (x ++ y) (insertAt x l a r y true) :=
    ⟨x, y, l, r, a, rfl, hx, hy, rfl, rfl⟩
  have hw : WordIsotopic [] [] dφ.slices (insertAt x l a r y true) := by
    refine wordIsotopic_of_plainIsotopic ((hp.trans e.plain).trans hins.plainIsotopic.symm)
      hdφ.colourConnected fun k => ?_
    have hk := hd.selfWrithe_eq k
    rw [e.selfWrithe_eq k, selfWrithe_append] at hk
    simp only [insertAt, selfWrithe_append, selfWrithe_whisker, selfWrithe_curlWord, if_true]
    rw [show selfWrithe k dφ.slices =
      (⟨L.toLink, φ, hφ⟩ : SpatialFramedLink).framingNumber k from hdφ.selfWrithe_eq k, hfr, ← hk]
    ring
  obtain ⟨p, q, he⟩ := hw
  rw [linkVal_eq hj hα hdφ.isComponentLabelled hdφ.representsFramed]
  exact zv_evs_eq_of_equivalent (d := dφ) (d' := ⟨_, q⟩) hj he

end Lyubashenko.Contraction
