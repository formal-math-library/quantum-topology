import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.InertSection
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.TrivialFibrationColimits

/-!
# Edges of the inert arrows over a single grid

Two inert arrows with the same pointed map are joined by an edge over their grid. So every inert
arrow is joined in this way to one lifted from the inert pointed maps.

## Main results

* `Canon.PartialGrid.exists_edge_inertSlice`, `Canon.PartialGrid.exists_edge_lift`
-/

open CategoryTheory Simplicial Opposite

namespace Canon.PartialGrid

variable {n : ℕ} {m : SegalGamma}

/-- Inert arrows with the same pointed map are joined by an edge over their grid. -/
theorem exists_edge_inertSlice {x y : (inertSlice n m : SSet.{0}) _⦋0⦌}
    (h : (toPointedMaps n m).app _ x.1 = (toPointedMaps n m).app _ y.1) :
    ∃ e : SSet.Edge x y, (gridSliceBase n m).app _ e.edge.1 =
      (nerve (PartialGrid n)ᵒᵖ).σ 0 ((gridSliceBase n m).app _ x.1) := by
  obtain ⟨e, he⟩ := SSet.exists_edge_of_rlp rlp_fromPreimage_toPointedMaps
    ((SSet.Edge.id (((inertMaps n m).fromPreimage (toPointedMaps n m)).app _ x)).ofEq rfl
      (Subtype.ext h))
  have he' : (toPointedMaps n m).app _ e.edge.1 =
      (nerve (PointedMaps n m)).σ 0 ((toPointedMaps n m).app _ x.1) := congrArg Subtype.val he
  refine ⟨e, ?_⟩
  rw [← toPointedMaps_proj]
  exact (congrArg ((nerveMap (pointedMapsBase n m)).app _) he').trans
    (SSet.σ_naturality_apply (nerveMap (pointedMapsBase n m)) 0 _)

/-- Every inert arrow is joined over its grid to a lift of an inert pointed map. -/
theorem exists_edge_lift (s : nerve (InertArrows n m)ᵒᵖ ⟶ (inertSlice n m : SSet.{0}))
    (hs : s ≫ (inertSlice n m).ι ≫ toPointedMaps n m = nerveMap (ObjectProperty.ι _).op)
    (κ : (inertSlice n m : SSet.{0}) _⦋0⦌) :
    ∃ (U : (nerve (InertArrows n m)ᵒᵖ) _⦋0⦌) (u : SSet.Edge (s.app _ U) κ),
      (gridSliceBase n m).app _ u.edge.1 =
        (nerve (PartialGrid n)ᵒᵖ).σ 0 ((gridSliceBase n m).app _ (s.app _ U).1) := by
  obtain ⟨U, hU⟩ : ∃ U, (inertMapsIso n m).hom.app _ U =
      ((inertMaps n m).fromPreimage (toPointedMaps n m)).app _ κ := by
    generalize ((inertMaps n m).fromPreimage (toPointedMaps n m)).app _ κ = z
    exact ⟨(inertMapsIso n m).inv.app _ z,
      ConcreteCategory.congr_hom (NatTrans.congr_app (inertMapsIso n m).inv_hom_id (op ⦋0⦌)) z⟩
  refine ⟨U, exists_edge_inertSlice ?_⟩
  refine Eq.trans ?_ (congrArg Subtype.val hU)
  show _ = (nerveMap (ObjectProperty.ι _).op).app (op ⦋0⦌) U
  rw [← hs, NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply]
  rfl

end Canon.PartialGrid
