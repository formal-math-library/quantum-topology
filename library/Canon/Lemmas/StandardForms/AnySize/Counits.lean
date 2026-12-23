import Canon.Lemmas.HigherCat.AdjunctionNamed
import Canon.Lemmas.StandardForms.AnySize.OnObjectsLevels
import Canon.Lemmas.StandardForms.AnySize.OnObjectsMap

/-!
# Images of counits of adjunctions with fixed ends

A map of 2-fold Segal spaces of any universe takes the counit of an adjunction with fixed ends to
such a counit.  A 2-morphism may be given by the value of a disc at a cut of its circle into two
halves; maps keep those that give counits.

## Main definitions

* `StandardForms.AnySize.IsCounitOver p t e`: counits up to isomorphism, along a map `p`.
* `StandardForms.AnySize.CutData Y`: the value of a disc at a cut of its circle.
* `StandardForms.AnySize.IsCutCounit ι Y d`: such a value gives a counit.

## Main results

* `StandardForms.AnySize.IsCounitOver.map`, `StandardForms.AnySize.IsCutCounit.map`: images of
  counits are counits.
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace (objMap)
open IsTwoDualizableObject (IsAdjunctionCellOf)

noncomputable section

namespace StandardForms.AnySize

/-- The map of pairs of levels. -/
abbrev pairLevelsMap {Y Y' : NUpleSimplicialSpace.{w} 2} (f : Y ⟶ Y') :
    pairLevels Y ⟶ pairLevels Y' :=
  Functor.whiskerRight ((splitFirst 1).map f) _

/-- Forgetting the labels commutes with a map. -/
theorem onObjects.map_forget {Y Y' : NUpleSimplicialSpace.{w} 2} (f : Y ⟶ Y') {ι κ : Type w}
    (σ : ι → κ) {a : ι → Y.Obj} {b : κ → Y'.Obj} (h : ∀ i, objMap f (a i) = b (σ i)) :
    onObjects.map f σ h ≫ onObjects.forget Y' b = onObjects.forget Y a ≫ pairLevelsMap f := by
  refine NatTrans.ext (funext fun i => NatTrans.ext (funext fun j => ?_))
  rw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app,
    onObjects.forget_app_app, onObjects.forget_app_app]
  exact hoPullback.map_fst _ _ _ (NatTrans.congr_app (uncurry_vertexMaps_comp f) _)
    (NatTrans.congr_app (uncurry_labelPowers_comp f σ h) _)

section Counits

variable {B B' Q Q' : SimplicialObject (SimplicialObject SSet.{w})}

/-- The 2-morphism `e` of `Q` is the counit of an adjunction of the two arrows of the triangle `t`:
up to an isomorphism of composable pairs it is the image of the counit of an adjunction of `B`. -/
def IsCounitOver (p : B ⟶ Q) (t : ((Q _⦋2⦌) _⦋0⦌) _⦋0⦌) (e : HoArrow (Q _⦋1⦌)) : Prop :=
  e.tgt = edgeOf Q t 2 2 ∧
    ∃ (ω : ((B _⦋4⦌) _⦋0⦌) _⦋0⦌) (η ε : HoArrow (B _⦋1⦌)) (W : HoArrow (Q _⦋2⦌))
      (v : HoArrow (Q _⦋1⦌)),
      IsAdjunctionCellOf B ω η ε ∧ W.IsIso ∧
      W.src = ((p.app (op ⦋2⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) (triangleOf B ω 0 1 2) ∧
      W.tgt = t ∧ HoArrow.IsComposite (W.map (Q.δ 1)) e v ∧
      HoArrow.IsComposite (ε.map (p.app (op ⦋1⦌)))
        (W.map (Q.map (SimplexCategory.mkOfLe (2 : Fin 3) 2 le_rfl).op)) v

/-- **Images of counits** are counits. -/
theorem IsCounitOver.map {p : B ⟶ Q} {p' : B' ⟶ Q'} (g : B ⟶ B') (f : Q ⟶ Q')
    (hg : g ≫ p' = p ≫ f) {t : ((Q _⦋2⦌) _⦋0⦌) _⦋0⦌} {e : HoArrow (Q _⦋1⦌)}
    (h : IsCounitOver p t e) :
    IsCounitOver p' (((f.app (op ⦋2⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) t) (e.map (f.app (op ⦋1⦌))) := by
  obtain ⟨htgt, ω, η, ε, W, v, hadj, hW, hs, ht, hv, hε⟩ := h
  refine ⟨?_, _, _, _, W.map (f.app (op ⦋2⦌)), v.map (f.app (op ⦋1⦌)),
    UnitCounitCellOf.map g hadj, hW.map _, ?_, ?_, ?_, ?_⟩
  · rw [HoArrow.tgt_map, htgt]
    exact (edgeOf_map f t 2 2).symm
  · rw [HoArrow.src_map, hs, triangleOf_map]
    exact (congrArg (fun t => ((t.app (op ⦋2⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
      (triangleOf B ω 0 1 2)) hg).symm
  · rw [HoArrow.tgt_map, ht]
  · erw [HoArrow.map_map_op f (SimplexCategory.δ 1) W]
    exact hv.map _
  · rw [HoArrow.map_map_op f (SimplexCategory.mkOfLe (2 : Fin 3) 2 le_rfl) W, HoArrow.map_map,
      ← NatTrans.comp_app, hg, NatTrans.comp_app, ← HoArrow.map_map]
    exact hε.map _

end Counits

/-- The value of a disc at a cut of its circle into two halves, read in a 2-fold Segal space. -/
structure CutData (Y : NUpleSimplicialSpace.{w} 2) where
  /-- The identification of the composite of the values of the halves with the value of the
  circle. -/
  glue : HoArrow (pairLevels Y _⦋1⦌)
  /-- The identification of the source of the 2-morphism with the value of the circle. -/
  side : HoArrow (pairLevels Y _⦋1⦌)
  /-- The 2-morphism. -/
  disc : HoArrow (pairLevels Y _⦋1⦌)
  /-- The values of the halves, as a triangle. -/
  halves : ((pairLevels Y _⦋2⦌) _⦋0⦌) _⦋0⦌

/-- The image of the value of a disc at a cut. -/
def CutData.map {Y Y' : NUpleSimplicialSpace.{w} 2} (f : Y ⟶ Y') (d : CutData Y) : CutData Y' where
  glue := d.glue.map ((pairLevelsMap f).app (op ⦋1⦌))
  side := d.side.map ((pairLevelsMap f).app (op ⦋1⦌))
  disc := d.disc.map ((pairLevelsMap f).app (op ⦋1⦌))
  halves := (((pairLevelsMap f).app (op ⦋2⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) d.halves

/-- The 2-morphism of a disc, read as one out of the composite of the halves of its circle and
followed by some invertible 2-morphism, is the counit of an adjunction between the halves, whose two
objects are indexed by `ι`. -/
def IsCutCounit (ι : Type w) (Y : NUpleSimplicialSpace.{w} 2) (d : CutData Y) : Prop :=
  ∃ u v q e : HoArrow (pairLevels Y _⦋1⦌), HoArrow.IsComposite u d.side d.glue ∧
    HoArrow.IsComposite u d.disc v ∧ q.IsIso ∧ HoArrow.IsComposite v q e ∧
      ∃ a : ι → Y.Obj, IsCounitOver (onObjects.forget Y a) d.halves e

/-- Images of counits at cuts are such counits. -/
theorem IsCutCounit.map {Y Y' : NUpleSimplicialSpace.{w} 2} (f : Y ⟶ Y') {ι : Type w}
    {d : CutData Y} (h : IsCutCounit ι Y d) : IsCutCounit ι Y' (d.map f) := by
  obtain ⟨u, v, q, e, hu, hv, hq, hvq, a, he⟩ := h
  let b : ι → Y'.Obj := fun i => objMap f (a i)
  have hb : ∀ i, objMap f (a i) = b (id i) := fun _ => rfl
  exact ⟨_, _, _, _, hu.map _, hv.map _, hq.map _, hvq.map _, b,
    he.map (onObjects.map f id hb) _ (onObjects.map_forget f id hb)⟩

end StandardForms.AnySize
