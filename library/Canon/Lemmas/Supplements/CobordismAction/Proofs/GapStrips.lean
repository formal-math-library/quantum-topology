import Canon.Lemmas.Supplements.CobordismAction.Proofs.GapBoxes
import Canon.Lemmas.Supplements.CobordismAction.Proofs.StandardBox
import Canon.Lemmas.Supplements.CobordismAction.StripBox

/-!
# The box of a standard cell and its strips

The box of a standard cell, a framed bordism with a picture, consists of its parts over the gaps of
the first two directions, and such a part is joined to a round strip with a chain of strands and
beads.

## Main definitions

* `Supplements.stripSelection len`: the cuts of the inner part of a round strip.

## Main results

* `Supplements.areAttached_box_iff_strips`: **the box of a standard cell is attached to the
  bordisms without a picture exactly when the strips of its gaps are.**
-/

open CategoryTheory Opposite HigherCat HigherBord HigherFusion CobordismSingularities
open CobordismLow.Local
open CobordismLow.Slices (elementMap)

noncomputable section

namespace Supplements

/-- Parts of framed bordisms with pictures. -/
theorem boxPart_eq_reindex {J : Cell} {c c' : Fin 3 → SimplexCategory}
    (v : ∀ i, Fin ((c' i).len + 1) ↪o Fin ((c i).len + 1))
    (x : PictureTuple J 1 (fun i => (c i).len) 0) :
    boxPart (X := Functor.uncurry.obj (pictureGamma J)) v x =
      x.reindex fun i => (v i).toOrderHom := by
  exact ConcreteCategory.congr_hom (NatTrans.congr_app ((congrArg (Functor.uncurry.obj
    (pictureGamma J)).map (faceHom_refl v (fun i => .mk (v i).toOrderHom) fun _ _ => rfl)).trans
      (uncurry_map_vertexIndex _ _ _)) (op (.mk 0))) x

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {len : Fin 3 → ℕ}

/-- The cuts of a strip with a chain of strands and beads. -/
def stripSelection (len : Fin 3 → ℕ) :
    ∀ i, Fin ((chainIndex len i).len + 1) →o Fin (roundLength (len 2) i + 1)
  | 0 => ⟨(![1, 2] : Fin 2 → Fin 4), Fin.monotone_iff_le_succ.2 (by simp)⟩
  | 1 => ⟨(![1, 2] : Fin 2 → Fin 3), Fin.monotone_iff_le_succ.2 (by simp)⟩
  | 2 => .id

/-- The inner intervals are selected. -/
theorem isInnerSelection_stripSelection : IsInnerSelection (stripSelection len) :=
  ⟨le_refl (1 : Fin 4), le_refl (2 : Fin 4), one_ne_zero (α := Fin 3)⟩

/-- **The box of a standard cell** is attached to the bordisms with the empty picture exactly when
the strips over its gaps are. -/
theorem areAttached_box_iff_strips (hC : IsTarget C) :
    AreAttached C (Functor.uncurry.map (emptyPicture.app (PictureCell.mk (Cell.standard len))))
        (part (loopedFaces (Set.Iic (1 : Fin 3)) fun i => .mk (len i))).ι
        (fun _ : PUnit => elementMap (standardBox len)) ↔
      AreAttached C (Functor.uncurry.map (emptyPicture.app (PictureCell.mk (Cell.standard len))))
        (part (loopedFaces (Set.Iic (1 : Fin 3)) (chainIndex len))).ι
          fun g : Fin (len 0) × Fin (len 1) =>
            elementMap (F := Functor.uncurry.obj (pictureGamma (Cell.standard len)))
              (d := Index.mk 1 (chainIndex len))
              (roundStrip g.1.2 g.2.2 isInnerSelection_stripSelection) := by
  obtain ⟨s, hs⟩ := exists_comp_emptyPicture (standardBox len)
  let T := Functor.uncurry.obj (pictureBord.obj (PictureCell.mk (Cell.standard len)))
  refine (areAttached_iff_gaps (S' := T) hC hs).trans (areAttached_iff_of_π₀ (S' := T) hC
    (fun p f hf => exists_emptyPicture_eq _ f hf p) fun g => ?_)
  refine Eq.trans ?_ (π₀_roundStrip g.1.2 g.2.2 isInnerSelection_stripSelection
    (e := fun i => (gapVertices g i).toOrderHom) ?_).symm
  · exact congrArg _ (boxPart_eq_reindex _ _)
  · exact ⟨Fin.forall_fin_two.2 ⟨rfl, rfl⟩, Fin.forall_fin_two.2 ⟨rfl, rfl⟩, rfl⟩

end Supplements

end
