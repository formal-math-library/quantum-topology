import Canon.Lemmas.Supplements.CobordismAction.PictureBase
import Canon.Lemmas.Supplements.CobordismAction.Proofs.BallElements
import Canon.Lemmas.Supplements.CobordismAction.RoundStrand

/-!
# Faces of a round strand

The strand in the plane with the round times is a simplex of the diagram of framed bordisms with
pictures.  Its faces are the same strand at fewer cuts.  Those that the strand misses are framed
bordisms with empty pictures, and so is the second side of the annulus.

## Main definitions

* `Supplements.emptyPictures len`: the framed bordisms with empty pictures, as a subdiagram.

## Main results

* `Supplements.map_roundStrand`, `Supplements.map_roundSides`: the faces.
* `Supplements.exists_emptyPicture_eq_map_roundStrand`,
  `Supplements.exists_emptyPicture_eq_map_roundSides`: those with empty pictures.
-/

open CategoryTheory Simplicial Opposite
open CobordismLow.Local (Index)
open HigherBord HigherFusion

noncomputable section

namespace Supplements

variable {len : Fin 3 → ℕ} {a b : ℕ} (ha : a < len 0) (hb : b < len 1)
  {K : Fin 3 → SimplexCategory} {d : Index 3}
  {g : ∀ i, Fin ((K i).len + 1) →o Fin (roundLength (len 2) i + 1)}

/-- The framed bordisms in the diagram of framed bordisms with pictures to a standard cell. -/
abbrev emptyPictures (len : Fin 3 → ℕ) :
    Functor.uncurry.obj (baseBord.obj (PictureCell.mk (Cell.standard len))) ⟶ pictureDiagram len :=
  Functor.uncurry.map (emptyPicture.app (PictureCell.mk (Cell.standard len)))

/-- The strand at fewer cuts is a face. -/
theorem map_roundStrand {K' : Fin 3 → SimplexCategory} (f : Index.mk 1 K ⟶ Index.mk 1 K')
    (h : f.1.hom.toFun 1 = 1) (hg : IsRoundSelection g) :
    ((pictureDiagram len).map f).app (op ⦋0⦌) (roundStrand ha hb hg) =
      roundStrand ha hb (hg.comp fun i => (f.2.unop i).toOrderHom) := by
  have e : f.1.hom.toFun = id := funext fun x => match x with
    | 0 => f.1.hom.map_point
    | 1 => h
  refine Eq.trans ?_ (roundStrand_reindex ha hb _ hg)
  change ((roundStrand ha hb hg).gamma f.1.hom.toFun).reindex _ = _
  rw [e, PictureTuple.gamma_id]

/-- The two sides together are a face of the strand. -/
theorem map_roundSides {K' : Fin 3 → SimplexCategory} (f : Index.mk 2 K ⟶ Index.mk 1 K')
    (h₁ : f.1.hom.toFun 1 = 1) (h₂ : f.1.hom.toFun 2 = 1) (hg : IsInnerSelection g) :
    ((pictureDiagram len).map f).app (op ⦋0⦌) (roundSides ha hb hg) =
      roundStrand ha hb (hg.isRoundSelection.comp fun i => (f.2.unop i).toOrderHom) := by
  refine Eq.trans ?_ (roundStrand_reindex ha hb _ hg.isRoundSelection)
  change ((roundSides ha hb hg).gamma f.1.hom.toFun).reindex _ = _
  rw [roundSides_gamma ha hb hg h₁ h₂]

/-- A bordism with the empty picture. -/
theorem exists_emptyPicture_eq_empty {l : SimplexCategoryᵒᵖ}
    (θ : Fin (l.unop.len + 1) →o Fin ((Cell.standard len).dim + 1))
    (p : FramedTuple d.1 (fun i => (d.2.unop i).len) l.unop.len) :
    ∃ y, ((emptyPictures len).app d).app l y = PictureTuple.empty (Cell.standard len) θ p :=
  ⟨(p, SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom θ)), rfl⟩

/-- The faces of the strand which it misses. -/
theorem exists_emptyPicture_eq_map_roundStrand (f : Index.mk 1 K ⟶ d) (hg : IsRoundSelection g)
    (h : MissesStrand fun i => (g i).comp (f.2.unop i).toOrderHom) :
    ∃ y, ((emptyPictures len).app d).app (op ⦋0⦌) y =
      ((pictureDiagram len).map f).app (op ⦋0⦌) (roundStrand ha hb hg) := by
  have e : ((pictureDiagram len).map f).app (op ⦋0⦌) (roundStrand ha hb hg) =
      ((roundStrand ha hb hg).reindex fun i => (f.2.unop i).toOrderHom).gamma f.1.hom.toFun :=
    (PictureTuple.gamma_reindex _ _ _).symm
  rw [e, roundStrand_reindex, roundStrand_eq_empty ha hb _ h, PictureTuple.gamma_empty]
  exact exists_emptyPicture_eq_empty _ _

/-- The faces of the two sides without the first one. -/
theorem exists_emptyPicture_eq_map_roundSides (f : Index.mk 2 K ⟶ d) (hg : IsInnerSelection g)
    (h : f.1.hom.toFun 1 = 0) :
    ∃ y, ((emptyPictures len).app d).app (op ⦋0⦌) y =
      ((pictureDiagram len).map f).app (op ⦋0⦌) (roundSides ha hb hg) := by
  obtain ⟨p, hp⟩ := roundSides_gamma_eq_empty ha hb hg (m := d.1) (f := f.1.hom.toFun) h
  have e : ((pictureDiagram len).map f).app (op ⦋0⦌) (roundSides ha hb hg) =
      ((roundSides ha hb hg).gamma f.1.hom.toFun).reindex fun i => (f.2.unop i).toOrderHom := rfl
  rw [e, hp, PictureTuple.reindex_empty]
  exact exists_emptyPicture_eq_empty _ _

end Supplements
