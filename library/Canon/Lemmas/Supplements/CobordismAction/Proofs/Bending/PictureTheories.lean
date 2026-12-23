import Canon.Lemmas.Supplements.CobordismAction.Proofs.Bending.PairClasses
import Canon.Lemmas.Supplements.CobordismAction.Proofs.Bending.StrandFaces

/-!
# Theories on framed bordisms with empty pictures

A framed bordism is a constant family over the parameters of a cell.  So a theory on the families
gives one on the framed bordisms.

## Main definitions

* `Supplements.constantFamily J`: framed bordisms as constant families.

## Main results

* `Supplements.exists_theory_pointValue_eq`: the theory on the framed bordisms.
* `Supplements.emptyPictures_roundPlane`: the faces of a round strand without the strand.
-/

open CategoryTheory Simplicial Opposite
open CobordismLow.Local (Index Diagram)
open HigherBord HigherFusion
open Canon (mapSpace)

noncomputable section

namespace Supplements

variable {J : PictureCell} {M : Diagram 3}

/-- The constant family of a framed bordism over the parameters of a cell. -/
def constantFamily (J : PictureCell) : PBordFrGamma 3 3 ⟶ baseBord.obj J where
  app m :=
    { app := fun _ =>
        { app := fun L => TypeCat.ofHom fun q : FramedTuple m _ L.unop.len =>
            (q, SSet.stdSimplex.objEquiv.symm (L.unop.const ⦋J.cell.dim⦌ 0))
          naturality := fun _ _ _ => rfl }
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

/-- **A theory on the framed bordisms in families** gives one on the framed bordisms. -/
theorem exists_theory_pointValue_eq
    (z : (mapSpace (Functor.uncurry.obj (baseBord.obj J)) M) _⦋0⦌) :
    ∃ f : PBordFrGamma 3 3 ⟶ Functor.curry.obj M, ∀ (m : ℕ) (K : (Fin 3 → SimplexCategory)ᵒᵖ)
      (x : (((PBordFrGamma 3 3).obj m).obj K) _⦋0⦌),
        ((f.app m).app K).app (op ⦋0⦌) x =
          pointValue (d := (m, K)) z ((((constantFamily J).app m).app K).app (op ⦋0⦌) x) := by
  obtain ⟨u, rfl⟩ := mapSpace.ofHom_surjective z
  exact ⟨constantFamily J ≫ Functor.currying.unitIso.hom.app _ ≫ Functor.curry.map u,
    fun _ _ _ => rfl⟩

/-- The strand at cuts that it misses is the framed plane with the empty picture. -/
theorem emptyPictures_roundPlane {len : Fin 3 → ℕ} {a b : ℕ} (ha : a < len 0) (hb : b < len 1)
    {K : Fin 3 → SimplexCategory} {g : ∀ i, Fin ((K i).len + 1) →o Fin (roundLength (len 2) i + 1)}
    (hg : IsRoundSelection g) (h : MissesStrand g) :
    ((emptyPictures len).app (Index.mk 1 K)).app (op ⦋0⦌)
      ((((constantFamily (PictureCell.mk (Cell.standard len))).app (1 : ℕ)).app (op K)).app (op ⦋0⦌)
        (roundPlane 0 hg)) = roundStrand ha hb hg :=
  (roundStrand_eq_empty ha hb hg h).symm

end Supplements
