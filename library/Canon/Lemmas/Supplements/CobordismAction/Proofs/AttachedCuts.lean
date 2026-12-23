import Canon.Lemmas.Supplements.CobordismAction.Proofs.AttachedCells
import Canon.Lemmas.Supplements.CobordismAction.Proofs.EmptyPictureCut
import Canon.Lemmas.Supplements.CobordismAction.Proofs.FillCut
import Canon.Lemmas.Supplements.CobordismAction.Proofs.SquareComparison
import Canon.Lemmas.Supplements.CobordismAction.Proofs.StrataInclusion

/-!
# Cells attached to bordisms with empty pictures

The map that cuts the strands and beads out of the pictures to a standard cell has a retraction up
to homotopy.  So cells are attached to the bordisms with empty pictures as soon as their images are
attached to the bordisms without strands and beads.

## Main results

* `Supplements.areAttached_of_cut`: a criterion for attached cells.
-/

open CategoryTheory MonoidalCategory Simplicial HigherCat HigherFusion CobordismSingularities
open HigherBord (PBordFrGamma)
open CobordismLow.Local
open CobordismProgram.Retract (IsEquivFor isEquivFor_comp_congr)

noncomputable section

namespace Supplements

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {len : Fin 3 → ℕ}

/-- Up to equivalence the families of bordisms over a simplex are the bordisms. -/
theorem isLocal_familyBordism (d : ℕ) : IsLocal (Functor.uncurry.map (familyBordism d)) :=
  isLocal_of_levelwise fun _ =>
    FurtherNotions.HomotopyFunctionComplex.isWeakEquivalence_fst_stdSimplex _ d

variable (len) in
/-- Cutting the strands and beads out of the bordisms with empty pictures. -/
def emptyCut : Functor.uncurry.obj (baseBord.obj (PictureCell.mk (Cell.standard len))) ⟶
    ((gapDatum len).strataUpTo 1).toDiagram :=
  Functor.uncurry.map (emptyPicture.app (PictureCell.mk (Cell.standard len)) ≫
    (cutSpread len).atVertex 1 ≫ forgetPicture.app (PictureCell.mk (Cell.standard len)) ≫
      familyBordism _) ≫ strandBase _ _

/-- Nothing is cut out of the bordisms with empty pictures. -/
theorem emptyCut_ι : emptyCut len ≫ ((gapDatum len).strataUpTo 1).ι =
    Functor.uncurry.map (emptyPicture.app (PictureCell.mk (Cell.standard len))) ≫
      Functor.uncurry.map (cutModel len).cut := by
  refine Eq.trans ?_ ((congrArg Functor.uncurry.map emptyPicture_cut.symm).trans
    (Functor.uncurry.map_comp (emptyPicture.app (PictureCell.mk (Cell.standard len))) _))
  exact (Functor.uncurry.map_comp _ ((gapDatum len).baseInclusion PUnit.unit)).symm

/-- Cutting strands and beads out of the bordisms with empty pictures is an equivalence. -/
theorem isEquivFor_emptyCut (hC : IsTarget C) : IsEquivFor C (emptyCut len) := by
  refine IsEquivFor.comp ?_ (.of_isLocal (isLocal_strandBase _ _) hC)
  have h := (cutSpread len).areNaturallyHomotopic_comp
    (emptyPicture.app (PictureCell.mk (Cell.standard len)))
    (forgetPicture.app (PictureCell.mk (Cell.standard len)) ≫ familyBordism _)
  have h' := isEquivFor_comp_congr hC (𝟙 _) h
  rw [Category.id_comp, Category.id_comp] at h'
  refine h'.1 ?_
  have h₀ : (cutSpread len).atVertex 0 = 𝟙 _ :=
    PictureMotion.atVertex_eq fun _ _ _ q => spreadMotion_zero _ _ q
  have h₁ : emptyPicture.app (PictureCell.mk (Cell.standard len)) ≫ (cutSpread len).atVertex 0 ≫
      forgetPicture.app (PictureCell.mk (Cell.standard len)) ≫ familyBordism _ =
        familyBordism _ := by
    rw [h₀]
    rfl
  exact (congrArg (fun f => IsEquivFor C (Functor.uncurry.map f)) h₁).mpr
    (.of_isLocal (isLocal_familyBordism _) hC)

/-- **Cells are attached to the bordisms with empty pictures** as soon as their images, after the
strands and beads are cut out, are attached to the bordisms without strands and beads. -/
theorem areAttached_of_cut (hC : IsTarget C) {J : Type} {O D : Diagram 3} {i : O ⟶ D} [Mono i]
    {a : J → (D ⟶ Functor.uncurry.obj (pictureGamma (Cell.standard len)))}
    {s : J → (O ⟶ Functor.uncurry.obj (baseBord.obj (PictureCell.mk (Cell.standard len))))}
    (hs : ∀ j, s j ≫ Functor.uncurry.map
      (emptyPicture.app (PictureCell.mk (Cell.standard len))) = i ≫ a j)
    (h : AreAttached C ((gapDatum len).strataUpTo 1).ι i
      fun j => a j ≫ Functor.uncurry.map (cutModel len).cut) :
    AreAttached C (Functor.uncurry.map (emptyPicture.app (PictureCell.mk (Cell.standard len))))
      i a := by
  have hid : ∀ X : Diagram 3, IsEquivFor C (𝟙 X) := fun X => .of_isLocal (isLocal_of_isIso _) hC
  let r := Functor.uncurry.map (emptyPicture.app (PictureCell.mk (Cell.standard len)))
  let f : Functor.uncurry.obj (pictureGamma (Cell.standard len)) ⟶ _ :=
    Functor.uncurry.map (cutModel len).cut
  have hs' : ∀ j, (s j ≫ emptyCut len) ≫ ((gapDatum len).strataUpTo 1).ι = i ≫ a j ≫ f := fun j =>
    (Category.assoc _ _ _).trans ((congrArg (s j ≫ ·) emptyCut_ι).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) (hs j)).trans (Category.assoc _ _ _))))
  refine ⟨s, hs, isCocartesianFor_of_retract hC (sigma_hom_ext hs) f
    (Functor.uncurry.map (fillStrands len)) ?_ ?_⟩
  · exact (congrArg (IsEquivFor C) (Functor.uncurry.map_comp _ _)).mp
      (isEquivFor_cut_fillStrands hC)
  · refine (isCocartesianFor_iff_of_isEquivFor (hid _) (isEquivFor_emptyCut hC) (hid _) (hid _)
      ?_ ?_ ?_ ?_ ?_ ?_).2 (h.isCocartesianFor hs')
    · exact sigma_hom_ext fun _ => rfl
    · rfl
    · exact (Category.comp_id _).trans emptyCut_ι.symm
    · exact sigma_hom_ext fun _ => rfl
    · exact sigma_hom_ext fun j => congrArg (· ≫ f) (hs j)
    · exact sigma_hom_ext hs'

end Supplements

end
