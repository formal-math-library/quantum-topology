import Canon.HigherFusion.Ribbon.Proofs.CellMoves
import Canon.Lemmas.Supplements.CobordismAction.PictureBase
import Canon.Lemmas.Supplements.CobordismAction.Proofs.ConstantCells
import Canon.Lemmas.Supplements.CobordismAction.RestrictedPictures

/-!
# Restriction of the parameters of a cell

The framed bordisms with pictures to a restricted cell are those with pictures to the cell and a
lift of the parameters.  Every cell is isomorphic to a restriction of a standard box over a point.
So the space of framed bordisms with pictures does not change when a cell is restricted along an
operator on its parameters.

## Main definitions

* `Supplements.IsCartesianPicture`: the pictures of cells along which pictures on bordisms lift
  with the parameters.

## Main results

* `Supplements.isCartesianPicture_restrictPicture`: restrictions are cartesian.
* `Supplements.IsCartesianPicture.isWeakEquivalence`: cartesian pictures of cells are weak
  equivalences on the bordisms with pictures.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherBord
open HigherCat HigherFusion

noncomputable section

namespace Supplements

variable {J K N : Cell} {l : ℕ}

/-- A picture of cells is cartesian if every bordism with a picture to its target, and with a lift
of the parameters to its source, comes from exactly one with a picture to its source and these
parameters. -/
def IsCartesianPicture (f : Picture J K) : Prop :=
  ∀ ⦃m l : ℕ⦄ ⦃k : Fin 3 → ℕ⦄ (q : PictureTuple K m k l) (θ : Fin (l + 1) →o Fin (J.dim + 1)),
    f.tube.param.comp θ = q.1.1 → ∃! p : PictureTuple J m k l, p.push f = q ∧ p.1.1 = θ

namespace IsCartesianPicture

/-- Cartesian pictures compose. -/
theorem comp {f : Picture J K} {g : Picture K N} (hf : IsCartesianPicture f)
    (hg : IsCartesianPicture g) : IsCartesianPicture (f.comp g) := fun _ _ _ q θ h => by
  obtain ⟨q₁, ⟨rfl, h₁⟩, u₁⟩ := hg q (f.tube.param.comp θ) h
  obtain ⟨p, ⟨rfl, rfl⟩, u⟩ := hf q₁ θ h₁.symm
  refine ⟨p, ⟨PictureTuple.push_comp f g p, rfl⟩, fun p' hp' => u p' ⟨u₁ _ ⟨?_, ?_⟩, hp'.2⟩⟩
  · rw [← PictureTuple.push_comp, hp'.1]
  · exact congrArg f.tube.param.comp hp'.2

/-- Isomorphisms are cartesian. -/
theorem of_iso {J K : PictureCell} (e : J ≅ K) : IsCartesianPicture e.hom := fun _ _ _ q θ h => by
  refine ⟨q.push e.inv, ⟨?_, ?_⟩, fun p hp => ?_⟩
  · exact (PictureTuple.push_comp e.inv e.hom q).symm.trans
      ((congrArg q.push e.inv_hom_id).trans q.push_id)
  · refine (congrArg (OrderHom.comp e.inv.tube.param) h.symm).trans ?_
    exact congrArg (fun f : Picture J.cell J.cell => f.tube.param.comp θ) e.hom_inv_id
  · exact p.push_id.symm.trans ((congrArg p.push e.hom_inv_id).symm.trans
      ((PictureTuple.push_comp e.hom e.inv p).trans (congrArg (·.push e.inv) hp.1)))

end IsCartesianPicture

/-- The inclusion of a restricted cell moves no point of a picture to it. -/
theorem pushPoint_restrictPicture {m : ℕ} {α : Fin (m + 1) →o Fin (J.dim + 1)}
    {θ : Fin (l + 1) →o Fin (m + 1)} {z : PicturePoint l}
    (hz : z.target θ ∈ (J.restrictParam α).tubeSpace) :
    pushPoint (restrictPicture J α) θ z = z := by
  have hU := restrictPicture_U.ge hz
  refine Prod.ext rfl (Prod.ext (Set.indicator_of_mem hU Prod.fst) (ContinuousMap.ext fun t => ?_))
  have h₁ : (restrictPicture J α).frame (z.target θ) t = 1 :=
    congrFun (Set.indicator_of_mem hU (1 : SpacePoint m → unitInterval →
      Matrix (Fin 3) (Fin 3) ℝ)) t
  have h₂ : rotationMatrix (1 : Matrix.rotationGroup 3)⁻¹ = 1 := by
    rw [inv_one]
    rfl
  exact (congrArg₂ (fun A B => A * z.2.2 t * B) h₁ h₂).trans ((mul_one _).trans (one_mul _))

/-- The bordisms with pictures to a restricted cell are those with pictures to the cell and a lift
of the parameters. -/
theorem isCartesianPicture_restrictPicture {m : ℕ} (α : Fin (m + 1) →o Fin (J.dim + 1)) :
    IsCartesianPicture (restrictPicture J α) := by
  have key {n l : ℕ} {k : Fin 3 → ℕ} (p : PictureTuple (J.restrictParam α) n k l) :
      (p.push (restrictPicture J α)).1 = (α.comp p.1.1, p.1.2) := by
    refine Prod.ext rfl (Prod.ext (StableStrTuple.rotate_one _)
      (funext fun β => Set.ext fun z => ?_))
    constructor
    · rintro ⟨z, ⟨hz, -⟩, rfl⟩
      exact (pushPoint_restrictPicture ((p.2 β).mapsTo z hz)).symm ▸ hz
    · intro hz
      have h := (p.2 β).mapsTo z hz
      exact ⟨z, ⟨hz, restrictPicture_U.ge h⟩, pushPoint_restrictPicture h⟩
  rintro n l k ⟨⟨_, q⟩, hq⟩ θ rfl
  refine ⟨⟨(θ, q), fun β => isPicture_restrictParam_iff.2 (hq β)⟩, ⟨Subtype.ext (key _), rfl⟩, ?_⟩
  rintro p ⟨hp, hθ⟩
  have h := congrArg Prod.snd ((key p).symm.trans (congrArg Subtype.val hp))
  exact Subtype.ext (Prod.ext hθ h)

/-- Every cell has a cartesian picture to the standard box with the same numbers of intervals. -/
theorem exists_isCartesianPicture_standard (J : Cell) :
    ∃ g : Picture J (Cell.standard J.len), IsCartesianPicture g := by
  let S := (Cell.standard J.len).restrictParam (OrderHom.const (Fin (J.dim + 1)) 0)
  obtain ⟨u, -⟩ := exists_framedIso_intervalsCell (I := J.I) (I' := S.I)
    (fun i _ _ h s => J.separated i h s) (fun i _ _ h s => S.separated i h s)
  exact ⟨_, (IsCartesianPicture.of_iso (FramedPictureCell.incl.mapIso u)).comp
    (isCartesianPicture_restrictPicture _)⟩

section Spaces

variable {J K : PictureCell} (m : SegalGamma) (P : (Fin 3 → SimplexCategory)ᵒᵖ)

/-- The bordisms with pictures to a cell, composed with a picture of cells, and their parameters. -/
def withParameters (f : J ⟶ K) : ((pictureBord.obj J).obj m).obj P ⟶
    ((pictureBord.obj K).obj m).obj P ⊗ Δ[J.cell.dim] :=
  lift (((pictureBord.map f).app m).app P) (((forgetPicture.app J).app m).app P ≫ snd _ _)

/-- For a cartesian picture to a cell over a point, the bordisms with pictures to its source are the
families of such with pictures to its target. -/
theorem isIso_withParameters {f : J ⟶ K} (hf : IsCartesianPicture f) (hK : K.cell.dim = 0) :
    IsIso (withParameters m P f) := by
  have : ∀ L, IsIso ((withParameters m P f).app L) := fun L => by
    rw [isIso_iff_bijective, Function.bijective_iff_existsUnique]
    rintro ⟨q, s⟩
    have : Subsingleton (Fin (K.cell.dim + 1)) := hK ▸ inferInstanceAs (Subsingleton (Fin 1))
    obtain ⟨p, ⟨h₁, h₂⟩, u⟩ := hf q (baseOperator s) (OrderHom.ext _ _ (Subsingleton.elim _ _))
    refine ⟨p, Prod.ext h₁ ?_, fun p' hp' => u p' ⟨congrArg Prod.fst hp', ?_⟩⟩
    · exact (congrArg (fun θ => SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom θ)) h₂).trans
        (SSet.stdSimplex.objEquiv.symm_apply_apply s)
    · exact congrArg (fun x : (((pictureBord.obj K).obj m).obj P).obj L ×
        (Δ[J.cell.dim] : SSet.{0}).obj L => baseOperator x.2) hp'
  exact NatIso.isIso_of_isIso_app _

variable {m P} in
/-- **Cartesian pictures of cells are weak equivalences on the bordisms with pictures.** -/
theorem IsCartesianPicture.isWeakEquivalence {f : J ⟶ K} (hf : IsCartesianPicture f) :
    IsWeakEquivalence (((pictureBord.map f).app m).app P) := by
  obtain ⟨g, hg⟩ := exists_isCartesianPicture_standard K.cell
  let g' : K ⟶ PictureCell.mk (Cell.standard K.cell.len) := g
  have := isIso_withParameters m P (f := g') hg rfl
  have := isIso_withParameters m P (f := f ≫ g') (hf.comp hg) rfl
  have e : ((pictureBord.map f).app m).app P ≫ withParameters m P g' =
      withParameters m P (f ≫ g') ≫ _ ◁ SSet.stdSimplex.map (pictureParam.map f) := by
    refine NatTrans.ext (funext fun L => ?_)
    apply ConcreteCategory.hom_ext
    intro q
    exact Prod.ext (PictureTuple.push_comp f g q).symm rfl
  exact .of_comp_right (isWeakEquivalence_of_isIso (withParameters m P g'))
    (e ▸ (isWeakEquivalence_of_isIso _).comp ((isWeakEquivalence_stdSimplex_map _).tensor_left _))

end Spaces

end Supplements

end
