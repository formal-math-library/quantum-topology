import Canon.ClassicalLanglands.ConnectionFamily
import Canon.Lemmas.ClassicalLanglands.DiagonalNeighbourhood.BaseChange

/-!
# A family of connections is a connection over the parameters

For `X` and `S` over `B`, with `X` separated, a torsor on `X × S` with a connection along `X` is a
torsor with connection on `X_S` over `S` under the base change of the group.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open AlgebraicGeometry.Scheme.diagonalNeighbourhood
open scoped CategoryTheory.Obj

namespace SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor

open _root_.AlgebraicGeometry

variable {B : Scheme.{u}} {X : Over B} (S : Over B)

/-- The base change of `X` is separated. -/
instance isSeparated_pullback_hom [IsSeparated X.hom] :
    IsSeparated ((Over.pullback S.hom).obj X).hom :=
  inferInstanceAs (IsSeparated (pullback.snd X.hom S.hom))

variable (X) in
/-- `X × S` over `B` is `X_S`. -/
def familyIso : (Over.map S.hom).obj ((Over.pullback S.hom).obj X) ≅ X ⊗ S :=
  Over.isoMk (Iso.refl _) ((Category.id_comp _).trans pullback.condition)

variable {S}

variable [IsSeparated X.hom]

variable (X S) in
/-- The neighbourhood of the diagonal of `X_S` over `S` is that of `X`, times `S`. -/
theorem exists_neighbourhoodMap :
    ∃ v : (Over.map S.hom).obj (firstOver ((Over.pullback S.hom).obj X)) ⟶ firstOver X ⊗ S,
      v ≫ firstFst X ▷ S = (Over.map S.hom).map (firstFst _) ≫ (familyIso X S).hom ∧
      v ≫ firstSnd X ▷ S = (Over.map S.hom).map (firstSnd _) ≫ (familyIso X S).hom ∧
      (Over.map S.hom).map (firstDiag ((Over.pullback S.hom).obj X)) ≫ v =
        (familyIso X S).hom ≫ firstDiag X ▷ S ∧ IsIso v := by
  let X' := (Over.pullback S.hom).obj X
  have h : IsPullback (pullback.fst X.hom S.hom) X'.hom X.hom S.hom :=
    IsPullback.of_hasPullback _ _
  obtain ⟨v₀, hv, hsnd, hdiag⟩ := exists_isPullback_fst h 1
  have hw : v₀ ≫ (firstOver X).hom = (firstOver X').hom ≫ S.hom := by
    change v₀ ≫ Scheme.diagonalNeighbourhood.fst X.hom 1 ≫ X.hom =
      (Scheme.diagonalNeighbourhood.fst X'.hom 1 ≫ X'.hom) ≫ S.hom
    rw [reassoc_of% hv.w, h.w, Category.assoc]
  let q₁ : (Over.map S.hom).obj (firstOver X') ⟶ firstOver X := Over.homMk v₀ hw
  let q₂ : (Over.map S.hom).obj (firstOver X') ⟶ S := Over.homMk (firstOver X').hom rfl
  refine ⟨CartesianMonoidalCategory.lift q₁ q₂, ?_, ?_, ?_, ?_⟩
  · apply CartesianMonoidalCategory.hom_ext
    · rw [lift_whiskerRight, lift_fst]
      exact Over.OverMorphism.ext (hv.w.trans (congrArg (· ≫ _) (Category.comp_id _).symm))
    · rw [lift_whiskerRight, lift_snd]
      exact Over.OverMorphism.ext (congrArg (· ≫ X'.hom) (Category.comp_id _).symm)
  · apply CartesianMonoidalCategory.hom_ext
    · rw [lift_whiskerRight, lift_fst]
      exact Over.OverMorphism.ext (hsnd.trans (congrArg (· ≫ _) (Category.comp_id _).symm))
    · rw [lift_whiskerRight, lift_snd]
      exact Over.OverMorphism.ext ((condition X'.hom 1).trans
        (congrArg (· ≫ X'.hom) (Category.comp_id _).symm))
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.assoc, whiskerRight_fst]
      exact Over.OverMorphism.ext (hdiag.trans
        (congrArg (· ≫ Scheme.diagonalNeighbourhood.diag X.hom 1)
        (Category.id_comp _).symm) |>.trans (Category.assoc _ _ _))
    · rw [Category.assoc, lift_snd, Category.assoc, whiskerRight_snd]
      exact Over.OverMorphism.ext ((diag_fst_assoc X'.hom 1 X'.hom).trans
        (Category.id_comp _).symm)
  · have hpb : IsPullback v₀ (firstOver X').hom (firstOver X).hom S.hom := hv.paste_vert h
    have : IsIso ((Over.forget B).map (CartesianMonoidalCategory.lift q₁ q₂)) := by
      rw [show (Over.forget B).map (CartesianMonoidalCategory.lift q₁ q₂) =
        hpb.isoPullback.hom from pullback.hom_ext
        ((congrArg CommaMorphism.left (lift_fst q₁ q₂)).trans hpb.isoPullback_hom_fst.symm)
        ((congrArg CommaMorphism.left (lift_snd q₁ q₂)).trans hpb.isoPullback_hom_snd.symm)]
      exact hpb.isoPullback.isIso_hom
    exact isIso_of_reflects_iso _ (Over.forget B)

end SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor
