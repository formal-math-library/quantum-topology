import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.RigidCells

/-!
# Folded and reversed rigid cells

A rigid algebra stays rigid as a bimodule over itself and its reverse, folded along a curve to the
left or to the right: the rows of the folded algebra are rows of the algebra.  Rigid cells read
backwards in one or both directions are rigid.

## Main results

* `Supplements.IsRigidCell.of_moritaId`
* `Supplements.IsRigidCell.curveVertex`
* `Supplements.IsRigidCell.revLevel`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
open InfinityCat
open Canon (NerveSection relativeNerve SegalGamma MultiSimplex bindingShape bindingPair bindingMap)
open Canon.FoldGrid (fstCollapse bindingShape_len_le_one)
open Canon.MultiSimplex (revOver revHom revHom_pos revHom_neg)
open Canon.Planar (Curve levelIndex rideOver rideFold rideFamily piOver curveVertex)
open Published3.Links.UnderlyingTensors (gammaBase)
open SSet hiding core coreMap

noncomputable section

namespace Supplements

variable {S : Canon.SymmetricMonoidalQuasicategory.{u}} {p p' a l : ℕ}

section Rides

variable (C : Curve (SegalGamma.mk p) (SegalGamma.mk p') ⦋1⦌)

/-- The family of a folded algebra. -/
theorem cellSection_curveVertex (hC : C.IsValid)
    (hgood : Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn 2))
    (x : moritaLevel S p 0 0 _⦋0⦌) :
    cellSection (curveVertex C hC fstCollapse 0 (𝟙 ⦋1⦌) hgood
      (bindingShape_len_le_one le_rfl zero_le_one) x : moritaLevel S p' 1 0 _⦋0⦌) =
      moveSection (cellSection x)
        (rideOver C ((MultiSimplex.firstIndices 2).map fstCollapse) 0 (𝟙 ⦋1⦌))
        (rideFold C ((MultiSimplex.firstIndices 2).map fstCollapse) 0 (𝟙 ⦋1⦌) hC) :=
  rfl

/-- The rows of a folded algebra are rows of the algebra. -/
def rowRideIso (φ : ⦋1⦌ ⟶ ⦋1⦌) :
    pairRow (a := 0) (l := (C.lineObj (φ ≫ 𝟙 ⦋1⦌)).len) (toZeroSimplex _) ≅
      pairRow φ ⋙ rideOver C ((MultiSimplex.firstIndices 2).map fstCollapse) 0 (𝟙 ⦋1⦌) :=
  NatIso.op (NatIso.ofComponents
    (F := rowOver φ ⋙ piOver (rideFamily C
      ((MultiSimplex.firstIndices 2).map fstCollapse) 0 (𝟙 ⦋1⦌)))
    (G := rowOver (l := (C.lineObj (φ ≫ 𝟙 ⦋1⦌)).len) (toZeroSimplex _))
    (fun k => Over.isoMk (pairIso (Iso.refl (C.lineObj (φ ≫ 𝟙 ⦋1⦌))) (Iso.refl k))
      (pair_hom_ext (SimplexCategory.isTerminalZero.hom_ext _ _)
        (SimplexCategory.isTerminalZero.hom_ext _ _)))
    fun f => Over.OverMorphism.ext (pair_hom_ext
      ((Category.comp_id _).trans ((C.lineMap_id _).trans (Category.id_comp _).symm))
      ((Category.comp_id f).trans (Category.id_comp f).symm)))

end Rides

section Reversals

variable (τ : Fin 2 → Bool)

/-- The renumbering of the cells read backwards. -/
def revIndexMap (q : SegalGamma) (K : MultiSimplex 2) :
    (revOver τ K).op ⋙ (Over.forget K).op ⋙ levelIndex q 2 ⟶
      (Over.forget K).op ⋙ levelIndex q 2 where
  app d := SegalGamma.smash.map (X := (q, _)) (Y := (q, _))
    (𝟙 q, (SegalGamma.revCells τ).app (op d.unop.left))
  naturality d d' f := by
    show SegalGamma.smash.map _ ≫ SegalGamma.smash.map _ =
      SegalGamma.smash.map _ ≫ SegalGamma.smash.map _
    rw [← SegalGamma.smash.map_comp, ← SegalGamma.smash.map_comp]
    refine congrArg SegalGamma.smash.map
      (Prod.ext ?_ ((SegalGamma.revCells τ).naturality f.unop.left.op))
    simp

/-- The family of a cell read backwards. -/
theorem cellSection_revLevel (σ : Fin 3 → Bool) (hσ : σ (Fin.last 2) = false)
    (x : moritaLevel S p a 0 _⦋0⦌) :
    cellSection ((S.revLevel σ hσ _ _).app _ x : moritaLevel S p a 0 _⦋0⦌) =
      moveSection (cellSection x) (revOver (σ ∘ Fin.castSucc) (bindingPair a 0)).op
        (revIndexMap (σ ∘ Fin.castSucc) _ _) :=
  rfl

/-- A chain, read backwards if the first direction is. -/
abbrev revChain (φ : ⦋l⦌ ⟶ ⦋a⦌) : ⦋l⦌ ⟶ ⦋a⦌ := if τ 0 then SimplexCategory.rev.map φ else φ

/-- The maps along a row keep the chain, also when they are read backwards. -/
theorem revHom_rowIndex_map_zero {k k' : SimplexCategory} (g : k ⟶ k') :
    revHom τ ((rowIndex l).map g) 0 = 𝟙 ⦋l⦌ := by
  show (if τ 0 then SimplexCategory.rev.map (𝟙 ⦋l⦌) else 𝟙 ⦋l⦌) = 𝟙 ⦋l⦌
  split_ifs
  · exact SimplexCategory.rev.map_id _
  · rfl

/-- The rows of a cell read backwards in the first direction or not at all. -/
def revRowIso (φ : ⦋l⦌ ⟶ ⦋a⦌) (h₁ : ¬ τ 1 = true) :
    pairRow (revChain τ φ) ≅ pairRow φ ⋙ (revOver τ (bindingPair a 0)).op :=
  NatIso.op (NatIso.ofComponents (F := rowOver φ ⋙ revOver τ (bindingPair a 0))
    (G := rowOver (revChain τ φ))
    (fun _ => Over.isoMk (pairIso (Iso.refl _) (Iso.refl _))
      (pair_hom_ext (Category.id_comp (revChain τ φ)) (SimplexCategory.isTerminalZero.hom_ext _ _)))
    fun g => Over.OverMorphism.ext (pair_hom_ext
      ((Category.comp_id _).trans
        ((revHom_rowIndex_map_zero τ g).trans (Category.id_comp _).symm))
      ((Category.comp_id _).trans ((revHom_neg τ ((rowIndex l).map g) h₁).trans
        (Category.id_comp g).symm))))

/-- The rows of a cell read backwards in the second direction are rows read backwards. -/
def revRowIso' (φ : ⦋l⦌ ⟶ ⦋a⦌) (h₁ : τ 1 = true) :
    SimplexCategory.rev.op ⋙ pairRow (revChain τ φ) ≅
      pairRow φ ⋙ (revOver τ (bindingPair a 0)).op :=
  NatIso.op (NatIso.ofComponents (F := rowOver φ ⋙ revOver τ (bindingPair a 0))
    (G := SimplexCategory.rev ⋙ rowOver (revChain τ φ))
    (fun _ => Over.isoMk (pairIso (Iso.refl _) (Iso.refl _))
      (pair_hom_ext (Category.id_comp (revChain τ φ)) (SimplexCategory.isTerminalZero.hom_ext _ _)))
    fun g => Over.OverMorphism.ext (pair_hom_ext
      ((Category.comp_id _).trans
        ((revHom_rowIndex_map_zero τ g).trans (Category.id_comp _).symm))
      ((Category.comp_id _).trans ((revHom_pos τ ((rowIndex l).map g) h₁).trans
        (Category.id_comp (SimplexCategory.rev.map g)).symm))))

end Reversals

variable {V W : SSet.{u}} {h : relativeNerve S.diagram ⟶ V} {w : W ⟶ V}
  (H : HasGeneratedLifts (gammaBase S.diagram) h w)

include H

namespace IsRigidCell

/-- An algebra is rigid if its identity is. -/
theorem of_moritaId {x : moritaLevel S 1 0 0 _⦋0⦌} (hx : IsRigidCell h w (moritaId x)) :
    IsRigidCell h w x := by
  let g : bindingShape 0 0 ⟶ bindingShape 1 0 := bindingMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 _)
  have e : (Prod.mkHom (𝟙 (SegalGamma.mk 1)) fstCollapse.op ≫
      Prod.mkHom (𝟙 (SegalGamma.mk 1)) g.op :
      (SegalGamma.mk 1, op (bindingShape 0 0)) ⟶ _) = 𝟙 _ :=
    Prod.ext (Category.id_comp _) (Quiver.Hom.unop_inj (funext fun i => match i with
      | 0 => SimplexCategory.isTerminalZero.hom_ext _ _
      | 1 => SimplexCategory.isTerminalZero.hom_ext _ _
      | 2 => SimplexCategory.isTerminalZero.hom_ext _ _))
  have h₁ := hx.map H (𝟙 _) g
  have h₂ : S.restrictPoint g (moritaId x) = x := by
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
      ((congrArg (S.moritaGamma 2).map e).trans ((S.moritaGamma 2).map_id _)) (op ⦋0⦌)) x)
    rw [(S.moritaGamma 2).map_comp]
    rfl
  exact h₂ ▸ h₁

/-- Rigid cells read backwards are rigid. -/
theorem revLevel {x : moritaLevel S p a 0 _⦋0⦌} (hx : IsRigidCell h w x) (σ : Fin 3 → Bool)
    (hσ : σ (Fin.last 2) = false) :
    IsRigidCell h w ((S.revLevel σ hσ _ _).app _ x : moritaLevel S p a 0 _⦋0⦌) := fun φ => by
  rw [cellSection_revLevel]
  refine HasRigidRow.move H _ ?_
  by_cases h₁ : (σ ∘ Fin.castSucc) (1 : Fin 2) = true
  · exact ((hx (revChain (σ ∘ Fin.castSucc) φ)).reverse H.isCoCartesianFibration).of_iso
      (revRowIso' _ φ h₁)
  · exact (hx (revChain (σ ∘ Fin.castSucc) φ)).of_iso (revRowIso _ φ h₁)

/-- Rigid algebras stay rigid when they are folded along curves. -/
theorem curveVertex [Quasicategory V] {x : moritaLevel S p 0 0 _⦋0⦌} (hx : IsRigidCell h w x)
    (C : Curve (SegalGamma.mk p) (SegalGamma.mk p') ⦋1⦌) (hC : C.IsValid)
    (hgood : Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn 2)) :
    IsRigidCell h w (curveVertex C hC fstCollapse 0 (𝟙 ⦋1⦌) hgood
      (bindingShape_len_le_one le_rfl zero_le_one) x : moritaLevel S p' 1 0 _⦋0⦌) := fun φ => by
  rw [cellSection_curveVertex]
  exact HasRigidRow.move H _ ((hx.hasRigidRow H (toZeroSimplex _)).of_iso (rowRideIso C φ))

end IsRigidCell

end Supplements

end
