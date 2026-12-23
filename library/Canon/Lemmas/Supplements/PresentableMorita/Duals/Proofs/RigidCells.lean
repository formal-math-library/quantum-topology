import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.Carriers
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.CellRows
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.ClosedArrows

/-!
# Rigid cells of Morita categories

A cell of the Morita category of the algebras with two multiplications in a symmetric monoidal
quasicategory is a family of objects indexed by pairs of simplices.  An edge in the first direction
gives a row, a simplicial object: a bimodule, with its second multiplication.  Over a fibration with
generated lifts the objects of a row form a monoidal infinity-category.  The cell is rigid if these
are.  Rigidity passes along all maps of cells, and it is a property of path components.

## Main definitions

* `Supplements.cellSection`: the family of objects of a cell.
* `Supplements.IsRigidCell`: all rows over edges are rigid.
* `Supplements.rigidArrows`: the path components of the rigid 1-morphisms.

## Main results

* `Supplements.IsRigidCell.map`
* `Supplements.IsRigidCell.of_segal`
* `Supplements.mk_mem_rigidArrows_iff`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
open InfinityCat
open Canon (NerveSection relativeNerve SegalGamma MultiSimplex bindingShape bindingPair bindingMap)
open Canon.Planar (levelIndex)
open Published3.Links.UnderlyingTensors (gammaBase)
open SSet hiding core coreMap

noncomputable section

namespace Supplements

variable {S : Canon.SymmetricMonoidalQuasicategory.{u}} {p a l : ℕ}

/-- An algebra over maps of multi-simplices, as a section of the diagram on Segal's category. -/
def gammaSection {m : ℕ} {q : SegalGamma} {K : MultiSimplex m}
    (s : NerveSection (nerveMap (Over.forget K).op) ((S.gridDiagram m).obj q)) :
    NerveSection (nerveMap ((Over.forget K).op ⋙ levelIndex q m)) S.diagram :=
  NerveSection.ofComp (q := nerveMap (Over.forget K).op) (G₀ := levelIndex q m) (F := S.diagram) s

/-- The section of the diagram on Segal's category that a cell is. -/
def cellSection (x : moritaLevel S p a 0 _⦋0⦌) : NerveSection
    (nerveMap ((Over.forget (bindingPair a 0)).op ⋙ levelIndex (SegalGamma.mk p) 2)) S.diagram :=
  gammaSection (x.1.atVertex 0 0)

/-- The image of a cell, as a section. -/
theorem cellSection_map {p' a' : ℕ} (f : SegalGamma.mk p ⟶ SegalGamma.mk p')
    (g : bindingShape a' 0 ⟶ bindingShape a 0) (x : moritaLevel S p a 0 _⦋0⦌) :
    cellSection (((S.moritaGamma 2).map (Prod.mkHom f g.op)).app _ x : moritaLevel S p' a' 0 _⦋0⦌) =
      moveSection (cellSection x) (Over.map ((MultiSimplex.firstIndices 2).map g)).op
        (Functor.whiskerLeft (Over.forget (bindingPair a' 0)).op (levelIndexMap f 2)) := by
  exact congrArg (fun s => moveSection (gammaSection s)
      (Over.map ((MultiSimplex.firstIndices 2).map g)).op
      (Functor.whiskerLeft (Over.forget (bindingPair a' 0)).op (levelIndexMap f 2)))
    (congrArg (x.1.atVertex · 0) (Subsingleton.elim (α := Fin 1)
      ((g (Fin.last 2)).toOrderHom 0) 0))

section Paths

/-- The chains of the product with an arrow, with parameters. -/
def timeMap (a : ℕ) : nerve ((Over (bindingPair a 0))ᵒᵖ × Fin 2) ⟶
    Canon.moritaDomain (bindingShape a 0) ⦋1⦌ where
  app _ := ↾fun σ => (σ ⋙ CategoryTheory.Prod.fst _ _,
    (SSet.stdSimplex.const 0 (0 : Fin 1) _, NerveSection.timeSimplex σ))
  naturality _ _ _ := rfl

/-- A path of cells, as a section over the product with an arrow. -/
def pathSection (e : moritaLevel S p a 0 _⦋1⦌) : NerveSection
    (nerveMap (CategoryTheory.Prod.fst _ (Fin 2) ⋙ (Over.forget (bindingPair a 0)).op ⋙
      levelIndex (SegalGamma.mk p) 2)) S.diagram :=
  NerveSection.ofComp
    (q := nerveMap (CategoryTheory.Prod.fst _ (Fin 2) ⋙ (Over.forget (bindingPair a 0)).op))
    (G₀ := levelIndex (SegalGamma.mk p) 2) (F := S.diagram) (e.1.pullback (timeMap a))

/-- The chains at a time. -/
abbrev atTime (a : ℕ) (i : Fin 2) :
    (Over (bindingPair a 0))ᵒᵖ ⥤ (Over (bindingPair a 0))ᵒᵖ × Fin 2 :=
  Functor.prod' (𝟭 _) ((Functor.const _).obj i)

/-- The chains at a time, with parameters. -/
theorem timeMap_atTime (a : ℕ) (i : Fin 2) : nerveMap (atTime a i) ≫ timeMap a =
    Canon.moritaVertex (bindingShape a 0) ⦋1⦌ 0 i := by
  refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
  · exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl))

/-- The ends of a path of cells, as sections. -/
theorem pathSection_atTime (e : moritaLevel S p a 0 _⦋1⦌) (i : Fin 2) :
    (pathSection e).pullback (nerveMap (atTime a i)) =
      cellSection ((moritaLevel S p a 0).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op e) := by
  have h₁ : (e.1.transport ((S.gridDiagram 2).map (𝟙 _)) (𝟙 _)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).atVertex 0 0 = e.1.atVertex 0 i := by
    rw [Canon.IsMoritaFamily.atVertex_transport, CategoryTheory.Functor.map_id,
      NerveSection.transport_id]
    rfl
  refine Eq.trans ?_ (congrArg gammaSection h₁.symm)
  exact NerveSection.ext (funext fun m => funext fun x => eq_of_heq (NerveSection.app_heq e.1
    (ConcreteCategory.congr_hom (NatTrans.congr_app (timeMap_atTime a i) m) x)))

/-- Time passes. -/
def timeArrow (a : ℕ) : atTime a 0 ⟶ atTime a 1 where
  app d := (𝟙 d, homOfLE (Fin.zero_le 1))
  naturality _ _ f := Prod.ext ((Category.comp_id f).trans (Category.id_comp f).symm)
    (Subsingleton.elim _ _)

/-- The objects of a path of cells move by equivalences. -/
theorem isEquivalenceEdge_timeArrow (e : moritaLevel S p a 0 _⦋1⦌)
    (d : (Over (bindingPair a 0))ᵒᵖ) : SSet.IsEquivalenceEdge_o
      (SSet.Edge.mk' ((pathSection e).arrowValue ((timeArrow a).app d))) := by
  refine e.2.2.1 ((timeMap a).app _ (ComposableArrows.mk₁ ((timeArrow a).app d)))
    ⟨ComposableArrows.mk₀ d, ?_⟩ ⟨SSet.stdSimplex.const 0 (0 : Fin 1) _,
      SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)⟩
  exact ComposableArrows.ext₁ rfl rfl (((ComposableArrows.mk₀ d).map_id 0).trans
    ((Category.id_comp _).trans (Category.comp_id _)).symm).symm

end Paths

variable {V W : SSet.{u}} (h : relativeNerve S.diagram ⟶ V) (w : W ⟶ V)

/-- A cell is rigid if the lifts of the rows over the edges in the first direction form rigid
monoidal infinity-categories. -/
def IsRigidCell (x : moritaLevel S p a 0 _⦋0⦌) : Prop :=
  ∀ φ : ⦋1⦌ ⟶ ⦋a⦌, HasRigidRow h w (cellSection x) (pairRow φ)

/-- The path components of the rigid 1-morphisms. -/
def rigidArrows : Set (SSet.π₀ (moritaLevel S 1 1 0)) :=
  {c | ∃ x, SSet.π₀.mk x = c ∧ IsRigidCell h w x}

variable {h w} (H : HasGeneratedLifts (gammaBase S.diagram) h w)

include H

/-- Rigid cells are sent to rigid cells. -/
theorem IsRigidCell.map {p' a' : ℕ} {x : moritaLevel S p a 0 _⦋0⦌} (hx : IsRigidCell h w x)
    (f : SegalGamma.mk p ⟶ SegalGamma.mk p') (g : bindingShape a' 0 ⟶ bindingShape a 0) :
    IsRigidCell h w (((S.moritaGamma 2).map (Prod.mkHom f g.op)).app _ x :
      moritaLevel S p' a' 0 _⦋0⦌) := fun φ => by
  rw [cellSection_map]
  exact HasRigidRow.move H _ ((hx (φ ≫ g 0)).of_iso (rowMapIso g φ))

variable [Quasicategory V]

/-- A row is rigid if the rows of its steps are. -/
theorem hasRigidRow_of_mkOfSucc {x : moritaLevel S p a 0 _⦋0⦌} {φ : ⦋l⦌ ⟶ ⦋a⦌}
    (hx : ∀ j : Fin l, HasRigidRow h w (cellSection x) (pairRow (SimplexCategory.mkOfSucc j ≫ φ))) :
    HasRigidRow h w (cellSection x) (pairRow φ) :=
  HasRigidRow.of_isPartition H (fun j : Fin l => rowRestrict (SimplexCategory.mkOfSucc j) φ)
    (fun j k => x.2.1 0 0
      (ComposableArrows.mk₁ ((rowRestrict (SimplexCategory.mkOfSucc j) φ).app k))
      (isStronglyCocartesian_forget_op _ _) fun i => match i with
        | 0 => fun c => by
          obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
          rfl
        | 1 => fun _ => rfl)
    (isPartition_rowRestrict φ) hx

namespace IsRigidCell

/-- All rows of rigid cells are rigid. -/
theorem hasRigidRow {x : moritaLevel S p a 0 _⦋0⦌} (hx : IsRigidCell h w x) (φ : ⦋l⦌ ⟶ ⦋a⦌) :
    HasRigidRow h w (cellSection x) (pairRow φ) :=
  hasRigidRow_of_mkOfSucc H fun _ => hx _

/-- A family of cells is rigid if its members are. -/
theorem of_segal {y : moritaLevel S p a 0 _⦋0⦌}
    (hy : ∀ β : Fin p, IsRigidCell h w (((S.moritaGamma 2).map
      (Prod.mkHom (SegalGamma.proj p β) (𝟙 (bindingShape a 0)).op)).app _ y :
        moritaLevel S 1 a 0 _⦋0⦌)) : IsRigidCell h w y := by
  intro φ
  have h₁ : ∀ β : Fin p, HasRigidRow h w (moveSection (cellSection y)
      (Over.map ((MultiSimplex.firstIndices 2).map (𝟙 (bindingShape a 0)))).op
      (Functor.whiskerLeft (Over.forget (bindingPair a 0)).op
        (levelIndexMap (SegalGamma.proj p β) 2))) (pairRow φ) := fun β => by
    have := hy β φ
    rwa [cellSection_map] at this
  have key := HasRigidRow.of_move H _ (fun k => isPartition_levelIndexMap p
    ((Over.forget (bindingPair a 0)).op.obj ((pairRow φ).obj k))) h₁
  have h₂ : HasRigidRow h w (cellSection y) (pairRow (φ ≫ 𝟙 ⦋a⦌)) :=
    key.of_iso (rowMapIso (𝟙 (bindingShape a 0)) φ).symm
  rwa [Category.comp_id] at h₂

/-- The rows of a cell over the edges of a face are rigid if the face is. -/
theorem hasRigidRow_of_restrict {a' : ℕ} {x : moritaLevel S p a 0 _⦋0⦌}
    (g : bindingShape a' 0 ⟶ bindingShape a 0)
    (hx : IsRigidCell h w (S.restrictPoint g x : moritaLevel S p a' 0 _⦋0⦌)) (φ : ⦋1⦌ ⟶ ⦋a'⦌) :
    HasRigidRow h w (cellSection x) (pairRow (φ ≫ g 0)) := by
  have h₁ := hx φ
  rw [show (S.restrictPoint g x : moritaLevel S p a' 0 _⦋0⦌) =
    ((S.moritaGamma 2).map (Prod.mkHom (𝟙 (SegalGamma.mk p)) g.op)).app _ x from rfl,
    cellSection_map] at h₁
  refine (HasRigidRow.of_move H (fun _ : Unit => _) (fun k => isPartition_id ?_)
    fun _ => h₁).of_iso (rowMapIso g φ).symm
  refine (congrArg FinPtd.ofSegal.{u}.map ?_).trans (FinPtd.ofSegal.{u}.map_id _)
  exact NatTrans.congr_app ((Functor.curry.obj ((𝟭 SegalGamma).prod (SegalGamma.ofSimplices 2) ⋙
    SegalGamma.smash)).map_id _) _

end IsRigidCell

/-- The ends of a path of cells are rigid together. -/
theorem isRigidCell_path_iff (e : moritaLevel S p a 0 _⦋1⦌) :
    IsRigidCell h w ((moritaLevel S p a 0).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e) ↔
      IsRigidCell h w ((moritaLevel S p a 0).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e) := by
  have hw := H.isCoCartesianFibration
  have key : ∀ (i : Fin 2) (φ : ⦋1⦌ ⟶ ⦋a⦌), HasRigidRow h w (cellSection
      ((moritaLevel S p a 0).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op e)) (pairRow φ) ↔
        HasRigidRow h w (pathSection e) (pairRow φ ⋙ atTime a i) := fun i φ => by
    rw [← pathSection_atTime]
    exact hasRigidRow_pullback_iff hw (pathSection e) (atTime a i) (pairRow φ)
  refine forall_congr' fun φ =>
    (key 0 φ).trans (Iff.trans ⟨fun hR => ?_, fun hR => ?_⟩ (key 1 φ).symm)
  · exact hR.image (Functor.whiskerLeft (pairRow φ) (timeArrow a))
      (isOnto_carrier_map H _ (isEquivalenceEdge_timeArrow e _))
  · exact HasRigidRow.of_isPartition H
      (fun _ : Unit => Functor.whiskerLeft (pairRow φ) (timeArrow a))
      (fun _ k => isEquivalenceEdge_timeArrow e _) (fun k => isPartition_id
        ((congrArg FinPtd.ofSegal.{u}.map (((Over.forget (bindingPair a 0)).op ⋙
          levelIndex (SegalGamma.mk p) 2).map_id ((pairRow φ).obj k))).trans
            (FinPtd.ofSegal.{u}.map_id _))) fun _ => hR

/-- Rigidity is a property of path components. -/
theorem mk_mem_rigidArrows_iff {x : moritaLevel S 1 1 0 _⦋0⦌} :
    SSet.π₀.mk x ∈ rigidArrows h w ↔ IsRigidCell h w x := by
  have key : ∀ ⦃y x : moritaLevel S 1 1 0 _⦋0⦌⦄, Edge y x →
      IsRigidCell h w y = IsRigidCell h w x := fun y x e => by
    have h₀ : (moritaLevel S 1 1 0).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e.edge = y := by
      rw [← SimplexCategory.δ_one_eq_const]
      exact e.src_eq
    have h₁ : (moritaLevel S 1 1 0).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e.edge = x := by
      rw [← SimplexCategory.δ_zero_eq_const]
      exact e.tgt_eq
    have h₂ := isRigidCell_path_iff H e.edge
    rw [h₀, h₁] at h₂
    exact propext h₂
  exact ⟨fun ⟨y, hy, h'⟩ => (congrArg (SSet.π₀.lift (IsRigidCell h w) key) hy).mp h',
    fun hx => ⟨x, rfl, hx⟩⟩

end Supplements

end
