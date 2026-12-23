/-
Every Segal diagram of finite families of locally presentable categories on grids is written by a
plane.
-/
import Canon.Lemmas.PrTensor.Proofs.GridReadings.System
import Canon.Lemmas.PrTensor.Proofs.GridAlgebras.Transformation

/-!
# Segal diagrams of grids are written by planes

The categories of a Segal diagram on the grids in `[a] × [b]` at the grids of one box are the
categories of cells of a plane on `[a]` and `[b]`, and the diagram is written by this plane.

## Main results

* `PrTensor.IsSegalDiagram.nonempty_planeReading`: every Segal diagram of grids is written by a
  plane.
-/

noncomputable section

open CategoryTheory Simplicial SSet InfinityCat Published2.DuskinNerve
open BraidedDualizability.BrTensModel
open BraidedDualizability.TensModel (chain₁ chain₁_eta)
open ComparisonTheorems.TCPresentation (CatTrans)

namespace PrTensor.IsSegalDiagram

universe u

variable {I : Fin 2 → SimplexCategory} {k : Type u} [Field k]
  {X : Diagram (NDelta.over.{u + 2} I) (PrOp2.{u} k)} (hX : IsSegalDiagram X)

/-- The plane of a Segal diagram of grids. -/
def plane : PlaneData k (I 0) (I 1) :=
  hX.gridSystem.plane

/-- The objects over a pair of chains as points of the plane. -/
def toPlanePoint {m n : ℕ} (x : Fin (m + 1) →o Fin ((I 0).len + 1))
    (y : Fin (n + 1) →o Fin ((I 1).len + 1)) :
    (totalDiagram X).obj (pairVertex x y) ⥤ PlanePoint (hX.plane.restrict x y) :=
  hX.gridSystem.pointFunctor x y

/-- The point of a restriction is the restriction of the point. -/
def toPlanePointIso {m n m' n' : ℕ} (x : Fin (m + 1) →o Fin ((I 0).len + 1))
    (y : Fin (n + 1) →o Fin ((I 1).len + 1)) (f : Fin (m' + 1) →o Fin (m + 1))
    (e : Fin (n' + 1) →o Fin (n + 1)) :
    hX.toPlanePoint x y ⋙ PlanePoint.restrictFunctor (hX.plane.restrict x y) f e ≅
      (totalDiagram X).map (pairEdge (x := x) (y := y) f e rfl rfl) ⋙
        hX.toPlanePoint (x.comp f) (y.comp e) :=
  hX.gridSystem.restrictIso x y f e

/-- The points of restrictions are compatible with composition. -/
theorem toPlanePointIso_comp {m n m' n' m'' n'' : ℕ} (x : Fin (m + 1) →o Fin ((I 0).len + 1))
    (y : Fin (n + 1) →o Fin ((I 1).len + 1)) (f : Fin (m' + 1) →o Fin (m + 1))
    (e : Fin (n' + 1) →o Fin (n + 1)) (f' : Fin (m'' + 1) →o Fin (m' + 1))
    (e' : Fin (n'' + 1) →o Fin (n' + 1)) (V : (totalDiagram X).obj (pairVertex x y)) :
    (PlanePoint.restrictFunctor ((hX.plane.restrict x y).restrict f e) f' e').map
        ((hX.toPlanePointIso x y f e).hom.app V) ≫
      (hX.toPlanePointIso (x.comp f) (y.comp e) f' e').hom.app
          (((totalDiagram X).map (pairEdge (x := x) (y := y) f e rfl rfl)).obj V) ≫
        (hX.toPlanePoint _ _).map (((totalDiagram X).arrowComp (pairMap_comp (x := x) (y := y)
          (f := f) (e := e) (f' := f') (e' := e') rfl rfl rfl rfl rfl rfl rfl rfl)).hom.app V) =
      (hX.toPlanePointIso x y (f.comp f') (e.comp e')).hom.app V :=
  hX.gridSystem.restrictIso_comp V f e f' e'

/-- The objects over all grids as points of the plane. -/
def toPlanePoints : CatTrans (totalDiagram X) (gridDiagram hX.plane) :=
  PairTrans.trans hX.toPlanePoint hX.toPlanePointIso hX.toPlanePointIso_comp

/-! ### Members and cells -/

section Cells

variable {m n : ℕ} (x : Fin (m + 1) →o Fin ((I 0).len + 1)) (y : Fin (n + 1) →o Fin ((I 1).len + 1))

/-- The cells of the point of an object are those of the object. -/
def toPlanePointCellIso {i j : Fin (m + 1)} (h : i ≤ j) {p q : Fin (n + 1)} (g : p ≤ q) :
    hX.toPlanePoint x y ⋙ boxFunctor (hX.plane.restrict x y) i j h p q g ≅
      (totalDiagram X).arrow (pairMap (chain₁ h) (chain₁ g) rfl rfl) ⋙
        hX.boxCell (x.comp (chain₁ h)) (y.comp (chain₁ g)) :=
  NatIso.ofComponents
    (fun V => ((hX.gridSystem.presents V).iso (chain₁ h) (chain₁ g)).symm) fun _ =>
      (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (Iso.hom_inv_id _)).trans (Category.comp_id _))))

/-- The members of the family at a pair of chains are equivalent to the categories of cells over the
unit boxes. -/
theorem exists_planePoint_cell_iso (i : Fin (X.obj (pairVertex x y)).size)
    (c : DeltaN.Cell (pairShape m n)) (hc : hX.box (pairGrid x y) i = c) :
    ∃ F : (X.obj (pairVertex x y)).cat i ⥤
        UnitCell (S := pairShape m n) (hX.plane.restrict x y) c,
      F.IsEquivalence ∧ IsCocontinuousLinear k F ∧
        Nonempty (hX.toPlanePoint x y ⋙ unitCell (S := pairShape m n) (hX.plane.restrict x y) c ≅
          Pi.eval (fun i => ((X.obj (pairVertex x y)).cat i : Type (u + 1))) i ⋙ F) := by
  obtain rfl : i = (hX.box (pairGrid x y)).symm c := (Equiv.eq_symm_apply _).2 hc
  have h : (c 0).castSucc ≤ (c 0).succ := Fin.castSucc_lt_succ.le
  have g : (c 1).castSucc ≤ (c 1).succ := Fin.castSucc_lt_succ.le
  have hx : x.comp (chain₁ h) = chain₁ (x.monotone h) := (chain₁_eta (x.comp (chain₁ h)) _).symm
  have hy : y.comp (chain₁ g) = chain₁ (y.monotone g) := (chain₁_eta (y.comp (chain₁ g)) _).symm
  obtain ⟨F, h₁, h₂, h₃, ⟨α⟩⟩ := hX.exists_arrow_iso (s := pairGrid x y)
    (pairMap (chain₁ h) (chain₁ g) hx hy)
    (isInert_pairMap hx hy (fun i => match i with
      | 0 => rfl
      | 1 => rfl) fun i => match i with
      | 0 => rfl
      | 1 => rfl) (len_pairGrid _ _)
    ((congrArg _ ((pairCellEquiv m n).apply_symm_apply c).symm).trans
      (cutCell_pairMap hx hy ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩))
  have h₄ : Limits.PreservesColimitsOfSize.{u, u} F := inferInstance
  exact ⟨F, h₁, ⟨h₂, h₃, h₄⟩, ⟨hX.toPlanePointCellIso x y h g ≪≫
    hX.boxCellIso (chain₁ h) (chain₁ g) hx hy ≪≫ α⟩⟩

end Cells

/-- The family at a grid is recovered, after a functor to the points of the plane over the grid,
from the cells over the unit boxes. -/
def IsPlaneRecovered (s : (NDelta.over.{u + 2} I) _⦋0⦌)
    (F : (totalDiagram X).obj s ⥤ (gridDiagram hX.plane).obj s) : Prop :=
  ∃ c : ∀ i : Fin (X.obj s).size, UnitCell (S := gridShape s)
      (hX.plane.restrict (gridChain s 0) (gridChain s 1)) (unitBox (hX.size_eq s) i) ⥤
        (X.obj s).cat i,
    (∀ i, (c i).IsEquivalence ∧ IsCocontinuousLinear k (c i)) ∧
      Nonempty (F ⋙ Functor.pi' (fun i => unitCell (S := gridShape s)
        (hX.plane.restrict (gridChain s 0) (gridChain s 1)) (unitBox (hX.size_eq s) i) ⋙ c i) ≅
          𝟭 ((totalDiagram X).obj s))

/-- The family at a pair of chains is recovered from the cells of its points over the unit boxes. -/
theorem isPlaneRecovered_toPlanePoint {m n : ℕ} (x : Fin (m + 1) →o Fin ((I 0).len + 1))
    (y : Fin (n + 1) →o Fin ((I 1).len + 1)) :
    hX.IsPlaneRecovered (pairVertex x y) (hX.toPlanePoint x y) := by
  choose F hF hF' α using fun i => hX.exists_planePoint_cell_iso x y i _ rfl
  have h (i) : (F i).inv.IsEquivalence ∧ IsCocontinuousLinear k (F i).inv :=
    have : (F i).asEquivalence.functor.Additive := (hF' i).1
    have : (F i).asEquivalence.functor.Linear k := (hF' i).2.1
    ⟨Functor.isEquivalence_inv _, isCocontinuousLinear_equivalence_inverse (F i).asEquivalence⟩
  have β (i) : F i ⋙ (F i).inv ≅ 𝟭 _ := (F i).asEquivalence.unitIso.symm
  exact ⟨_, h, ⟨NatIso.pi' fun i => Functor.isoWhiskerRight (α i).some (F i).inv ≪≫
    Functor.isoWhiskerLeft (Pi.eval (fun i => ((X.obj (pairVertex x y)).cat i : Type (u + 1))) i)
      (β i)⟩⟩

/-- A Segal diagram of the grids in `[a] × [b]` is written by a plane. -/
theorem nonempty_planeReading : Nonempty (PlaneReading hX.plane X) := by
  choose c hc κ using
    PairTrans.trans_app hX.toPlanePoint hX.toPlanePointIso hX.toPlanePointIso_comp
      (p := hX.IsPlaneRecovered)
        fun s => hX.isPlaneRecovered_toPlanePoint (gridChain s 0) (gridChain s 1)
  let ρ : BoxReading hX.plane X :=
    { size_eq := hX.size_eq
      cell := c
      isCocontinuousLinear_cell := fun s i => (hc s i).2
      isEquivalence_cell := fun s i => (hc s i).1 }
  have κ' (s) : hX.toPlanePoints.app s ⋙ ρ.spine s ≅ 𝟭 ((totalDiagram X).obj s) := (κ s).some
  have h (s) : (hX.toPlanePoints.app s).IsEquivalence :=
    have := ρ.isEquivalence_spine s
    have := Functor.isEquivalence_of_iso (κ' s).symm
    Functor.isEquivalence_of_comp_right _ (ρ.spine s)
  let δ := hX.toPlanePoints.descend (CatTrans.refl (totalDiagram X)) ρ.spine κ'
  exact ⟨{ ρ with restrictIso := δ.naturality, restrictIso_comp := δ.naturality_comp }⟩

end PrTensor.IsSegalDiagram
