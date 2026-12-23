import Canon.Lemmas.Supplements.CobordismAction.Proofs.Bending.EdgeConfiguration
import Canon.TangleGeneral.Values.Proofs.Exports.Classes

/-!
# Unit data times an edge

The old data of a configuration of two cells times an edge are unit data in the plane when those of
the configuration are.

## Main definitions

* `Supplements.edgeReading p`: a map out of an edge times a shape, read over the edge.

## Main results

* `Supplements.readAlong_mem_cubeUnitClasses`: the old data are unit data.
-/

open CategoryTheory Simplicial Opposite
open CobordismLow.DimensionTwo.DualPart (cellIndex IsUnitSquare)
open CobordismLow.Local (pairOld_le pairCell_le)
open HigherCat (NUpleSimplicialSpace HoArrow)
open CobordismGeneral.Generation (cubeOld cubeOld_le cubeCell_le)
open CobordismGeneral.Values (consIndex)
open TangleGeneral.Values
open Canon (mapSpace)

noncomputable section

namespace Supplements

variable {J : Type} [SmallCategory J] {φ : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ J} {M P T : J ⥤ SSet.{0}}
  {Y : TangleGeneral.Local.Diagram 3} {η : φ ⋙ M ⟶ Y} {i : P ⟶ T}
  {w : (((consIndex ⦋1⦌ 2).op ⋙ φ ⋙ T).obj (op (cellIndex 1 2))) _⦋0⦌}
  {r : (((consIndex ⦋1⦌ 2).op ⋙ φ ⋙ T).obj (op (cellIndex 2 1))) _⦋0⦌}
  {p : (shape (cubeOld 1)).toDiagram ⟶ φ ⋙ P}

/-- A map out of an edge times a shape, read over the edge. -/
def edgeReading {N : ℕ} {K : Fin N → SimplexCategory} {s : Faces K}
    {A : TangleGeneral.Local.Diagram (N + 1)} (p : (shape (consFaces s)).toDiagram ⟶ A) :
    (shape s).toDiagram ⟶ (consIndex ⦋1⦌ N).op ⋙ A :=
  (spreadAdjunction ⦋1⦌ N).homEquiv _ A ((consShapeIso s).hom ≫ p)

/-- Reading over the edge is the inverse of extending from it. -/
theorem edgeReading_edgeHom {N : ℕ} {K : Fin N → SimplexCategory} {s : Faces K}
    {A : TangleGeneral.Local.Diagram (N + 1)}
    (c : (shape s).toDiagram ⟶ (consIndex ⦋1⦌ N).op ⋙ A) : edgeReading (edgeHom c) = c := by
  rw [edgeReading, edgeHom, Iso.hom_inv_id_assoc]
  exact Equiv.apply_symm_apply _ _

/-- The values on an edge times a shape are those over the edge. -/
theorem readAlong_consShapeMaps {N : ℕ} {K : Fin N → SimplexCategory} {s : Faces K}
    {φ : (Fin (N + 1) → SimplexCategory)ᵒᵖ ⥤ J} {Y : TangleGeneral.Local.Diagram (N + 1)}
    {η : φ ⋙ M ⟶ Y} (p : (shape (consFaces s)).toDiagram ⟶ φ ⋙ P) :
    readAlong η p ≫ consShapeMaps s Y = readAlong (φ := (consIndex ⦋1⦌ N).op ⋙ φ) (T := P)
      (M := M) (Functor.whiskerLeft (consIndex ⦋1⦌ N).op η) (edgeReading p) := by
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun f => ?_
  refine NatTrans.ext (funext fun k => SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _
    fun x => ?_)
  rfl

/-- **The old data of two cells over an edge are unit data** for a map out of the subdiagram which
makes the lower half of the long cell, with the bottom of the upper row, the unit of an adjunction
and the second box of the upper row invertible. -/
theorem readAlong_mem_cubeUnitClasses [Mono i] (hY : IsPlane (plane 1 Y)) (h : IsStacked w r)
    (hp : shapeMap ((cubeOld_le 1).trans (cubeCell_le 1)) ≫ edgeConfiguration h =
      p ≫ Functor.whiskerLeft φ i)
    {c : (((consIndex ⦋1⦌ 2).op ⋙ φ ⋙ P).obj (op (cellIndex 1 1))) _⦋0⦌}
    {b : (((consIndex ⦋1⦌ 2).op ⋙ φ ⋙ P).obj (op (cellIndex 2 0))) _⦋0⦌}
    {s : (((consIndex ⦋1⦌ 2).op ⋙ φ ⋙ P).obj (op (cellIndex 1 1))) _⦋0⦌}
    (hc : (i.app _).app _ c = (((consIndex ⦋1⦌ 2).op ⋙ φ ⋙ T).map (planeMap (K := cellIndex 1 1)
      (𝟙 ⦋1⦌) (SimplexCategory.δ (2 : Fin 3))).op).app (op ⦋0⦌) w)
    (hb : (i.app _).app _ b = (((consIndex ⦋1⦌ 2).op ⋙ φ ⋙ T).map (planeMap (K := cellIndex 2 0)
      (𝟙 ⦋2⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op).app (op ⦋0⦌) r)
    (hs : (i.app _).app _ s = (((consIndex ⦋1⦌ 2).op ⋙ φ ⋙ T).map (planeMap (K := cellIndex 1 1)
      (SimplexCategory.δ (0 : Fin 3)) (𝟙 ⦋1⦌)).op).app (op ⦋0⦌) r)
    (z : (mapSpace P M) _⦋0⦌)
    (hu : IsUnitSquare hY.isSegalSpace_row hY.isSegalSpace_column
      ((η.app _).app (op ⦋0⦌) (pointValue z c)) ((η.app _).app (op ⦋0⦌) (pointValue z b)))
    (hi : (HoArrow.ofEdge (X := (NUpleSimplicialSpace.cells 1 (plane 1 Y)) _⦋1⦌)
      ((η.app _).app (op ⦋0⦌) (pointValue z s))).IsIso) :
    SSet.π₀.mk ((readAlong η p).app _ z) ∈ cubeUnitClasses hY := by
  have e : readAlong η p ≫ cubeReading 1 (cubeFaces_pairOld_le 1) Y =
      readAlong (φ := (consIndex ⦋1⦌ 2).op ⋙ φ) (T := P) (M := M)
        (Functor.whiskerLeft (consIndex ⦋1⦌ 2).op η)
          (edgeReading (shapeMap (cubeFaces_pairOld_le 1) ≫ p)) := by
    rw [← readAlong_consShapeMaps, ← readAlong_precomp, Category.assoc]
    refine congrArg (readAlong η p ≫ mapSpace.precomp (shapeMap (cubeFaces_pairOld_le 1)) Y ≫ ·)
      ((cubeShapeMaps_succ 0 _ Y).trans ((congrArg (_ ≫ ·) ?_).trans (Category.comp_id _)))
    exact (Category.comp_id _).trans (mapSpace.precomp_id _ _)
  have hp₁ : shapeMap (pairOld_le.trans pairCell_le) ≫ pairConfiguration h =
      edgeReading (shapeMap (cubeFaces_pairOld_le 1) ≫ p) ≫
        Functor.whiskerLeft ((consIndex ⦋1⦌ 2).op ⋙ φ) i := by
    have h₁ := congrArg (fun f => edgeReading (shapeMap (cubeFaces_pairOld_le 1) ≫ f)) hp
    refine Eq.trans ?_ h₁
    exact congrArg (_ ≫ ·) (edgeReading_edgeHom (pairConfiguration h)).symm
  rw [mk_mem_cubeUnitClasses_iff, ← NatTrans.comp_app_apply, e, ← mk_mem_unitClasses_iff]
  have key := readAlong_mem_unitClasses (φ := (consIndex ⦋1⦌ 2).op ⋙ φ) (M := M) (P := P) (T := T)
    (Y := plane 1 Y) (η := Functor.whiskerLeft (consIndex ⦋1⦌ 2).op η) (i := i) (w := w) (r := r)
    hY h hp₁ (c := c) (b := b) (s := s) hc hb hs z hu hi
  exact key

end Supplements
