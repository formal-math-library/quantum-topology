import Canon.Lemmas.Supplements.CobordismAction.Proofs.AttachedBoxes
import Canon.Lemmas.Supplements.CobordismAction.Proofs.Bending.AttachedShapes
import Canon.Lemmas.Supplements.CobordismAction.Proofs.Bending.ChainPlane
import Canon.Lemmas.Supplements.CobordismAction.Proofs.Bending.Spread
import Canon.TangleGeneral.Values.Proofs.Extension.Boxes
import Canon.TangleGeneral.Values.Proofs.Pointed.CubeElements

/-!
# Boxes with a chain in the plane

A box with a chain of arrows in the last direction is attached along its faces that have only one
vertex in one of the first two directions. In the plane of the first two directions, with the
cells that carry a chain, it is a box attached along its boundary.

## Main definitions

* `Supplements.boxIndex q`: the index of a box with a chain.

## Main results

* `Supplements.areAttached_box_iff`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CobordismLow.Local (unitIndex Index part)
open CobordismSingularities (AreAttached loopedFaces)
open FusionFieldTheory (appendIndex)
open TangleGeneral.Values
open Canon (mapSpace)

noncomputable section

namespace Supplements

variable {q : SimplexCategory}

/-- The index of a box with a chain in the last direction. -/
abbrev boxIndex (q : SimplexCategory) : Fin 3 → SimplexCategory :=
  (appendIndex (n := 2) q).obj unitIndex

/-- A map out of the index of a box with a chain, in the plane. -/
def planePart {d : (Fin 3 → SimplexCategory)ᵒᵖ} (f : op (boxIndex q) ⟶ d) :
    op unitIndex ⟶ op fun j : Fin 2 => d.unop j.castSucc :=
  Quiver.Hom.op fun j => match j with
    | 0 => f.unop 0
    | 1 => f.unop 1

/-- A face of a box with a chain is looped exactly when it lies in the boundary of the box. -/
theorem labelledFace_mem_loopedFaces {d : (Fin 3 → SimplexCategory)ᵒᵖ} (f : op (boxIndex q) ⟶ d) :
    labelledFace f ∈ loopedFaces (Set.Iic 1) (boxIndex q) ↔
      labelledFace (planePart f) ∈ CobordismLow.Local.boundary 1 unitIndex := by
  have hl : (0 : Fin 1) ∈ (labelledFace f).2 := by
    rw [labelledFace_snd]
    exact Finset.mem_univ _
  have hu : ∀ A : Finset (Fin 2), ¬A.card ≤ 1 → A = Finset.univ := by decide
  refine ⟨fun h e => ?_, fun h _ => by_contra fun hn => h (Prod.ext (funext fun i => ?_)
    (labelledFace_snd _))⟩
  · obtain ⟨i, hi, hc⟩ := h hl
    match i, hi with
    | 0, _ => exact absurd ((congrArg (fun G => (G.1 0).card) e).symm.le.trans hc) (by decide)
    | 1, _ => exact absurd ((congrArg (fun G => (G.1 1).card) e).symm.le.trans hc) (by decide)
  · match i with
    | 0 => exact hu _ fun hc => hn ⟨0, Fin.zero_le _, hc⟩
    | 1 => exact hu _ fun hc => hn ⟨1, Set.mem_Iic.2 le_rfl, hc⟩

/-- A face of a box is that of its product with a chain, in the plane. -/
theorem labelledFace_planePart {k : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op unitIndex ⟶ k) :
    labelledFace (planePart ((appendIndex (n := 2) q).op.map f)) = labelledFace f :=
  Prod.ext (funext fun i => match i with
    | 0 => rfl
    | 1 => rfl) ((labelledFace_snd _).trans (labelledFace_snd _).symm)

variable (q) in
/-- The boundary of a box in the looped faces of the box with a chain. -/
def boundaryShape : unitBoundary.toDiagram ⟶
    (appendIndex (n := 2) q).op ⋙ (shape (loopedFaces (Set.Iic 1) (boxIndex q))).toDiagram where
  app k :=
    { app := fun l => ↾fun f => ⟨(appendIndex (n := 2) q).op.map f.1,
        (labelledFace_mem_loopedFaces (q := q) _).2
          ((congrArg (· ∈ CobordismLow.Local.boundary 1 unitIndex)
            (labelledFace_planePart (q := q) f.1)).mpr f.2)⟩
      naturality := fun _ _ _ => rfl }
  naturality k k' a := by
    ext l f
    exact Subtype.ext ((appendIndex (n := 2) q).op.map_comp f.1 a)

/-- Maps out of the looped faces of a box with a chain are maps out of the boundary of the box. -/
theorem isIso_readAlong_boundaryShape (M : TangleGeneral.Local.Diagram 3) :
    IsIso (readAlong (𝟙 ((appendIndex (n := 2) q).op ⋙ M)) (boundaryShape q)) := by
  refine isIso_readAlong (φ := (appendIndex (n := 2) q).op)
    (R := (Pi.comap (fun _ : Fin 3 => SimplexCategory) (Fin.castSucc (n := 2))).op)
    (X := unitBoundary.toDiagram) (D := (shape (loopedFaces (Set.Iic 1) (boxIndex q))).toDiagram)
    (x := boundaryShape q)
    { app := fun d =>
        { app := fun l => ↾fun f => ⟨planePart f.1, (labelledFace_mem_loopedFaces _).1 f.2⟩
          naturality := fun _ _ _ => rfl }
      naturality := fun d d' b => ?_ } (fun {d l} f => (appendHom (f.1.unop 2)).op)
      (fun b z => ?_) (fun _ _ => rfl) (fun d l z => ?_)
      (fun k => Quiver.Hom.op fun i => match i with
        | 0 => (𝟙 (k.unop 0))
        | 1 => (𝟙 (k.unop 1)))
      (fun k l w => ?_) (fun k l w => ?_) M
  · ext l f
    refine Subtype.ext (Quiver.Hom.unop_inj (funext fun i => ?_))
    match i with
    | 0 => rfl
    | 1 => rfl
  · refine Quiver.Hom.unop_inj (funext fun i => ?_)
    match i with
    | 0 => exact (Category.id_comp (b.unop 0)).trans (Category.comp_id (b.unop 0)).symm
    | 1 => exact (Category.id_comp (b.unop 1)).trans (Category.comp_id (b.unop 1)).symm
    | 2 => exact Category.comp_id (b.unop 2 ≫ z.1.unop 2)
  · refine Subtype.ext (Quiver.Hom.unop_inj (funext fun i => ?_))
    match i with
    | 0 => exact Category.id_comp (z.1.unop 0)
    | 1 => exact Category.id_comp (z.1.unop 1)
    | 2 => exact Category.comp_id (z.1.unop 2)
  · refine Subtype.ext (Quiver.Hom.unop_inj (funext fun i => ?_))
    match i with
    | 0 => exact (Category.id_comp (w.1.unop 0)).symm
    | 1 => exact (Category.id_comp (w.1.unop 1)).symm
  · refine Quiver.Hom.unop_inj (funext fun i => ?_)
    match i with
    | 0 => exact Category.comp_id (𝟙 (k.unop 0))
    | 1 => exact Category.comp_id (𝟙 (k.unop 1))
    | 2 => exact Category.comp_id (𝟙 q)

variable (q) in
/-- The boundary of a box, in the looped faces of the box with a chain. -/
def boundaryAlong : unitBoundary.toDiagram ⟶
    chainPlane q ⋙ (part (loopedFaces (Set.Iic 1) (boxIndex q))).toDiagram :=
  boundaryShape q ≫ Functor.whiskerLeft (appendIndex (n := 2) q).op (shapeAtOne _)

/-- Maps out of the looped faces of a box with a chain are maps out of the boundary of the box. -/
theorem isWeakEquivalence_readAlong_boundaryAlong {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hC : IsSymmetricMonoidalComplete C) : Canon.IsWeakEquivalence
      (readAlong (𝟙 (chainPlane q ⋙ CobordismLow.Local.model C)) (boundaryAlong q)) := by
  have hT := CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC
  have := isIso_readAlong_boundaryShape (q := q) (atLabels 1 3 ⋙ CobordismLow.Local.model C)
  have e : readAlong (𝟙 (chainPlane q ⋙ CobordismLow.Local.model C)) (boundaryAlong q) =
      shapeRestrict _ (CobordismLow.Local.model C) ≫ readAlong (𝟙 _) (boundaryShape q) := rfl
  rw [e]
  exact (isWeakEquivalence_shapeRestrict (CobordismLow.Local.isInjectivelyFibrant_model hT)
    (isWeakEquivalence_toUnit_model_zero hT) _).comp (.of_isIso _)

section Attached

variable {S S' : CobordismLow.Local.Diagram 3} {r : S ⟶ S'}

/-- A box with a chain, in the plane. -/
theorem corepAlong_elementMap (z : ((chainPlane q ⋙ S').obj (op unitIndex)) _⦋0⦌) :
    corepAlong (chainPlane q) (op unitIndex) ≫ Functor.whiskerLeft (chainPlane q)
      (CobordismLow.Slices.elementMap (d := Index.mk 1 (boxIndex q)) z) = elementHom z := by
  ext d l f
  exact NatTrans.naturality_apply (S'.map ((chainPlane q).map f)) _ _

/-- The boundary of a box whose looped faces lie in a subdiagram. -/
theorem boundary_elementHom {z : ((chainPlane q ⋙ S').obj (op unitIndex)) _⦋0⦌}
    {s : (part (loopedFaces (Set.Iic 1) (boxIndex q))).toDiagram ⟶ S}
    (hs : s ≫ r = (part (loopedFaces (Set.Iic 1) (boxIndex q))).ι ≫
      CobordismLow.Slices.elementMap (d := Index.mk 1 (boxIndex q)) z) :
    unitBoundary.ι ≫ elementHom z =
      (boundaryAlong q ≫ Functor.whiskerLeft (chainPlane q) s) ≫
        Functor.whiskerLeft (chainPlane q) r :=
  (congrArg (unitBoundary.ι ≫ ·) (corepAlong_elementMap z)).symm.trans
    (congrArg (fun f => boundaryAlong q ≫ Functor.whiskerLeft (chainPlane q) f) hs).symm

/-- **Boxes with a chain, in the plane.**  They are attached along their looped faces exactly when
they generate, in the plane of cells with a chain, over their boundaries. -/
theorem areAttached_box_iff {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hC : IsSymmetricMonoidalComplete C) [Mono r] {K : Type}
    {z : K → ((chainPlane q ⋙ S').obj (op unitIndex)) _⦋0⦌}
    {s : K → ((part (loopedFaces (Set.Iic 1) (boxIndex q))).toDiagram ⟶ S)}
    (hs : ∀ k, s k ≫ r = (part (loopedFaces (Set.Iic 1) (boxIndex q))).ι ≫
      CobordismLow.Slices.elementMap (d := Index.mk 1 (boxIndex q)) (z k)) :
    AreAttached C r (part (loopedFaces (Set.Iic 1) (boxIndex q))).ι
        (fun k => CobordismLow.Slices.elementMap (d := Index.mk 1 (boxIndex q)) (z k)) ↔
      IsGeneratedAlong (𝟙 (chainPlane q ⋙ CobordismLow.Local.model C)) r unitBoundary.ι
        (fun k => elementHom (z k))
          fun k => boundaryAlong q ≫ Functor.whiskerLeft (chainPlane q) (s k) := by
  have hT := CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC
  have h₀ : unitBoundary.ι ≫ corepAlong (chainPlane q) (op unitIndex) = boundaryAlong q ≫
      Functor.whiskerLeft (chainPlane q) (part (loopedFaces (Set.Iic 1) (boxIndex q))).ι := rfl
  have h₁ := isIso_readAlong_corepAlong (chainPlane q) (op unitIndex) (CobordismLow.Local.model C)
  exact (areAttached_iff_isGeneratedAlong
    (η := 𝟙 (chainPlane q ⋙ CobordismLow.Local.model C)) hT (isPlane_chainPlane hC q).fibrant h₀
      (isWeakEquivalence_of_isIso _) ((Bridge.isWeakEquivalence_iff _).1
        (isWeakEquivalence_readAlong_boundaryAlong hC)) hs).trans (iff_of_eq (congrArg
          (IsGeneratedAlong _ r unitBoundary.ι · _) (funext fun k => corepAlong_elementMap (z k))))

end Attached

end Supplements
