import Canon.Lemmas.Supplements.CobordismAction.Proofs.Bending.CubeBoxes
import Canon.Lemmas.Supplements.CobordismAction.Proofs.Bending.CubePair
import Canon.Lemmas.Supplements.CobordismAction.Proofs.Bending.EdgeClasses

/-!
# Duality of attached boxes

Let a box with two tensor factors have as product the second of two boxes in a row.  When maps out
of a subdiagram make the first box of the row a coevaluation and the second tensor factor
invertible, the first tensor factor and the long box of the row determine each other: attaching the
one is attaching the other.

## Main results

* `Supplements.areAttached_label_iff_long`
-/

open CategoryTheory Simplicial Opposite
open HigherCat (SegalGamma NUpleSimplicialSpace IsSymmetricMonoidalComplete HoArrow)
open CobordismLow.DimensionTwo.DualPart (cellIndex IsUnitSquare)
open CobordismLow.Local (Index part upperLeftVertices longVertices)
open CobordismGeneral.Generation (cubeBox cubeOld_le cubeCell_le)
open CobordismGeneral.Values (consIndex)
open CobordismSingularities (AreAttached loopedFaces)
open TangleGeneral.Values
open Canon (mapSpace)

noncomputable section

namespace Supplements

variable {q : SimplexCategory} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {S S' : CobordismLow.Local.Diagram 3} {i : S ⟶ S'} {K : Type}
  {w : K → (((consIndex ⦋1⦌ 2).op ⋙ tensorCube q ⋙ S').obj (op (cellIndex 1 2))) _⦋0⦌}
  {r : K → (((consIndex ⦋1⦌ 2).op ⋙ tensorCube q ⋙ S').obj (op (cellIndex 2 1))) _⦋0⦌}

/-- **Duality of attached boxes.**  Let `w k` be two boxes in a row and `r k` two tensor factors
with product the second of them, with all their faces outside the first factor and the long box in
`S`.  If every map out of `S` takes the first box, with the factors of its end, to a coevaluation
and the second factor to something invertible, then the first factors are attached if and only if
the long boxes are. -/
theorem areAttached_label_iff_long (hC : IsSymmetricMonoidalComplete C) [Mono i]
    (h : ∀ k, IsStacked (w k) (r k))
    (hf : ∀ k, IsFilled (w k) (r k)
      (Functor.whiskerLeft (consIndex ⦋1⦌ 2).op (Functor.whiskerLeft (tensorCube q) i)))
    (hw : ∀ k x, (edgeEnd (tensorCube q ⋙ S') x _).app (op ⦋0⦌) (w k) ∈
      Set.range ((i.app _).app (op ⦋0⦌)))
    (hr : ∀ k x, (edgeEnd (tensorCube q ⋙ S') x _).app (op ⦋0⦌) (r k) ∈
      Set.range ((i.app _).app (op ⦋0⦌)))
    {c : K → (((consIndex ⦋1⦌ 2).op ⋙ tensorCube q ⋙ S).obj (op (cellIndex 1 1))) _⦋0⦌}
    {b : K → (((consIndex ⦋1⦌ 2).op ⋙ tensorCube q ⋙ S).obj (op (cellIndex 2 0))) _⦋0⦌}
    {s : K → (((consIndex ⦋1⦌ 2).op ⋙ tensorCube q ⋙ S).obj (op (cellIndex 1 1))) _⦋0⦌}
    (hc : ∀ k, (i.app _).app _ (c k) = (((consIndex ⦋1⦌ 2).op ⋙ tensorCube q ⋙ S').map
      (planeMap (K := cellIndex 1 1) (𝟙 ⦋1⦌) (SimplexCategory.δ (2 : Fin 3))).op).app (op ⦋0⦌)
        (w k))
    (hb : ∀ k, (i.app _).app _ (b k) = (((consIndex ⦋1⦌ 2).op ⋙ tensorCube q ⋙ S').map
      (planeMap (K := cellIndex 2 0) (𝟙 ⦋2⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op).app (op ⦋0⦌)
        (r k))
    (hs : ∀ k, (i.app _).app _ (s k) = (((consIndex ⦋1⦌ 2).op ⋙ tensorCube q ⋙ S').map
      (planeMap (K := cellIndex 1 1) (SimplexCategory.δ (0 : Fin 3)) (𝟙 ⦋1⦌)).op).app (op ⦋0⦌)
        (r k))
    (hu : ∀ k (z : (mapSpace S (CobordismLow.Local.model C)) _⦋0⦌),
      IsUnitSquare (isPlane_cubeTarget q hC ⦋1⦌).isSegalSpace_row
        (isPlane_cubeTarget q hC ⦋1⦌).isSegalSpace_column
          (((cubeTargetUnit C q).app _).app (op ⦋0⦌) (pointValue z (c k)))
            (((cubeTargetUnit C q).app _).app (op ⦋0⦌) (pointValue z (b k))))
    (hi : ∀ k (z : (mapSpace S (CobordismLow.Local.model C)) _⦋0⦌),
      (HoArrow.ofEdge (X := (NUpleSimplicialSpace.cells 1
        ((consIndex ⦋1⦌ 2).op ⋙ cubeTarget C q)) _⦋1⦌)
          (((cubeTargetUnit C q).app _).app (op ⦋0⦌) (pointValue z (s k)))).IsIso)
    {z₁ z₂ : K → (S'.obj (Index.mk 1 (boxIndex q))) _⦋0⦌}
    {s₁ s₂ : K → ((part (loopedFaces (Set.Iic 1) (boxIndex q))).toDiagram ⟶ S)}
    (hs₁ : ∀ k, s₁ k ≫ i = (part (loopedFaces (Set.Iic 1) (boxIndex q))).ι ≫
      CobordismLow.Slices.elementMap (z₁ k))
    (hs₂ : ∀ k, s₂ k ≫ i = (part (loopedFaces (Set.Iic 1) (boxIndex q))).ι ≫
      CobordismLow.Slices.elementMap (z₂ k))
    (h₁ : ∀ k, (S'.map (boxToCube q)).app (op ⦋0⦌) (z₁ k) =
      ((tensorCube q ⋙ S').map overEdge).app (op ⦋0⦌)
        (firstBox (Z := (consIndex ⦋1⦌ 2).op ⋙ tensorCube q ⋙ S') (r k)))
    (h₂ : ∀ k, (S'.map (boxToCube q)).app (op ⦋0⦌) (z₂ k) =
      ((tensorCube q ⋙ S').map overEdge).app (op ⦋0⦌)
        (longBox (Z := (consIndex ⦋1⦌ 2).op ⋙ tensorCube q ⋙ S') (w k))) :
    AreAttached C i (part (loopedFaces (Set.Iic 1) (boxIndex q))).ι
        (fun k => CobordismLow.Slices.elementMap (z₁ k)) ↔
      AreAttached C i (part (loopedFaces (Set.Iic 1) (boxIndex q))).ι
        (fun k => CobordismLow.Slices.elementMap (z₂ k)) := by
  have (d : (Fin 3 → SimplexCategory)ᵒᵖ) : Mono ((Functor.whiskerLeft (tensorCube q) i).app d) :=
    inferInstanceAs (Mono (i.app ((tensorCube q).obj d)))
  have : Mono (Functor.whiskerLeft (tensorCube q) i) := NatTrans.mono_of_mono_app _
  have hM := CobordismLow.Local.isInjectivelyFibrant_model
    (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC)
  have hY := isInjectivelyFibrant_cubeTarget q hC
  choose p hp using fun k => exists_comp_eq_of_mem_range (Functor.whiskerLeft (tensorCube q) i)
    (shapeMap ((cubeOld_le 1).trans (cubeCell_le 1)) ≫ edgeConfiguration (h k))
    fun d l f => edgeConfiguration_mem_range _ (h k) (hf k) (hw k) (hr k) f
  have key := isGeneratedAlong_cube_upperLeft_iff (j := 1) (η := cubeTargetUnit C q) (i := i) hM hY
    ((extendsOver_edgeCell hY (isPlane_cubeTarget q hC ⦋1⦌) (isPlane_cubeTarget q hC ⦋0⦌)).mono
      fun _ _ => Set.mem_univ _)
    (extendsOver_edgeLong hY (isPlane_cubeTarget q hC ⦋1⦌) (isPlane_cubeTarget q hC ⦋0⦌))
    (fun k => (hp k).symm) fun k z => readAlong_mem_cubeUnitClasses (isPlane_cubeTarget q hC ⦋1⦌)
      (h k) (hp k).symm (hc k) (hb k) (hs k) z (hu k z) (hi k z)
  simp only [upperLeft_edgeConfiguration, long_edgeConfiguration] at key
  refine (areAttached_cube_iff hC hs₁ (p := fun k => faceBoxBoundary (cubeBox 1 upperLeftVertices)
    (fun G hG => (cubeBox_upperLeft.2.1 G).2 hG) ≫ p k) fun k => ?_).trans (Iff.trans ?_
      (areAttached_cube_iff hC hs₂ (p := fun k => faceBoxBoundary (cubeBox 1 longVertices)
        (fun G hG => (cubeBox_long.2.1 G).2 hG) ≫ p k) fun k => ?_).symm)
  rotate_left
  · simp only [h₁, h₂]
    exact key
  · rw [h₂, Category.assoc, hp, ← long_edgeConfiguration (h k)]
    rfl
  · rw [h₁, Category.assoc, hp, ← upperLeft_edgeConfiguration (h k)]
    rfl

end Supplements
