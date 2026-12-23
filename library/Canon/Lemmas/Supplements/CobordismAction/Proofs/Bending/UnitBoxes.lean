import Canon.Lemmas.Supplements.CobordismAction.Proofs.Bending.Pair
import Canon.Lemmas.Supplements.CobordismAction.Proofs.Bending.PairClasses

/-!
# Unit data exchange boxes

Let two boxes in a row have as long side the upper one of two boxes one above the other. When maps
out of a subdiagram make the lower box, with the bottom of the row, the unit of an adjunction and
the second box of the row invertible, the first box of the row and the long box of the column
determine each other: attaching the one is attaching the other.

## Main definitions

* `Supplements.firstBox r`, `Supplements.longBox w`: the two boxes.

## Main results

* `Supplements.isGeneratedAlong_firstBox_iff`
-/

open CategoryTheory Simplicial Opposite
open CobordismLow.DimensionTwo.DualPart (cellIndex IsUnitSquare)
open HigherCat (NUpleSimplicialSpace HoArrow)
open CobordismLow.Local (pairIndex unitIndex pairOld pairCell pairLong pairRegion pairOld_le
  pairCell_le pairOld_le_long pairLong_le upperLeftVertices longVertices)
open CobordismGeneral.Generation (upperLeft_mem_pairCell long_mem_pairLong)
open TangleGeneral.Values
open Canon (mapSpace)

noncomputable section

namespace Supplements

/-- A map of diagrams whose values lie in a subdiagram is a map to the subdiagram. -/
theorem exists_comp_eq_of_mem_range {I : Type} [SmallCategory I] {A B D : I ⥤ SSet.{0}} (i : A ⟶ B)
    [Mono i] (f : D ⟶ B)
    (h : ∀ d l (x : (D.obj d).obj l), (f.app d).app l x ∈ Set.range ((i.app d).app l)) :
    ∃ g : D ⟶ A, g ≫ i = f := by
  have hi (d l) : Function.Injective ((i.app d).app l) :=
    (mono_iff_injective _).1 (inferInstance : Mono ((i.app d).app l))
  choose g hg using h
  refine ⟨{
    app := fun d =>
      { app := fun l => ↾g d l
        naturality := fun l l' a => ConcreteCategory.hom_ext _ _ fun x => hi d l' ?_ }
    naturality := fun d d' a => ?_ }, ?_⟩
  · change (i.app d).app l' (g d l' ((D.obj d).map a x)) =
      (i.app d).app l' ((A.obj d).map a (g d l x))
    rw [hg, NatTrans.naturality_apply, NatTrans.naturality_apply, hg]
  · ext l x
    refine hi d' l ?_
    change (i.app d').app l (g d' l ((D.map a).app l x)) =
      (i.app d').app l ((A.map a).app l (g d l x))
    rw [hg, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, f.naturality, i.naturality,
      NatTrans.comp_app_apply, NatTrans.comp_app_apply, hg]
  · ext d l x
    exact hg d l x

section Configuration

variable {Z : TangleGeneral.Local.Diagram 2} {w : (Z.obj (op (cellIndex 1 2))) _⦋0⦌}
  {r : (Z.obj (op (cellIndex 2 1))) _⦋0⦌}

variable (w r) in
/-- The first box of two boxes in a row. -/
def firstBox : (Z.obj (op unitIndex)) _⦋0⦌ :=
  (Z.map (planeMap (K := unitIndex) (SimplexCategory.δ (2 : Fin 3)) (𝟙 ⦋1⦌)).op).app (op ⦋0⦌) r

/-- The long box of two boxes one above the other. -/
def longBox (w : (Z.obj (op (cellIndex 1 2))) _⦋0⦌) : (Z.obj (op unitIndex)) _⦋0⦌ :=
  (Z.map (planeMap (K := unitIndex) (𝟙 ⦋1⦌) (SimplexCategory.δ (1 : Fin 3))).op).app (op ⦋0⦌) w

/-- The upper left box of the configuration of two cells. -/
theorem upperLeft_pairConfiguration (h : IsStacked w r) :
    shapeBox upperLeftVertices upperLeft_mem_pairCell ≫ shapeMap pairCell_le ≫
      pairConfiguration h = elementHom (firstBox r) := by
  rw [firstBox, ← corepMap_elementHom]
  ext d l g
  refine (pairConfiguration_upper h (Quiver.Hom.op (fun i => SimplexCategory.Hom.mk
    (upperLeftVertices i).toOrderHom : unitIndex ⟶ pairIndex) ≫ g) _ fun hm => ?_).trans ?_
  · obtain ⟨x, -, hx⟩ := Finset.mem_image.1 hm
    exact (by decide : ∀ y : Fin 2, upperLeftVertices 1 y ≠ 0) _ hx
  · refine congrArg (((elementHom r).app d).app l) (Quiver.Hom.unop_inj (funext fun i => ?_))
    match i with
    | 0 => exact congrArg (g.unop 0 ≫ ·) (by decide : SimplexCategory.Hom.mk
        (upperLeftVertices 0).toOrderHom ≫ joinFirst = SimplexCategory.δ (2 : Fin 3))
    | 1 => exact congrArg (g.unop 1 ≫ ·) (by decide : SimplexCategory.Hom.mk
        (upperLeftVertices 1).toOrderHom ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌)

/-- The long box of the configuration of two cells. -/
theorem long_pairConfiguration (h : IsStacked w r) :
    shapeBox longVertices long_mem_pairLong ≫ shapeMap pairLong_le ≫ pairConfiguration h =
      elementHom (longBox w) := by
  rw [longBox, ← corepMap_elementHom]
  ext d l g
  refine (pairConfiguration_lower h (Quiver.Hom.op (fun i => SimplexCategory.Hom.mk
    (longVertices i).toOrderHom : unitIndex ⟶ pairIndex) ≫ g) _ (Or.inl fun hm => ?_)).trans ?_
  · obtain ⟨x, -, hx⟩ := Finset.mem_image.1 hm
    exact (by decide : ∀ y : Fin 2, longVertices 0 y ≠ 2) _ hx
  · refine congrArg (((elementHom w).app d).app l) (Quiver.Hom.unop_inj (funext fun i => ?_))
    match i with
    | 0 => exact congrArg (g.unop 0 ≫ ·) (by decide : SimplexCategory.Hom.mk
        (longVertices 0).toOrderHom ≫ splitLast = 𝟙 ⦋1⦌)
    | 1 => exact congrArg (g.unop 1 ≫ ·) (by decide : SimplexCategory.Hom.mk
        (longVertices 1).toOrderHom ≫ 𝟙 ⦋2⦌ = SimplexCategory.δ (1 : Fin 3))

end Configuration

variable {J K : Type} [SmallCategory J] {φ : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ J}
  {M P T : J ⥤ SSet.{0}} {Y : TangleGeneral.Local.Diagram 2} {η : φ ⋙ M ⟶ Y} {i : P ⟶ T}
  {w : K → ((φ ⋙ T).obj (op (cellIndex 1 2))) _⦋0⦌}
  {r : K → ((φ ⋙ T).obj (op (cellIndex 2 1))) _⦋0⦌}

/-- **Unit data exchange boxes.**  Let `w k` and `r k` be stacked, with all their faces outside the
first box of `r k` and the long box of `w k` in `P`.  If every map out of `P` takes the lower half
of `w k` and the bottom of `r k` to the unit of an adjunction and the second box of `r k` to
something invertible, then the first boxes generate if and only if the long boxes do. -/
theorem isGeneratedAlong_firstBox_iff (hM : Canon.IsInjectivelyFibrant M) (hY : IsPlane Y) [Mono i]
    (h : ∀ k, IsStacked (w k) (r k)) (hf : ∀ k, IsFilled (w k) (r k) (Functor.whiskerLeft φ i))
    {c : K → ((φ ⋙ P).obj (op (cellIndex 1 1))) _⦋0⦌}
    {b : K → ((φ ⋙ P).obj (op (cellIndex 2 0))) _⦋0⦌}
    {s : K → ((φ ⋙ P).obj (op (cellIndex 1 1))) _⦋0⦌}
    (hc : ∀ k, (i.app _).app _ (c k) = ((φ ⋙ T).map (planeMap (K := cellIndex 1 1) (𝟙 ⦋1⦌)
      (SimplexCategory.δ (2 : Fin 3))).op).app (op ⦋0⦌) (w k))
    (hb : ∀ k, (i.app _).app _ (b k) = ((φ ⋙ T).map (planeMap (K := cellIndex 2 0) (𝟙 ⦋2⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op).app (op ⦋0⦌) (r k))
    (hs : ∀ k, (i.app _).app _ (s k) = ((φ ⋙ T).map (planeMap (K := cellIndex 1 1)
      (SimplexCategory.δ (0 : Fin 3)) (𝟙 ⦋1⦌)).op).app (op ⦋0⦌) (r k))
    (hu : ∀ k (z : (mapSpace P M) _⦋0⦌), IsUnitSquare hY.isSegalSpace_row hY.isSegalSpace_column
      ((η.app (op (cellIndex 1 1))).app (op ⦋0⦌) (pointValue z (c k)))
      ((η.app (op (cellIndex 2 0))).app (op ⦋0⦌) (pointValue z (b k))))
    (hi : ∀ k (z : (mapSpace P M) _⦋0⦌),
      (HoArrow.ofEdge (X := (NUpleSimplicialSpace.cells 1 Y) _⦋1⦌)
        ((η.app (op (cellIndex 1 1))).app (op ⦋0⦌) (pointValue z (s k)))).IsIso)
    {p₁ p₂ : K → (unitBoundary.toDiagram ⟶ φ ⋙ P)}
    (h₁ : ∀ k, unitBoundary.ι ≫ elementHom (firstBox (r k)) = p₁ k ≫ Functor.whiskerLeft φ i)
    (h₂ : ∀ k, unitBoundary.ι ≫ elementHom (longBox (w k)) = p₂ k ≫ Functor.whiskerLeft φ i) :
    IsGeneratedAlong η i unitBoundary.ι (fun k => elementHom (firstBox (r k))) p₁ ↔
      IsGeneratedAlong η i unitBoundary.ι (fun k => elementHom (longBox (w k))) p₂ := by
  have (d : (Fin 2 → SimplexCategory)ᵒᵖ) : Mono ((Functor.whiskerLeft φ i).app d) :=
    inferInstanceAs (Mono (i.app (φ.obj d)))
  have : Mono (Functor.whiskerLeft φ i) := NatTrans.mono_of_mono_app _
  choose p hp using fun k => exists_comp_eq_of_mem_range (Functor.whiskerLeft φ i)
    (shapeMap (pairOld_le.trans pairCell_le) ≫ pairConfiguration (h k))
    fun d l f => (hf k).mem_range (h k) f
  have key := isGeneratedAlong_upperLeft_iff (η := η) (i := i) hM hY (fun k => (hp k).symm)
    fun k z => readAlong_mem_unitClasses hY (h k) (hp k).symm (hc k) (hb k) (hs k) z (hu k z)
      (hi k z)
  simp only [upperLeft_pairConfiguration, long_pairConfiguration] at key
  convert key using 2 <;> refine funext fun k => (cancel_mono (Functor.whiskerLeft φ i)).1 ?_
  · rw [← h₁, Category.assoc, hp, ← upperLeft_pairConfiguration (h k)]
    rfl
  · rw [← h₂, Category.assoc, hp, ← long_pairConfiguration (h k)]
    rfl

end Supplements
