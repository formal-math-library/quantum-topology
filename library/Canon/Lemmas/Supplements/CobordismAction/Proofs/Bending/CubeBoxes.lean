import Canon.Lemmas.Supplements.CobordismAction.Proofs.Bending.MiddleIndex
import Canon.Lemmas.Supplements.CobordismAction.Proofs.Bending.PlaneBoxes
import Canon.Lemmas.Supplements.CobordismAction.Proofs.Bending.TensorCube

/-!
# Boxes with a chain in the cube

A box with a chain of arrows in the last direction is attached along its faces that have only one
vertex in one of the first two directions.  In the three directions of a box, its number of tensor
factors included, it is a cube attached along its boundary.

## Main definitions

* `Supplements.boxToCube q`: a box with a chain, among the indices of the cube.

## Main results

* `Supplements.areAttached_cube_iff`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CobordismGeneral.Generation (cubeIndex)
open CobordismLow.Local (unitIndex Index part hullBoundary)
open CobordismSingularities (AreAttached loopedFaces)
open TangleGeneral.Values
open Canon (mapSpace)

noncomputable section

namespace Supplements

/-- The sides of the cube in its first and its last direction. -/
def sideFaces : Faces (cubeIndex 3) where
  carrier := {G | 0 ∈ G.2 → (G.1 0).card ≤ 1 ∨ (G.1 2).card ≤ 1}
  lower' _ _ hle h hl := (h (hle.2 hl)).imp (Finset.card_le_card (hle.1 0)).trans
    (Finset.card_le_card (hle.1 2)).trans

/-- The other sides of the cube have only one vertex in the middle direction. -/
theorem sideFaces_sup_idleFaces :
    sideFaces ⊔ idleFaces (cubeIndex 3) = hullBoundary 1 (cubeIndex 3) := by
  have hl : ∀ B : Finset (Fin 1), B = Finset.univ ↔ 0 ∈ B := by decide
  have hc : ∀ A : Finset (Fin 2), (0 ∈ A ∧ Fin.last 1 ∈ A) ↔ ¬A.card ≤ 1 := by decide
  refine SetLike.ext fun G => ⟨?_, fun h => or_iff_not_imp_right.2 fun h' l => by_contra fun hn =>
    h ⟨fun i => (hc _).2 ?_, (hl _).2 l⟩⟩
  · rintro (h | h) ⟨ha, l⟩
    · exact (h ((hl _).1 l)).elim ((hc _).1 (ha 0)) ((hc _).1 (ha 2))
    · exact (hc _).1 (ha 1) (h ((hl _).1 l))
  · match i with
    | 0 => exact fun hi => hn (Or.inl hi)
    | 1 => exact fun hi => h' fun _ => hi
    | 2 => exact fun hi => hn (Or.inr hi)

/-- A map out of the square as a map out of the cube. -/
def cubeOfSquare {k : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op unitIndex ⟶ k) :
    op (cubeIndex 3) ⟶ (insertMiddle ⦋1⦌).obj k :=
  Quiver.Hom.op fun j => match j with
    | 0 => f.unop 1
    | 1 => 𝟙 ⦋1⦌
    | 2 => f.unop 0

/-- A map out of the cube as a map out of the square. -/
def squareOfCube {d : (Fin 3 → SimplexCategory)ᵒᵖ} (f : op (cubeIndex 3) ⟶ d) :
    op unitIndex ⟶ dropMiddle.obj d :=
  Quiver.Hom.op fun j => match j with
    | 0 => f.unop 2
    | 1 => f.unop 0

/-- The sides of the cube are those over the boundary of the square. -/
theorem labelledFace_mem_sideFaces {d : (Fin 3 → SimplexCategory)ᵒᵖ} (f : op (cubeIndex 3) ⟶ d) :
    labelledFace f ∈ sideFaces ↔
      labelledFace (squareOfCube f) ∈ CobordismLow.Local.boundary 1 unitIndex := by
  have hl : (0 : Fin 1) ∈ (labelledFace f).2 := by
    rw [labelledFace_snd]
    exact Finset.mem_univ _
  have hu : ∀ A : Finset (Fin 2), ¬A.card ≤ 1 → A = Finset.univ := by decide
  refine ⟨fun h e => ?_, fun h _ => by_contra fun hn => h (Prod.ext (funext fun i => ?_)
    (labelledFace_snd _))⟩
  · rcases h hl with hc | hc
    · exact absurd ((congrArg (fun G => (G.1 1).card) e).symm.le.trans hc) (by decide)
    · exact absurd ((congrArg (fun G => (G.1 0).card) e).symm.le.trans hc) (by decide)
  · match i with
    | 0 => exact hu _ fun hc => hn (Or.inr hc)
    | 1 => exact hu _ fun hc => hn (Or.inl hc)

/-- The boundary of the square in the sides of the cube. -/
def sideShape : unitBoundary.toDiagram ⟶ insertMiddle ⦋1⦌ ⋙ (shape sideFaces).toDiagram where
  app k :=
    { app := fun l => ↾fun f => ⟨cubeOfSquare f.1, (labelledFace_mem_sideFaces _).2
        ((congrArg (· ∈ CobordismLow.Local.boundary 1 unitIndex)
          (show labelledFace (squareOfCube (cubeOfSquare f.1)) = labelledFace f.1 from
            Prod.ext (funext fun i => match i with
              | 0 => rfl
              | 1 => rfl) ((labelledFace_snd _).trans (labelledFace_snd _).symm))).mpr f.2)⟩
      naturality := fun _ _ _ => rfl }
  naturality k k' a := by
    ext l f
    refine Subtype.ext (Quiver.Hom.unop_inj (funext fun j => ?_))
    match j with
    | 0 => rfl
    | 1 => exact (Category.comp_id (𝟙 ⦋1⦌)).symm
    | 2 => rfl

/-- Maps out of the sides of the cube are maps out of the boundary of the square. -/
theorem isIso_readAlong_sideShape (Y : TangleGeneral.Local.Diagram 3) :
    IsIso (readAlong (𝟙 (insertMiddle ⦋1⦌ ⋙ Y)) sideShape) := by
  refine isIso_readAlong (φ := insertMiddle ⦋1⦌) (R := dropMiddle)
    (X := unitBoundary.toDiagram) (D := (shape sideFaces).toDiagram) (x := sideShape)
    { app := fun d =>
        { app := fun l => ↾fun f => ⟨squareOfCube f.1, (labelledFace_mem_sideFaces _).1 f.2⟩
          naturality := fun _ _ _ => rfl }
      naturality := fun d d' b => ?_ } (fun {d l} f => middleHom (f.1.unop 1))
      (fun b z => middleHom_naturality b (z.1.unop 1)) (fun _ _ => rfl) (fun d l z => ?_)
      (insertDrop ⦋1⦌).app (fun k l w => ?_) (fun k l w => insertMiddle_insertDrop ⦋1⦌ k) Y
  · ext l f
    refine Subtype.ext (Quiver.Hom.unop_inj (funext fun j => ?_))
    match j with
    | 0 => rfl
    | 1 => rfl
  · refine Subtype.ext (Quiver.Hom.unop_inj (funext fun j => ?_))
    match j with
    | 0 => exact Category.id_comp (z.1.unop 0)
    | 1 => exact Category.comp_id (z.1.unop 1)
    | 2 => exact Category.id_comp (z.1.unop 2)
  · refine Subtype.ext (Quiver.Hom.unop_inj (funext fun j => ?_))
    match j with
    | 0 => exact (Category.id_comp (w.1.unop 0)).symm
    | 1 => exact (Category.id_comp (w.1.unop 1)).symm

variable (q : SimplexCategory)

/-- A box with a chain, among the indices of the cube. -/
def boxToCube : Index.mk 1 (boxIndex q) ⟶ (tensorCube q).obj (op (cubeIndex 3)) :=
  (𝟙 (SegalGamma.ofSimplex.obj (op ⦋1⦌)), Quiver.Hom.op fun j => match j with
    | 0 => 𝟙 ⦋1⦌
    | 1 => 𝟙 ⦋1⦌
    | 2 => 𝟙 q)

/-- A map to the edge that keeps a label hits both ends. -/
theorem mem_image_of_cutIndex_ne_zero {n : ℕ} {α : Fin (n + 1) →o Fin 2} (h : cutIndex α 1 ≠ 0)
    (x : Fin 2) : x ∈ Finset.univ.image α := by
  by_contra hx
  have hx' (i) : α i ≠ x := fun e => hx (Finset.mem_image.2 ⟨i, Finset.mem_univ i, e⟩)
  refine h ?_
  unfold cutIndex
  match x with
  | 0 =>
    rw [Finset.filter_false_of_mem fun i _ hi => hx' i ((Fin.lt_one_iff _).1 hi)]
    rfl
  | 1 =>
    rw [Finset.filter_true_of_mem fun i _ => (by decide : ∀ y : Fin 2, y ≠ 1 → y < 1) _ (hx' i),
      Finset.card_univ, Fintype.card_fin]
    exact Fin.ext (Nat.mod_self _)

/-- The boundary of the cube consists of looped faces of the box with a chain. -/
theorem face_mem_loopedFaces {d : (Fin 3 → SimplexCategory)ᵒᵖ} (f : op (cubeIndex 3) ⟶ d)
    (h : labelledFace f ∈ hullBoundary 1 (cubeIndex 3)) :
    CobordismLow.Local.face (boxToCube q ≫ (tensorCube q).map f) ∈
      loopedFaces (Set.Iic 1) (boxIndex q) := by
  intro hl
  by_contra hn
  have hu : ∀ A : Finset (Fin 2), ¬A.card ≤ 1 → (0 ∈ A ∧ Fin.last 1 ∈ A) := by decide
  refine h ⟨fun i => ?_, (labelledFace_snd _)⟩
  match i with
  | 0 => exact hu _ fun hc => hn ⟨1, Set.mem_Iic.2 le_rfl, hc⟩
  | 1 =>
    have key := mem_image_of_cutIndex_ne_zero (α := (f.unop 1).toOrderHom)
      (CobordismLow.Local.mem_labels.1 hl)
    exact ⟨key _, key _⟩
  | 2 => exact hu _ fun hc => hn ⟨0, Fin.zero_le _, hc⟩

/-- The boundary of the cube in the looped faces of the box with a chain. -/
def cubeBoundary : (shape (hullBoundary 1 (cubeIndex 3))).toDiagram ⟶
    tensorCube q ⋙ (part (loopedFaces (Set.Iic 1) (boxIndex q))).toDiagram where
  app d :=
    { app := fun l => ↾fun f => ⟨boxToCube q ≫ (tensorCube q).map f.1, face_mem_loopedFaces q _ f.2⟩
      naturality := fun _ _ _ => rfl }
  naturality d d' a := by
    ext l f
    refine Subtype.ext ?_
    change boxToCube q ≫ (tensorCube q).map (f.1 ≫ a) =
      (boxToCube q ≫ (tensorCube q).map f.1) ≫ (tensorCube q).map a
    rw [Functor.map_comp, Category.assoc]

/-- The plane of chains is the cube with one tensor factor. -/
def planeInCube : chainPlane q ≅ insertMiddle ⦋1⦌ ⋙ tensorCube q :=
  NatIso.ofComponents (fun k =>
    { hom := (𝟙 (SegalGamma.ofSimplex.obj (op ⦋1⦌)), Quiver.Hom.op fun j => match j with
        | 0 => 𝟙 (k.unop 0)
        | 1 => 𝟙 (k.unop 1)
        | 2 => 𝟙 q)
      inv := (𝟙 (SegalGamma.ofSimplex.obj (op ⦋1⦌)), Quiver.Hom.op fun j => match j with
        | 0 => 𝟙 (k.unop 0)
        | 1 => 𝟙 (k.unop 1)
        | 2 => 𝟙 q)
      hom_inv_id := Prod.ext (Category.comp_id _) (Quiver.Hom.unop_inj (funext fun j => match j with
        | 0 => Category.comp_id (𝟙 (k.unop 0))
        | 1 => Category.comp_id (𝟙 (k.unop 1))
        | 2 => Category.comp_id (𝟙 q)))
      inv_hom_id := Prod.ext (Category.comp_id _) (Quiver.Hom.unop_inj (funext fun j => match j with
        | 0 => Category.comp_id (𝟙 (k.unop 0))
        | 1 => Category.comp_id (𝟙 (k.unop 1))
        | 2 => Category.comp_id (𝟙 q))) }) fun {k k'} f => by
    refine Prod.ext ?_ (Quiver.Hom.unop_inj (funext fun j => ?_))
    · exact (Category.id_comp _).trans ((SegalGamma.ofSimplex.map_id (op ⦋1⦌)).symm.trans
        (Category.id_comp _).symm)
    · match j with
      | 0 => exact (Category.id_comp (f.unop 0)).trans (Category.comp_id (f.unop 0)).symm
      | 1 => exact (Category.id_comp (f.unop 1)).trans (Category.comp_id (f.unop 1)).symm
      | 2 => rfl

variable {q} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- The boundary of the square in the looped faces, through the cube and through the plane. -/
theorem sideShape_cubeBoundary (hs : sideFaces ≤ hullBoundary 1 (cubeIndex 3)) :
    sideShape ≫ Functor.whiskerLeft (insertMiddle ⦋1⦌) (shapeMap hs ≫ cubeBoundary q) =
      boundaryAlong q ≫ Functor.whiskerRight (planeInCube q).hom
        (part (loopedFaces (Set.Iic 1) (boxIndex q))).toDiagram := by
  ext k l f
  refine Subtype.ext (Prod.ext ?_ (Quiver.Hom.unop_inj (funext fun j => ?_)))
  · exact (Category.id_comp _).trans ((SegalGamma.ofSimplex.map_id (op ⦋1⦌)).trans
      (Category.id_comp _).symm)
  · match j with
    | 0 => exact (Category.comp_id (f.1.unop 0)).trans (Category.id_comp (f.1.unop 0)).symm
    | 1 => exact (Category.comp_id (f.1.unop 1)).trans (Category.id_comp (f.1.unop 1)).symm
    | 2 => rfl

/-- With no tensor factor a target has one value. -/
theorem isWeakEquivalence_toUnit_cubeTarget_zero (hC : IsSymmetricMonoidalComplete C)
    (k : (Fin 2 → SimplexCategory)ᵒᵖ) : Canon.IsWeakEquivalence
      (CartesianMonoidalCategory.toUnit ((cubeTarget C q).obj ((insertMiddle ⦋0⦌).obj k))) := by
  have h : ∀ d : Index 3, d.1 = (0 : ℕ) → Canon.IsWeakEquivalence
      (CartesianMonoidalCategory.toUnit ((CobordismLow.Local.model C).obj d)) := by
    rintro ⟨_, J⟩ rfl
    exact isWeakEquivalence_toUnit_model_zero
      (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC) J
  refine (Canon.IsWeakEquivalence.comp_iff_right
    (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit
      (tensorCube q ⋙ CobordismLow.Local.model C) ((insertMiddle ⦋0⦌).obj k))).1 ?_
  rw [CartesianMonoidalCategory.toUnit_unique (_ ≫ _) (CartesianMonoidalCategory.toUnit _)]
  exact h ((tensorCube q).obj ((insertMiddle ⦋0⦌).obj k)) rfl

/-- Maps out of the boundary of the cube are maps out of its sides in the first and last
direction. -/
theorem isWeakEquivalence_precomp_sideFaces (hC : IsSymmetricMonoidalComplete C)
    (hs : sideFaces ≤ hullBoundary 1 (cubeIndex 3)) :
    Canon.IsWeakEquivalence (mapSpace.precomp (shapeMap hs) (cubeTarget C q)) := by
  have key : ∀ (u : Faces (cubeIndex 3)) (_ : sideFaces ⊔ idleFaces _ = u) (hs : sideFaces ≤ u),
      Canon.IsWeakEquivalence (mapSpace.precomp (shapeMap hs) (cubeTarget C q)) := by
    rintro _ rfl _
    exact isWeakEquivalence_precomp_sup_idle (isInjectivelyFibrant_cubeTarget q hC)
      (isWeakEquivalence_toUnit_cubeTarget_zero hC) sideFaces le_rfl
  exact key _ sideFaces_sup_idleFaces hs

/-- The boundary of the box, through the cube and through the plane. -/
theorem readAlong_cubeBoundary (hs : sideFaces ≤ hullBoundary 1 (cubeIndex 3)) :
    readAlong (cubeTargetUnit C q) (cubeBoundary q) ≫
      mapSpace.precomp (shapeMap hs) (cubeTarget C q) ≫
        readAlong (𝟙 (insertMiddle ⦋1⦌ ⋙ cubeTarget C q)) sideShape =
      readAlong (𝟙 (chainPlane q ⋙ CobordismLow.Local.model C)) (boundaryAlong q) ≫
        mapSpace.postcomp _ (Functor.whiskerRight (planeInCube q).hom _ ≫
          Functor.whiskerLeft (insertMiddle ⦋1⦌) (cubeTargetUnit C q)) := by
  rw [← Category.assoc, readAlong_precomp, readAlong_comp, readAlong_postcomp, Category.id_comp,
    Category.comp_id, readAlong_whiskerRight, sideShape_cubeBoundary]

/-- Maps out of the looped faces of a box with a chain are maps out of the boundary of the cube. -/
theorem isWeakEquivalence_readAlong_cubeBoundary (hC : IsSymmetricMonoidalComplete C) :
    Canon.IsWeakEquivalence (readAlong (cubeTargetUnit C q) (cubeBoundary q)) := by
  have hs : sideFaces ≤ hullBoundary 1 (cubeIndex 3) := sideFaces_sup_idleFaces ▸ le_sup_left
  have := isIso_readAlong_sideShape (cubeTarget C q)
  refine (Canon.IsWeakEquivalence.comp_iff_left
    ((isWeakEquivalence_precomp_sideFaces hC hs).comp (.of_isIso
      (readAlong (𝟙 (insertMiddle ⦋1⦌ ⋙ cubeTarget C q)) sideShape)))).1 ?_
  rw [readAlong_cubeBoundary]
  have hg : Canon.IsLevelwiseWeakEquivalence (Functor.whiskerRight (planeInCube q).hom
      (CobordismLow.Local.model C) ≫ Functor.whiskerLeft (insertMiddle ⦋1⦌) (cubeTargetUnit C q)) :=
    fun k => (Canon.IsWeakEquivalence.of_isIso
      ((CobordismLow.Local.model C).map ((planeInCube q).hom.app k))).comp
        (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _ ((insertMiddle ⦋1⦌).obj k))
  exact (isWeakEquivalence_readAlong_boundaryAlong hC).comp
    (mapSpace.isWeakEquivalence_postcomp_of_levelwise hg (isPlane_chainPlane hC q).fibrant
      (isInjectivelyFibrant_insertMiddle (isInjectivelyFibrant_cubeTarget q hC) ⦋1⦌) _)

variable (q) in
/-- The cube in the box with a chain. -/
def cubeAlong : mapSpace.corep (op (cubeIndex 3)) ⟶
    tensorCube q ⋙ CobordismLow.Local.corep (Index.mk 1 (boxIndex q)) :=
  corepAlong (tensorCube q) (op (cubeIndex 3)) ≫
    Functor.whiskerLeft (tensorCube q) (mapSpace.corepMap (boxToCube q))

instance : IsIso (boxToCube q) :=
  ⟨(𝟙 (SegalGamma.ofSimplex.obj (op ⦋1⦌)), Quiver.Hom.op fun j => match j with
      | 0 => 𝟙 ⦋1⦌
      | 1 => 𝟙 ⦋1⦌
      | 2 => 𝟙 q),
    Prod.ext (Category.comp_id _) (Quiver.Hom.unop_inj (funext fun j => match j with
      | 0 => Category.comp_id (𝟙 ⦋1⦌)
      | 1 => Category.comp_id (𝟙 ⦋1⦌)
      | 2 => Category.comp_id (𝟙 q))),
    Prod.ext (Category.comp_id _) (Quiver.Hom.unop_inj (funext fun j => match j with
      | 0 => Category.comp_id (𝟙 ⦋1⦌)
      | 1 => Category.comp_id (𝟙 ⦋1⦌)
      | 2 => Category.comp_id (𝟙 q)))⟩

/-- Maps out of the box with a chain are maps out of the cube. -/
theorem isWeakEquivalence_readAlong_cubeAlong :
    Canon.IsWeakEquivalence (readAlong (cubeTargetUnit C q) (cubeAlong q)) := by
  have e : readAlong (cubeTargetUnit C q) (cubeAlong q) ≫ (mapSpace.evalCorep _ _).hom =
      (mapSpace.evalCorep (Index.mk 1 (boxIndex q)) (CobordismLow.Local.model C)).hom ≫
        (CobordismLow.Local.model C).map (boxToCube q) ≫ (cubeTargetUnit C q).app _ := by
    have h := readAlong_corepAlong (tensorCube q) (op (cubeIndex 3)) (cubeTargetUnit C q)
    have h' := FurtherTheorems.TangleHypothesis.precomp_corepMap (boxToCube q)
      (CobordismLow.Local.model C)
    rw [← Category.assoc, ← h', Category.assoc, ← h, ← Category.assoc, precomp_readAlong]
    rfl
  refine (Canon.IsWeakEquivalence.comp_iff_left (.of_isIso (mapSpace.evalCorep _ _).hom)).1 ?_
  rw [e]
  have h₁ : Canon.IsWeakEquivalence (mapSpace.evalCorep (Index.mk 1 (boxIndex q))
      (CobordismLow.Local.model C)).hom := .of_isIso _
  exact h₁.comp ((Canon.IsWeakEquivalence.of_isIso _).comp
    (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _ _))

variable {S S' : CobordismLow.Local.Diagram 3} {r : S ⟶ S'}

/-- An element at the box with a chain, over the cube. -/
theorem cubeAlong_elementMap (z : (S'.obj (Index.mk 1 (boxIndex q))) _⦋0⦌) :
    cubeAlong q ≫ Functor.whiskerLeft (tensorCube q) (CobordismLow.Slices.elementMap z) =
      elementHom (A := tensorCube q ⋙ S') ((S'.map (boxToCube q)).app (op ⦋0⦌) z) := by
  ext d l f
  refine (NatTrans.naturality_apply (S'.map (boxToCube q ≫ (tensorCube q).map f)) _ z).trans ?_
  rw [S'.map_comp, NatTrans.comp_app_apply]
  rfl

/-- **Boxes with a chain, in the cube.**  They are attached along their looped faces exactly when
they generate, in the cube, over their boundaries. -/
theorem areAttached_cube_iff (hC : IsSymmetricMonoidalComplete C) [Mono r] {K : Type}
    {z : K → (S'.obj (Index.mk 1 (boxIndex q))) _⦋0⦌}
    {s : K → ((part (loopedFaces (Set.Iic 1) (boxIndex q))).toDiagram ⟶ S)}
    (hs : ∀ k, s k ≫ r = (part (loopedFaces (Set.Iic 1) (boxIndex q))).ι ≫
      CobordismLow.Slices.elementMap (z k))
    {p : K → ((shape (hullBoundary 1 (cubeIndex 3))).toDiagram ⟶ tensorCube q ⋙ S)}
    (hp : ∀ k, (shape (hullBoundary 1 (cubeIndex 3))).ι ≫
      elementHom (A := tensorCube q ⋙ S') ((S'.map (boxToCube q)).app (op ⦋0⦌) (z k)) =
        p k ≫ Functor.whiskerLeft (tensorCube q) r) :
    AreAttached C r (part (loopedFaces (Set.Iic 1) (boxIndex q))).ι
        (fun k => CobordismLow.Slices.elementMap (z k)) ↔
      IsGeneratedAlong (cubeTargetUnit C q) r (shape (hullBoundary 1 (cubeIndex 3))).ι
        (fun k => elementHom (A := tensorCube q ⋙ S')
          ((S'.map (boxToCube q)).app (op ⦋0⦌) (z k))) p := by
  have (d : (Fin 3 → SimplexCategory)ᵒᵖ) : Mono ((Functor.whiskerLeft (tensorCube q) r).app d) :=
    inferInstanceAs (Mono (r.app ((tensorCube q).obj d)))
  have : Mono (Functor.whiskerLeft (tensorCube q) r) := NatTrans.mono_of_mono_app _
  have h₀ : (shape (hullBoundary 1 (cubeIndex 3))).ι ≫ cubeAlong q = cubeBoundary q ≫
      Functor.whiskerLeft (tensorCube q) (part (loopedFaces (Set.Iic 1) (boxIndex q))).ι := rfl
  have hp' : p = fun k => cubeBoundary q ≫ Functor.whiskerLeft (tensorCube q) (s k) :=
    funext fun k => (cancel_mono (Functor.whiskerLeft (tensorCube q) r)).1 (by
      rw [← hp, ← cubeAlong_elementMap, ← Category.assoc, h₀, Category.assoc, Category.assoc,
        ← Functor.whiskerLeft_comp, ← Functor.whiskerLeft_comp, hs])
  rw [hp']
  simp only [← cubeAlong_elementMap]
  exact areAttached_iff_isGeneratedAlong
    (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC)
    (isInjectivelyFibrant_cubeTarget q hC) h₀
    ((Bridge.isWeakEquivalence_iff _).1 isWeakEquivalence_readAlong_cubeAlong)
    ((Bridge.isWeakEquivalence_iff _).1 (isWeakEquivalence_readAlong_cubeBoundary hC)) hs

end Supplements
