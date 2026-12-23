import Canon.Lemmas.Supplements.CobordismAction.Proofs.Bending.Spread
import Canon.Lemmas.FurtherTheorems.TangleHypothesis.Proofs.MappingSpaces
import Canon.TangleGeneral.Values.Proofs.BaseStep.Attach

/-!
# The middle of three directions

Fix the middle index of a diagram in three directions at `n`.  Maps out of a box are those out of a
square into the diagram with middle index `1`, and maps out of its boundary are those out of the
boundary of the square, when the diagram is contractible at the middle index `0`.

## Main definitions

* `Supplements.insertMiddle n`: two indices with `n` in the middle.

## Main results

* `Supplements.isInjectivelyFibrant_insertMiddle`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CobordismLow.Local (hullBoundary)
open TangleGeneral.Values
open Canon (mapSpace)

noncomputable section

namespace Supplements

/-- The entries of a multi-index with `n` in the middle. -/
def middleEntry (n : SimplexCategory) (j : Fin 3) : (Fin 2 → SimplexCategory) ⥤ SimplexCategory :=
  match j with
  | 0 => Pi.eval (fun _ : Fin 2 => SimplexCategory) 1
  | 1 => (Functor.const _).obj n
  | 2 => Pi.eval (fun _ : Fin 2 => SimplexCategory) 0

/-- The multi-index with the entries `(b, n, a)` of `(a, b)`. -/
def insertMiddle (n : SimplexCategory) :
    (Fin 2 → SimplexCategory)ᵒᵖ ⥤ (Fin 3 → SimplexCategory)ᵒᵖ :=
  (Functor.pi' (middleEntry n)).op

/-- The entries of a multi-index without the middle one. -/
def outerEntry (j : Fin 2) : (Fin 3 → SimplexCategory) ⥤ SimplexCategory :=
  match j with
  | 0 => Pi.eval (fun _ : Fin 3 => SimplexCategory) 2
  | 1 => Pi.eval (fun _ : Fin 3 => SimplexCategory) 0

/-- The multi-index without the middle entry. -/
def dropMiddle : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ (Fin 2 → SimplexCategory)ᵒᵖ :=
  (Functor.pi' outerEntry).op

/-- The map of multi-indices given by one of the middle entries. -/
def middleHom {n : SimplexCategory} {d : (Fin 3 → SimplexCategory)ᵒᵖ} (x : d.unop 1 ⟶ n) :
    (insertMiddle n).obj (dropMiddle.obj d) ⟶ d :=
  Quiver.Hom.op fun j => match j with
    | 0 => 𝟙 (d.unop 0)
    | 1 => x
    | 2 => 𝟙 (d.unop 2)

/-- The maps given by the middle entries are natural. -/
theorem middleHom_naturality {n : SimplexCategory} {d d' : (Fin 3 → SimplexCategory)ᵒᵖ} (f : d ⟶ d')
    (x : d.unop 1 ⟶ n) : (insertMiddle n).map (dropMiddle.map f) ≫ middleHom (f.unop 1 ≫ x) =
      middleHom x ≫ f :=
  Quiver.Hom.unop_inj (funext fun j => match j with
    | 0 => (Category.id_comp (f.unop 0)).trans (Category.comp_id (f.unop 0)).symm
    | 1 => Category.comp_id (f.unop 1 ≫ x)
    | 2 => (Category.id_comp (f.unop 2)).trans (Category.comp_id (f.unop 2)).symm)

/-- Putting an entry in the middle and forgetting it changes nothing. -/
def insertDrop (n : SimplexCategory) : 𝟭 _ ⟶ insertMiddle n ⋙ dropMiddle where
  app k := Quiver.Hom.op fun j => match j with
    | 0 => 𝟙 (k.unop 0)
    | 1 => 𝟙 (k.unop 1)
  naturality _ _ f := Quiver.Hom.unop_inj (funext fun j => match j with
    | 0 => (Category.id_comp (f.unop 0)).trans (Category.comp_id (f.unop 0)).symm
    | 1 => (Category.id_comp (f.unop 1)).trans (Category.comp_id (f.unop 1)).symm)

/-- The map given by the middle entry `n` is the identity. -/
theorem insertMiddle_insertDrop (n : SimplexCategory) (k : (Fin 2 → SimplexCategory)ᵒᵖ) :
    (insertMiddle n).map ((insertDrop n).app k) ≫ middleHom (𝟙 n) = 𝟙 _ :=
  Quiver.Hom.unop_inj (funext fun j => match j with
    | 0 => Category.comp_id (𝟙 (k.unop 1))
    | 1 => Category.comp_id (𝟙 n)
    | 2 => Category.comp_id (𝟙 (k.unop 0)))

/-- Fixing the middle index keeps injectively fibrant diagrams. -/
theorem isInjectivelyFibrant_insertMiddle {Y : TangleGeneral.Local.Diagram 3}
    (hY : Canon.IsInjectivelyFibrant Y) (n : SimplexCategory) :
    Canon.IsInjectivelyFibrant (insertMiddle n ⋙ Y) :=
  FurtherTheorems.TangleHypothesis.isInjectivelyFibrant_comp (T := insertMiddle n) (R := dropMiddle)
    ((Pi.eval (fun _ : Fin 3 => SimplexCategory) 1).op ⋙ yoneda.obj n) middleHom
    middleHom_naturality (insertDrop n) (fun _ => 𝟙 n) (fun _ => Category.comp_id (𝟙 n))
    (insertMiddle_insertDrop n) hY

variable {K : Fin 3 → SimplexCategory} {s t : Faces K} {Y : TangleGeneral.Local.Diagram 3}

variable (K) in
/-- The faces with only one vertex in the middle direction. -/
def idleFaces : Faces K where
  carrier := {G | 0 ∈ G.2 → (G.1 1).card ≤ 1}
  lower' _ _ hle h hl := (Finset.card_le_card (hle.1 1)).trans (h (hle.2 hl))

/-- The vertices of a face. -/
theorem apply_mem_labelledFace {N : ℕ} {K : Fin N → SimplexCategory}
    {d : (Fin N → SimplexCategory)ᵒᵖ} (f : op K ⟶ d) (i : Fin N) (x : Fin ((d.unop i).len + 1)) :
    (f.unop i).toOrderHom x ∈ (labelledFace f).1 i :=
  Finset.mem_image_of_mem _ (Finset.mem_univ x)

/-- A face with the first of its middle vertices. -/
def firstMiddle {d : (Fin 3 → SimplexCategory)ᵒᵖ} (f : op K ⟶ d) :
    op K ⟶ (insertMiddle ⦋0⦌).obj (dropMiddle.obj d) :=
  Quiver.Hom.op fun j => match j with
    | 0 => f.unop 0
    | 1 => SimplexCategory.const ⦋0⦌ (K 1) ((f.unop 1).toOrderHom 0)
    | 2 => f.unop 2

/-- It has fewer vertices. -/
theorem labelledFace_firstMiddle_le {d : (Fin 3 → SimplexCategory)ᵒᵖ} (f : op K ⟶ d) :
    labelledFace (firstMiddle f) ≤ labelledFace f := by
  refine Prod.le_def.2 ⟨fun i y hy => ?_, ((labelledFace_snd _).trans (labelledFace_snd f).symm).le⟩
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hy
  match i with
  | 0 => exact apply_mem_labelledFace f 0 x
  | 1 => exact apply_mem_labelledFace f 1 0
  | 2 => exact apply_mem_labelledFace f 2 x

/-- In an idle face all middle vertices are one. -/
theorem apply_eq_of_idle {d : (Fin 3 → SimplexCategory)ᵒᵖ} {f : op K ⟶ d}
    (h : labelledFace f ∈ idleFaces K) (x y : Fin ((d.unop 1).len + 1)) :
    (f.unop 1).toOrderHom x = (f.unop 1).toOrderHom y :=
  Finset.card_le_one.1 (h ((labelledFace_snd f).symm ▸ Finset.mem_univ _)) _
    (apply_mem_labelledFace f 1 x) _ (apply_mem_labelledFace f 1 y)

/-- Maps out of an idle shape are its maps at the middle index `0`. -/
theorem isIso_readAlong_idle (hs : s ≤ idleFaces K) :
    IsIso (readAlong (𝟙 (insertMiddle ⦋0⦌ ⋙ Y))
      (𝟙 (insertMiddle ⦋0⦌ ⋙ (shape s).toDiagram))) := by
  refine isIso_readAlong (φ := insertMiddle ⦋0⦌) (R := dropMiddle)
    (X := insertMiddle ⦋0⦌ ⋙ (shape s).toDiagram) (D := (shape s).toDiagram) (x := 𝟙 _)
    { app := fun d =>
        { app := fun l => ↾fun f => ⟨firstMiddle f.1, s.lower (labelledFace_firstMiddle_le _) f.2⟩
          naturality := fun _ _ _ => rfl }
      naturality := fun d d' b => ?_ } (fun {d l} f => middleHom (SimplexCategory.const _ ⦋0⦌ 0))
      (fun b _ => middleHom_naturality b (SimplexCategory.const _ ⦋0⦌ 0)) (fun _ _ => rfl)
      (fun d l z => ?_) (insertDrop ⦋0⦌).app
      (fun k l w => ?_) (fun k l w => ?_) Y
  · ext l f
    refine Subtype.ext (Quiver.Hom.unop_inj (funext fun j => ?_))
    match j with
    | 0 => rfl
    | 1 => exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
        apply_eq_of_idle (hs f.2) _ _))
    | 2 => rfl
  · refine Subtype.ext (Quiver.Hom.unop_inj (funext fun j => ?_))
    match j with
    | 0 => exact Category.id_comp (z.1.unop 0)
    | 1 => exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
        apply_eq_of_idle (hs z.2) _ _))
    | 2 => exact Category.id_comp (z.1.unop 2)
  · refine Subtype.ext (Quiver.Hom.unop_inj (funext fun j => ?_))
    match j with
    | 0 => exact (Category.id_comp (w.1.unop 0)).symm
    | 1 => exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
        apply_eq_of_idle (hs w.2) _ _))
    | 2 => exact (Category.id_comp (w.1.unop 2)).symm
  · exact (congrArg (fun x : ⦋0⦌ ⟶ ⦋0⦌ => (insertMiddle ⦋0⦌).map ((insertDrop ⦋0⦌).app k) ≫
      middleHom (d := (insertMiddle ⦋0⦌).obj k) x) (Subsingleton.elim _ _)).trans
        (insertMiddle_insertDrop ⦋0⦌ k)

/-- Idle faces do not matter when the diagram is contractible at the middle index `0`. -/
theorem isWeakEquivalence_precomp_idle (hY : Canon.IsInjectivelyFibrant Y)
    (h₀ : ∀ k, Canon.IsWeakEquivalence (CartesianMonoidalCategory.toUnit
      (Y.obj ((insertMiddle ⦋0⦌).obj k)))) (hst : s ≤ t) (ht : t ≤ idleFaces K) :
    Canon.IsWeakEquivalence (mapSpace.precomp (shapeMap hst) Y) := by
  have h₁ := isIso_readAlong_idle (Y := Y) (hst.trans ht)
  have h₂ := isIso_readAlong_idle (Y := Y) ht
  refine (Canon.IsWeakEquivalence.comp_iff_left (Canon.IsWeakEquivalence.of_isIso
    (readAlong (𝟙 (insertMiddle ⦋0⦌ ⋙ Y)) (𝟙 (insertMiddle ⦋0⦌ ⋙ (shape s).toDiagram))))).1 ?_
  rw [precomp_readAlong, Category.id_comp, ← Category.comp_id (Functor.whiskerLeft _ _),
    ← readAlong_precomp]
  exact (Canon.IsWeakEquivalence.of_isIso _).comp
    (isWeakEquivalence_precomp_of_contractible (isInjectivelyFibrant_insertMiddle hY ⦋0⦌) h₀ _)

/-- Idle faces may be added. -/
theorem isWeakEquivalence_precomp_sup_idle (hY : Canon.IsInjectivelyFibrant Y)
    (h₀ : ∀ k, Canon.IsWeakEquivalence (CartesianMonoidalCategory.toUnit
      (Y.obj ((insertMiddle ⦋0⦌).obj k)))) (s : Faces K) (ht : t ≤ idleFaces K) :
    Canon.IsWeakEquivalence (mapSpace.precomp (shapeMap (le_sup_left : s ≤ s ⊔ t)) Y) := by
  have := Canon.mapSpace.fibration_precomp (shapeMap (inf_le_left : s ⊓ t ≤ s)) hY
  have := Canon.mapSpace.kanComplex (X := (shape (s ⊓ t)).toDiagram) hY
  have := Canon.mapSpace.kanComplex (X := (shape t).toDiagram) hY
  exact Canon.IsWeakEquivalence.of_isPullback (isWeakEquivalence_precomp_idle hY h₀ inf_le_right ht)
    (Canon.mapSpace.isPullback_precomp (isPushout_shape_sup s t) Y)

end Supplements
