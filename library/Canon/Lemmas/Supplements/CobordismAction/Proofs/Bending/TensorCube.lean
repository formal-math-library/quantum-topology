import Canon.CobordismLow.Powers.Proofs.Completeness
import Canon.FusionFieldTheory.Proofs.Extension.ArrowTarget
import Canon.TangleGeneral.Assembly.Proofs.Replacement
import Canon.TangleGeneral.Values.Proofs.Cube

/-!
# The cube of an edge, tensor factors and morphisms

A diagram with labels in three directions is read in the directions `(b; n, a)`, where `n` is a
number of tensor factors, `a` and `b` are the first two directions of the diagram and its last one
is fixed.  For each `b` a symmetric monoidal complete Segal space gives a plane, after injective
replacement.

## Main definitions

* `Supplements.tensorCube q`: the indices, `(b; n, a) ↦ (⟨n⟩; (a, b, q))`.
* `Supplements.cubeTarget C q`: a target, read in these directions.

## Main results

* `Supplements.isPlane_cubeTarget`
-/

open CategoryTheory Simplicial Opposite HigherCat
open FusionFieldTheory (fixLast appendIndex)
open CobordismGeneral.Values (consIndex)
open TangleGeneral.Values
open CobordismLow.Local (Index model)

noncomputable section

namespace Supplements

/-- The entries `(a, b, q)` of `(b; n, a)`. -/
def cubeEntries (q : SimplexCategory) : (Fin 3 → SimplexCategory) ⥤ (Fin 3 → SimplexCategory) where
  obj K i := match i with
    | 0 => K 2
    | 1 => K 0
    | 2 => q
  map f i := match i with
    | 0 => f 2
    | 1 => f 0
    | 2 => 𝟙 q
  map_id _ := funext fun i => match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
  map_comp _ _ := funext fun i => match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => (Category.comp_id (𝟙 q)).symm

/-- The index with `n` labels and the entries `(a, b, q)` at `(b; n, a)`. -/
def tensorCube (q : SimplexCategory) : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Index 3 :=
  Functor.prod' ((Pi.eval (fun _ : Fin 3 => SimplexCategory) 1).op ⋙ SegalGamma.ofSimplex)
    (cubeEntries q).op

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) (q : SimplexCategory)

/-- A target, read in the directions of the cube. -/
abbrev cubeTarget : TangleGeneral.Local.Diagram 3 :=
  Canon.InjectiveReplacement.obj (tensorCube q ⋙ model C)

/-- Reading a target. -/
abbrev cubeTargetUnit : tensorCube q ⋙ model C ⟶ cubeTarget C q :=
  Canon.InjectiveReplacement.unit _

/-- The multi-index with the first two entries and a chain of `q` arrows. -/
def cubeEntriesIso (b : SimplexCategory) (K : Fin 2 → SimplexCategory) :
    (appendIndex q).obj ((appendIndex b).obj fun j : Fin 1 => K j.succ) ≅
      (cubeEntries q).obj ((consIndex b 2).obj K) where
  hom i := match i with
    | 0 => 𝟙 (K 1)
    | 1 => 𝟙 b
    | 2 => 𝟙 q
  inv i := match i with
    | 0 => 𝟙 (K 1)
    | 1 => 𝟙 b
    | 2 => 𝟙 q
  hom_inv_id := funext fun i => match i with
    | 0 => Category.comp_id (𝟙 (K 1))
    | 1 => Category.comp_id (𝟙 b)
    | 2 => Category.comp_id (𝟙 q)
  inv_hom_id := funext fun i => match i with
    | 0 => Category.comp_id (𝟙 (K 1))
    | 1 => Category.comp_id (𝟙 b)
    | 2 => Category.comp_id (𝟙 q)

/-- With the second direction fixed, this is a bar construction. -/
def cubeTargetIso (M : CobordismLow.Local.Diagram 3) (b : SimplexCategory) :
    deloopingSpace ((fixLast b).obj ((fixLast q).obj (Functor.curry.obj M))) ≅
      (consIndex b 2).op ⋙ tensorCube q ⋙ M :=
  NatIso.ofComponents (fun K => M.mapIso (Iso.prod
    (Iso.refl (SegalGamma.ofSimplex.obj (op (K.unop 0))))
      (cubeEntriesIso q b K.unop).symm.op)) fun {K K'} f => by
      change (M.map _ ≫ M.map _) ≫ M.map _ = M.map _ ≫ M.map _
      rw [← M.map_comp, ← M.map_comp, ← M.map_comp]
      refine congrArg M.map (Prod.ext ?_ ?_)
      · change (SegalGamma.ofSimplex.map (f.unop 0).op ≫ 𝟙 _) ≫ 𝟙 _ =
          𝟙 _ ≫ SegalGamma.ofSimplex.map (f.unop 0).op
        rw [Category.comp_id, Category.comp_id, Category.id_comp]
      · refine Quiver.Hom.unop_inj (funext fun i => ?_)
        match i with
        | 0 => exact Category.id_comp (f.unop 1 ≫ 𝟙 (K.unop 1))
        | 1 => exact Category.id_comp (𝟙 b ≫ 𝟙 b)
        | 2 => exact Category.id_comp (𝟙 q ≫ 𝟙 q)

variable {C}

/-- Reading a symmetric monoidal complete Segal space gives an injectively fibrant diagram. -/
theorem isInjectivelyFibrant_cubeTarget (hC : IsSymmetricMonoidalComplete C) :
    Canon.IsInjectivelyFibrant (cubeTarget C q) :=
  Canon.InjectiveReplacement.isInjectivelyFibrant fun _ =>
    (CobordismLow.Local.isInjectivelyFibrant_model
      (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC)).kanComplex_obj _

/-- **With the second direction fixed this is a plane.** -/
theorem isPlane_cubeTarget (hC : IsSymmetricMonoidalComplete C) (b : SimplexCategory) :
    IsPlane ((consIndex b 2).op ⋙ cubeTarget C q) := by
  have hf := isInjectivelyFibrant_consIndex (isInjectivelyFibrant_cubeTarget q hC) b
  have hA := FusionFieldTheory.isSymmetricMonoidalComplete_fixLast
    (FusionFieldTheory.isSymmetricMonoidalComplete_fixLast
      (CobordismLow.Local.isSymmetricMonoidalComplete_curry_model hC) q) b
  let φ := (cubeTargetIso q (model C) b).hom ≫
    Functor.whiskerLeft (consIndex b 2).op (cubeTargetUnit C q)
  have hφ : ∀ K, IsWeakEquivalence (φ.app K) := fun K =>
    (isWeakEquivalence_of_isIso _).comp ((Bridge.isWeakEquivalence_iff _).1
      (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _ _))
  have hk : ∀ K, SSet.KanComplex ((deloopingSpace ((fixLast b).obj ((fixLast q).obj
      (Functor.curry.obj (model C))))).obj K) := fun K => (hA.2 _).2.1 _
  refine ⟨hf, TangleGeneral.isNFoldSegal_of_isWeakEquivalence φ hφ
    (hA.1.isNFoldSegal_deloopingSpace fun m K => (hA.2 m).2.1 K.unop) hk hf.kanComplex_obj,
    fun m => ?_⟩
  exact (isCompleteSegalSpace_iff_of_isWeakEquivalence
    (Functor.whiskerLeft (sliceFunctor 1 (zeroAfter 1 m)).op φ) (fun _ => hφ _) (fun _ => hk _)
      fun _ => hf.kanComplex_obj _).1
    (CobordismGeneral.DualPart.satisfiesCSS_deloopingSpace_succ (i := 0)
      (fun m => (hA.2 m).2.2 0) m)

end Supplements
