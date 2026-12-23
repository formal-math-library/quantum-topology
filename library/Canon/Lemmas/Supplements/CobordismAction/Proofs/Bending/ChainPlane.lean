import Canon.CobordismLow.Powers.Proofs.Completeness
import Canon.FusionFieldTheory.Proofs.Extension.ArrowTarget
import Canon.Lemmas.FurtherTheorems.TangleHypothesis.Proofs.MappingSpaces
import Canon.TangleGeneral.Values.Proofs.ClassTransfer.Bridge

/-!
# Planes of chains

The cells of a symmetric monoidal complete threefold Segal space with a chain of `q` arrows in the
last direction form a plane in the first two directions.

## Main results

* `Supplements.isPlane_chainPlane`
-/

open CategoryTheory Simplicial Opposite HigherCat
open FusionFieldTheory (appendIndex)
open TangleGeneral.Values

noncomputable section

namespace Supplements

/-- The first two directions, with `q` in the last one and one label. -/
abbrev chainPlane (q : SimplexCategory) :
    (Fin 2 → SimplexCategory)ᵒᵖ ⥤ CobordismLow.Local.Index 3 :=
  (appendIndex q).op ⋙ atLabels 1 3

/-- A map of multi-indices whose last entry is given. -/
def appendHom {q : SimplexCategory} {d : Fin 3 → SimplexCategory} (x : d 2 ⟶ q) :
    d ⟶ (appendIndex (n := 2) q).obj fun j => d j.castSucc := fun i => match i with
  | 0 => 𝟙 (d 0)
  | 1 => 𝟙 (d 1)
  | 2 => x

/-- Fixing the last index keeps injectively fibrant diagrams. -/
theorem isInjectivelyFibrant_appendIndex {Y : TangleGeneral.Local.Diagram 3}
    (hY : Canon.IsInjectivelyFibrant Y) (q : SimplexCategory) :
    Canon.IsInjectivelyFibrant ((appendIndex (n := 2) q).op ⋙ Y) := by
  refine FurtherTheorems.TangleHypothesis.isInjectivelyFibrant_comp (T := (appendIndex (n := 2) q).op)
    (R := (Pi.comap (fun _ : Fin 3 => SimplexCategory) (Fin.castSucc (n := 2))).op)
    ((Pi.eval (fun _ : Fin 3 => SimplexCategory) 2).op ⋙ yoneda.obj q)
    (fun {d} x => (appendHom x).op) (fun {d d'} f x => ?_)
    { app := fun k => Quiver.Hom.op (fun i => match i with
        | 0 => (𝟙 (k.unop 0))
        | 1 => (𝟙 (k.unop 1)))
      naturality := fun k k' f => ?_ } (fun k => 𝟙 q) (fun {k k'} f => ?_) (fun k => ?_) hY
  · refine Quiver.Hom.unop_inj (funext fun i => ?_)
    match i with
    | 0 => exact (Category.id_comp (f.unop 0)).trans (Category.comp_id (f.unop 0)).symm
    | 1 => exact (Category.id_comp (f.unop 1)).trans (Category.comp_id (f.unop 1)).symm
    | 2 => exact Category.comp_id (f.unop 2 ≫ x)
  · refine Quiver.Hom.unop_inj (funext fun i => ?_)
    match i with
    | 0 => exact (Category.id_comp (f.unop 0)).trans (Category.comp_id (f.unop 0)).symm
    | 1 => exact (Category.id_comp (f.unop 1)).trans (Category.comp_id (f.unop 1)).symm
  · exact Category.comp_id (𝟙 q)
  · refine Quiver.Hom.unop_inj (funext fun i => ?_)
    match i with
    | 0 => exact Category.comp_id (𝟙 (k.unop 0))
    | 1 => exact Category.comp_id (𝟙 (k.unop 1))
    | 2 => exact Category.comp_id (𝟙 q)

/-- **The plane of chains of a target.** -/
theorem isPlane_chainPlane {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hC : IsSymmetricMonoidalComplete C) (q : SimplexCategory) :
    IsPlane (chainPlane q ⋙ CobordismLow.Local.model C) :=
  have h := (FusionFieldTheory.isSymmetricMonoidalComplete_fixLast
    (CobordismLow.Local.isSymmetricMonoidalComplete_curry_model hC) q).2 (1 : ℕ)
  ⟨isInjectivelyFibrant_appendIndex (isInjectivelyFibrant_atLabels
    (CobordismLow.Local.isInjectivelyFibrant_model
      (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC)) 1) q, h.1, h.2.2 1⟩

end Supplements
