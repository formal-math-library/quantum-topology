import Canon.Other.Proofs.Lemmas.HigherCategory.SimplicialSpace.SplitFirst
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.Assembly
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.Restriction

/-!
# Directions and slices

The first direction of a multi-simplicial space is its slicing along the first index, and the
first direction of a slice is the second direction, naturally in the fixed indices.
-/

open CategoryTheory Simplicial Opposite

universe u

namespace Canon.MultiSimplex

/-- A multi-index without its first entry. -/
def tail (n : ℕ) : MultiSimplex (n + 1) ⥤ MultiSimplex n :=
  (splitFirst n).functor ⋙ CategoryTheory.Prod.snd _ _

end Canon.MultiSimplex

namespace Canon.MultiSimplicialSpace

open MultiSimplex

variable {n : ℕ}

/-- The indices of the slice are those of the first direction. -/
private def firstIndexIso (a : SimplexCategory) (k : MultiSimplex (n + 1)) :
    (cons n).obj (a, (tail n).obj k) ≅ (directionFunctor 0 k).obj a :=
  Pi.isoMk fun j ↦ Fin.cases (Iso.refl a) (fun i ↦ Iso.refl (k i.succ)) j

/-- The lines in the first direction are those of the slice. -/
def directionFirstIso (X : MultiSimplicialSpace.{u} (n + 1)) :
    (tail n).op ⋙ X.slice.flip ≅ (directions 0).obj X :=
  NatIso.ofComponents
    (fun k ↦ NatIso.ofComponents
      (fun a ↦ X.mapIso (firstIndexIso a.unop k.unop).symm.op) fun {a b} f ↦ by
        change X.map _ ≫ X.map _ = X.map _ ≫ X.map _
        rw [← Functor.map_comp, ← Functor.map_comp]
        refine congrArg X.map (Quiver.Hom.unop_inj (funext fun j ↦ ?_))
        cases j using Fin.cases with
        | zero => rfl
        | succ j => rfl)
    fun {k k'} g ↦ by
      refine NatTrans.ext (funext fun a ↦ ?_)
      change X.map _ ≫ X.map _ = X.map _ ≫ X.map _
      rw [← Functor.map_comp, ← Functor.map_comp]
      refine congrArg X.map (Quiver.Hom.unop_inj (funext fun j ↦ ?_))
      cases j using Fin.cases with
      | zero => rfl
      | succ j => rfl

/-- The indices of the first direction of a slice are those of the second direction. -/
private def secondIndexIso (b : SimplexCategory) (a : SimplexCategory) (k : MultiSimplex (n + 1)) :
    (cons (n + 1)).obj (b, (directionFunctor 0 k).obj a) ≅
      (directionFunctor 1 ((cons (n + 1)).obj (b, k))).obj a :=
  Pi.isoMk fun j ↦ Fin.cases (Iso.refl b)
    (fun i ↦ Fin.cases (Iso.refl a) (fun l ↦ Iso.refl (k l.succ)) i) j

/-- The lines in the first direction of a slice are those in the second direction. -/
def directionSecondIso (X : MultiSimplicialSpace.{u} (n + 2)) (b : SimplexCategory) :
    (directions 0).obj (X.slice.obj (op b)) ≅
      (((Functor.curry.obj (cons (n + 1))).obj b).op ⋙ (directions 1).obj X) :=
  NatIso.ofComponents
    (fun k ↦ NatIso.ofComponents
      (fun a ↦ X.mapIso (secondIndexIso b a.unop k.unop).symm.op) fun {a a'} f ↦ by
        change X.map _ ≫ X.map _ = X.map _ ≫ X.map _
        rw [← Functor.map_comp, ← Functor.map_comp]
        refine congrArg X.map (Quiver.Hom.unop_inj (funext fun j ↦ ?_))
        cases j using Fin.cases with
        | zero => rfl
        | succ j => cases j using Fin.cases with
          | zero => rfl
          | succ l => rfl)
    fun {k k'} g ↦ by
      refine NatTrans.ext (funext fun a ↦ ?_)
      change X.map _ ≫ X.map _ = X.map _ ≫ X.map _
      rw [← Functor.map_comp, ← Functor.map_comp]
      refine congrArg X.map (Quiver.Hom.unop_inj (funext fun j ↦ ?_))
      cases j using Fin.cases with
      | zero => rfl
      | succ j => cases j using Fin.cases with
        | zero => rfl
        | succ l => rfl

end Canon.MultiSimplicialSpace
