import Canon.Other.Proofs.HigherCategory.SegalSpace.IteratedDelooping
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Products.Basic

/-!
# Multi-simplicial spaces with two blocks of indices

The multi-indices in `k + n` directions are the pairs of one in the first `k` and one in the last
`n` directions, so `k`-fold simplicial objects in `n`-uple simplicial spaces are the
`(k + n)`-uple simplicial spaces.
-/

open CategoryTheory Opposite

universe u

namespace Canon

namespace MultiSimplex

/-- Concatenate the indices of two multi-simplices. -/
def joinIndex (m n : ℕ) : MultiSimplex m × MultiSimplex n ⥤ MultiSimplex (m + n) :=
  Functor.pi' fun j ↦ Fin.addCases
    (fun i ↦ CategoryTheory.Prod.fst _ _ ⋙ Pi.eval (fun _ : Fin m ↦ SimplexCategory) i)
    (fun i ↦ CategoryTheory.Prod.snd _ _ ⋙ Pi.eval (fun _ : Fin n ↦ SimplexCategory) i) j

variable {k n : ℕ}

theorem joinIndex_eval_castAdd (i : Fin k) :
    joinIndex k n ⋙ Pi.eval (fun _ : Fin (k + n) ↦ SimplexCategory) (Fin.castAdd n i) =
      CategoryTheory.Prod.fst _ _ ⋙ Pi.eval (fun _ : Fin k ↦ SimplexCategory) i := by
  rw [joinIndex, Functor.pi'_eval, Fin.addCases_left]

theorem joinIndex_eval_natAdd (i : Fin n) :
    joinIndex k n ⋙ Pi.eval (fun _ : Fin (k + n) ↦ SimplexCategory) (Fin.natAdd k i) =
      CategoryTheory.Prod.snd _ _ ⋙ Pi.eval (fun _ : Fin n ↦ SimplexCategory) i := by
  rw [joinIndex, Functor.pi'_eval, Fin.addCases_right]

/-- The first indices of joined indices. -/
def joinIndexOuterIso : joinIndex k n ⋙ outerProj k n ≅ CategoryTheory.Prod.fst _ _ :=
  NatIso.pi' fun i ↦ eqToIso (by
    rw [Functor.assoc, outerProj, Functor.pi'_eval, joinIndex_eval_castAdd])

/-- The last indices of joined indices. -/
def joinIndexInnerIso : joinIndex k n ⋙ innerProj k n ≅ CategoryTheory.Prod.snd _ _ :=
  NatIso.pi' fun i ↦ eqToIso (by
    rw [Functor.assoc, innerProj, Functor.pi'_eval, joinIndex_eval_natAdd])

variable (k n) in
/-- The first and the last indices of a multi-index. -/
abbrev split : MultiSimplex (k + n) ⥤ MultiSimplex k × MultiSimplex n :=
  Functor.prod' (outerProj k n) (innerProj k n)

variable (k n) in
/-- A multi-index in `k + n` directions is one in the first `k` and one in the last `n`. -/
def splitOuter : MultiSimplex (k + n) ≌ MultiSimplex k × MultiSimplex n :=
  CategoryTheory.Equivalence.mk (split k n) (joinIndex k n)
    (NatIso.pi' fun j ↦ eqToIso (Fin.addCases
      (motive := fun j ↦ 𝟭 (MultiSimplex (k + n)) ⋙ Pi.eval (fun _ ↦ SimplexCategory) j =
        (split k n ⋙ joinIndex k n) ⋙ Pi.eval (fun _ ↦ SimplexCategory) j)
      (fun i ↦ by rw [Functor.assoc, joinIndex_eval_castAdd]; rfl)
      (fun i ↦ by rw [Functor.assoc, joinIndex_eval_natAdd]; rfl) j))
    (NatIso.ofComponents
      (fun p ↦ Iso.prod (joinIndexOuterIso.app p) (joinIndexInnerIso.app p))
      fun f ↦ Prod.ext (joinIndexOuterIso.hom.naturality f) (joinIndexInnerIso.hom.naturality f))

variable (k n) in
/-- The opposite multi-indices in `k + n` directions are pairs of opposite ones. -/
def splitOuterOp : (MultiSimplex (k + n))ᵒᵖ ≌ (MultiSimplex k)ᵒᵖ × (MultiSimplex n)ᵒᵖ :=
  (splitOuter k n).op.trans (prodOpEquiv (MultiSimplex k))

end MultiSimplex

/-- The `k`-fold simplicial objects in `n`-uple simplicial spaces are the `(k + n)`-uple
simplicial spaces: the equivalence reading a diagram at the first `k` indices and its value at the
last `n`, in their order.

-/
def MultiSimplicialSpace.outerInnerEquiv {k n : ℕ} :
    ((MultiSimplex k)ᵒᵖ ⥤ MultiSimplicialSpace.{u} n) ≌ MultiSimplicialSpace.{u} (k + n) :=
  Functor.currying.trans (MultiSimplex.splitOuterOp k n).symm.congrLeft

/-- A diagram on pairs of indices, curried, gives the diagram read at the split indices. -/
theorem MultiSimplicialSpace.outerInnerEquiv_curry {k n : ℕ}
    (F : (MultiSimplex k)ᵒᵖ × (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}) :
    outerInnerEquiv.functor.obj (Functor.curry.obj F) =
      (MultiSimplex.splitOuterOp k n).functor ⋙ F :=
  congrArg ((MultiSimplex.splitOuterOp k n).functor ⋙ ·) (Functor.uncurry_obj_curry_obj F)

end Canon
