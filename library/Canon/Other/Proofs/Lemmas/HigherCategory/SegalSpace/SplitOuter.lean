import Canon.Other.Proofs.HigherCategory.SegalSpace.IteratedDelooping
import Canon.Other.Proofs.HigherCategory.SegalSpace.KTuplyMonoidal
import Canon.Other.Proofs.HigherCategory.SegalSpace.OuterInner
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AlongDirection
import Mathlib.CategoryTheory.Products.Basic

/-!
# Splitting off the outer indices of a multi-index

The multi-indices in `k + n` directions are the pairs of one in the first `k` and one in the last
`n`, and a line in an outer direction is one of pairs in that direction with a fixed inner index.
-/

open CategoryTheory Simplicial Opposite

namespace Canon.MultiSimplex

variable {k n : ℕ}

theorem outerProj_joinIndex (o : MultiSimplex k) (b : MultiSimplex n) :
    (outerProj k n).obj ((joinIndex k n).obj (o, b)) = o :=
  funext fun i ↦ congrArg (fun F : _ ⥤ SimplexCategory ↦ F.obj (o, b)) (joinIndex_eval_castAdd i)

theorem innerProj_joinIndex (o : MultiSimplex k) (b : MultiSimplex n) :
    (innerProj k n).obj ((joinIndex k n).obj (o, b)) = b :=
  funext fun i ↦ congrArg (fun F : _ ⥤ SimplexCategory ↦ F.obj (o, b)) (joinIndex_eval_natAdd i)

/-- Fixing the first indices in the splitting. -/
def innerInclSplitIso (a : MultiSimplex k) :
    innerIncl a ⋙ split k n ≅
      Prod.sectR a (MultiSimplex n) :=
  have e₁ : innerIncl a ⋙ outerProj k n ≅ (Functor.const (MultiSimplex n)).obj a :=
    NatIso.pi' fun i ↦ eqToIso (by
      rw [Functor.assoc, outerProj, Functor.pi'_eval, innerIncl, Functor.pi'_eval,
        Fin.addCases_left]
      rfl)
  have e₂ : innerIncl a ⋙ innerProj k n ≅ 𝟭 (MultiSimplex n) :=
    NatIso.pi' fun i ↦ eqToIso (by
      rw [Functor.assoc, innerProj, Functor.pi'_eval, innerIncl, Functor.pi'_eval,
        Fin.addCases_right]
      rfl)
  NatIso.ofComponents (fun b ↦ Iso.prod (e₁.app b) (e₂.app b))
    fun f ↦ Prod.ext (e₁.hom.naturality f) (e₂.hom.naturality f)

open MultiSimplicialSpace in
/-- A line in an outer direction in the splitting. -/
def directionSplitIso (i : Fin k) (l : MultiSimplex (k + n)) :
    directionFunctor (Fin.castAdd n i) l ⋙ split k n ≅
      directionFunctor i ((outerProj k n).obj l) ⋙ Prod.sectL _ ((innerProj k n).obj l) :=
  have e₁ : directionFunctor (Fin.castAdd n i) l ⋙ outerProj k n ≅
      directionFunctor i ((outerProj k n).obj l) :=
    NatIso.pi' fun j ↦ eqToIso (by
      rw [Functor.assoc, outerProj, Functor.pi'_eval, Functor.pi'_eval, Functor.pi'_eval]
      by_cases h : j = i
      · rw [if_pos h, if_pos (congrArg _ h)]
      · rw [if_neg h, if_neg (fun e ↦ h (Fin.castAdd_injective _ _ e))]
        rfl)
  have e₂ : directionFunctor (Fin.castAdd n i) l ⋙ innerProj k n ≅
      (Functor.const SimplexCategory).obj ((innerProj k n).obj l) :=
    NatIso.pi' fun j ↦ eqToIso (by
      rw [Functor.assoc, innerProj, Functor.pi'_eval, Functor.pi'_eval,
        if_neg (by simp [Fin.ext_iff]; omega)]
      rfl)
  NatIso.ofComponents (fun b ↦ Iso.prod (e₁.app b) (e₂.app b))
    fun f ↦ Prod.ext (e₁.hom.naturality f) (e₂.hom.naturality f)

end Canon.MultiSimplex
