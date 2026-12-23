import Canon.Other.Proofs.HigherCategory.SimplicialSpace.Index
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.CategoryTheory.Equivalence

/-!
# Splitting off the first direction of a multi-index

The multi-indices in `n + 1` directions are the pairs of an index in the first direction and one
in the other `n`.
-/

open CategoryTheory

namespace Canon.MultiSimplex

/-- A multi-index in `n + 1` directions is one in the first direction and one in the other `n`. -/
def splitFirst (n : ℕ) : MultiSimplex (n + 1) ≌ SimplexCategory × MultiSimplex n where
  functor := { obj := fun v ↦ (v 0, fun i ↦ v i.succ), map := fun f ↦ (f 0, fun i ↦ f i.succ) }
  inverse :=
    { obj := fun p ↦ Fin.cons p.1 p.2
      map := fun f ↦ Fin.cases f.1 f.2
      map_id := fun p ↦ by funext i; cases i using Fin.cases <;> rfl
      map_comp := fun f g ↦ by funext i; cases i using Fin.cases <;> rfl }
  unitIso := NatIso.ofComponents
    (fun v ↦ Pi.isoMk fun i ↦ Fin.cases (Iso.refl (v 0)) (fun j ↦ Iso.refl (v j.succ)) i)
    (fun f ↦ by funext i; cases i using Fin.cases <;> simp <;> rfl)
  counitIso := NatIso.ofComponents (fun p ↦ Iso.refl p)
    (fun f ↦ (Category.comp_id _).trans (Category.id_comp _).symm)
  functor_unitIso_comp v := Category.comp_id _

end Canon.MultiSimplex
