import Canon.StatementNotions.WebsterWilliamson.Charts.LocallyConstant

/-!
# Twists of the locally constant functions

## Main results

* `WebsterWilliamson.QuotientStack.valueMap_scalarAut`: the maps of values, if the Frobenius
  automorphism acts by a unit.
-/

open CategoryTheory

namespace WebsterWilliamson.QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

theorem valueMap_scalarAut {M : ℕᵒᵖ ⥤ ModuleCat.{0} R} (u : Rˣ) {p q : Chart S F} (f : p ⟶ q)
    (z : M.obj (.op q.level)) :
    valueMap M (scalarAut M u) f z = (u ^ f.power : Rˣ).1 • M.map (homOfLE f.level_le).op z := by
  rw [valueMap, ← map_zpow]
  rfl

end WebsterWilliamson.QuotientStack
