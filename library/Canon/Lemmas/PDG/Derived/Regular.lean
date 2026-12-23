import Canon.Algebra.PDG.Module

/-!
# The regular module of a p-DG algebra

A p-DG algebra is a p-DG module over itself (`PDG.Mod.regular`).
-/

noncomputable section

namespace PDG.Mod

universe u

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ}

/-- The algebra as a left module over itself. -/
def regular (A : Alg k p δ) : Mod A where
  carrier := A.carrier
  grading := A.grading
  d := A.d
  isInternal := A.isPDGAlgebra.isInternal
  smul_mem _ _ _ _ ha hm := A.isPDGAlgebra.graded.mul_mem ha hm
  map_mem := A.isPDGAlgebra.map_mem
  leibniz := A.isPDGAlgebra.leibniz
  pow_eq_zero := A.isPDGAlgebra.pow_eq_zero

end PDG.Mod
