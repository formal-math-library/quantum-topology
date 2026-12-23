import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.SegalInner
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.SegalLast

/-!
# The spaces of composite algebras form an `(n + 1)`-uple Segal space

The Segal conditions in the last direction and, from the lifting and gluing properties of algebras
over cellular maps, in the first ones.

## Main results

* `Canon.isNUpleSegalSpace_moritaUple_of`
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon

variable {n : ℕ}

/-- If levels restrict to cellular levels by trivial fibrations and cellular levels glue, the
spaces of composite algebras form an `(n + 1)`-uple Segal space. -/
theorem isNUpleSegalSpace_moritaUple_of (C : EnMonoidalQuasicategory.{u} n)
    (hlift : ∀ (k : MultiSimplex n) (b : SimplexCategory),
      (MorphismProperty.monomorphisms SSet.{u}).rlp ((levelToCellular C.diagram k).app (op b)))
    (hglue : HasCellularGluing C.diagram) : C.moritaUple.IsNUpleSegalSpace where
  isKan v := kanComplex_moritaUple C v.unop
  isSegal i := Fin.lastCases (fun k ↦ isSegalSpace_moritaUple_last C k)
    (fun i k ↦ isSegalSpace_moritaUple_castSucc C hlift hglue i k) i

end Canon
