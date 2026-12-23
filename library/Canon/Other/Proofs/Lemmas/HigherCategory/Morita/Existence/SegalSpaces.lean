import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.CellularGluing
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.CompositeExtension
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.SegalAssembly
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Tensor.LineStable

/-!
# The Segal conditions of composite algebras from tensor stable bar colimits

When bar constructions along lines have tensor stable colimits, in particular when tensoring
preserves bar colimits in every direction, the levels of composite algebras restrict to those of
algebras over cellular maps by trivial fibrations, and those glue. So the spaces of composite
algebras form an `(n + 1)`-uple Segal space.

## Main results

* `Canon.EnMonoidalQuasicategory.HasLineBarColimits.isNUpleSegalSpace`
* `Canon.EnMonoidalQuasicategory.isNUpleSegalSpace_moritaUple_of_hasBarColimits`
* `Canon.EnMonoidalQuasicategory.isNUpleSegalSpace_moritaUple`
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon.EnMonoidalQuasicategory

open MultiSimplex

variable {n : ℕ} {C : EnMonoidalQuasicategory.{u} n}

/-- When bar constructions along lines have tensor stable colimits, the spaces of composite
algebras form an `(n + 1)`-uple Segal space. -/
theorem HasLineBarColimits.isNUpleSegalSpace (hline : C.HasLineBarColimits) :
    C.moritaUple.IsNUpleSegalSpace :=
  isNUpleSegalSpace_moritaUple_of C (fun _ b ↦ rlp_levelToCellular hline (op b))
    (hasCellularGluing C)

variable (C) in
/-- When tensoring preserves bar colimits in every direction, the spaces of composite algebras
form an `(n + 1)`-uple Segal space. -/
theorem isNUpleSegalSpace_moritaUple_of_hasBarColimits
    (hbar : ∀ j, HasBarColimits ((lineThrough j).op ⋙ C.diagram)) :
    C.moritaUple.IsNUpleSegalSpace :=
  HasLineBarColimits.isNUpleSegalSpace <| by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact fun j ↦ j.elim0
    · exact hasLineBarColimits_of_hasBarColimits hn C hbar

/-- With good relative tensor products the spaces of composite algebras form an `(n + 1)`-uple
Segal space. -/
theorem isNUpleSegalSpace_moritaUple (hC : HasGoodEnRelativeTensorProducts C) :
    C.moritaUple.IsNUpleSegalSpace :=
  isNUpleSegalSpace_moritaUple_of_hasBarColimits C hC

end Canon.EnMonoidalQuasicategory
