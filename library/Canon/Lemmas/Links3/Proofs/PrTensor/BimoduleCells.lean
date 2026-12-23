/-
Bimodule categories between tensor categories and their composites.
-/
import Canon.PrTensor.CenteredRelativeTensor
import Canon.PrTensor.FramedFieldTheory.Proofs.RigidTens.OneCells.Labels

/-!
# Bimodule categories between tensor categories as centered ones

Every tensor category is a central algebra of the vector spaces over themselves.  The proofs label
the arrows of a space presented as Tens by the centered bimodule categories between these central
algebras, and compose them by a chosen relative tensor product.

## Main results

* `Published3.Links.BimoduleCells.cell_eq`: the labels are the official centered bimodules.
* `Published3.Links.BimoduleCells.cellComp_eq`: their composite is the official relative tensor
  product.
-/

universe u

namespace Published3.Links.BimoduleCells

open BraidedDualizability.RigidTensField PrTensor
open BraidedDualizability.AdjointOne (vectLoop)

variable {k : Type u} [Field k] {B C D : TensCat k}

/-- **The labels of arrows** between two tensor categories are the centered bimodule categories
between them, as central algebras of the vector spaces over themselves. -/
theorem cell_eq (C D : TensCat k) : Cell C D = CenteredBimod (vectLoop C) (vectLoop D) :=
  rfl

/-- **The composite of two labels** is their relative tensor product with its centered
structure, taken through the chosen presentation. -/
theorem cellComp_eq (M : Cell B C) (N : Cell C D) :
    cellComp M N = CenteredBimod.relativeTensor M N (cellComposite M N).toComposite := by
  rw [CenteredBimod.relativeTensor]
  generalize_proofs h
  exact h.choose_spec.2 _ ⟨_, rfl, HEq.rfl, (cellComposite M N).centering_eq⟩

end Published3.Links.BimoduleCells
