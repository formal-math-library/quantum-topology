import Canon.Bridge.Proofs.TensorCat.Ribbon
import Canon.Lemmas.Links3.Proofs.QuantumGroup.Encircle
import Canon.Other.Proofs.Lemmas.Category.Modular.Encircling
import Canon.Published3.TensorCat.KirbyLoop

/-!
# The loop in the Kirby colour

The proofs about modular categories take the twist, and with it the partial trace, from a class; the
official loop takes the twist as an argument.

## Main results

* `Published3.Links.KirbyLoop.kirbyLoop_eq`: the two endomorphisms agree.
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace Published3.Links.KirbyLoop

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [Canon.IsModularCategory k C]
  [Fintype (Canon.SimpleClass C)]

/-- **The loop in the Kirby colour agrees** with the official one, for the twist of the category. -/
theorem kirbyLoop_eq (U : C) :
    Canon.kirbyLoop k U = Published3.kirbyLoop k (TensorCat.otherTwist C) U := by
  rw [Published3.kirbyLoop, ← finsum_comp_equiv TensorCat.otherSimpleClassEquiv,
    finsum_eq_sum_of_fintype, Canon.kirbyLoop]
  exact Finset.sum_congr rfl fun s _ => congrArg₂ (· • ·)
    (TensorCat.qdim_eq_ribbonScalarDim k (TensorCat.isRibbon_otherTwist C) s.rep)
    (Encircle.rightPartialTrace_eq s.rep _)

end Published3.Links.KirbyLoop
