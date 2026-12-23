import Canon.Lemmas.SharedLemmasB.Proofs.GlobalDimension
import Canon.Lemmas.Links3.Proofs.TensorCat.FrobeniusPerronDim
import Canon.Other.Proofs.Category.Fusion.PseudoUnitary
import Canon.TensorCat.Pseudounitary

/-!
# Pseudo-unitary fusion categories: two definitions that agree

A fusion category over the complex numbers is pseudo-unitary when its global dimension is its
Frobenius–Perron dimension. A proof in the library and the official definition use their own
versions of the two dimensions, which are equal.

## Main results

* `Published3.Links.Pseudounitary.isPseudoUnitary_iff`: the two definitions agree.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace Published3.Links.Pseudounitary

/-- A fusion category is pseudo-unitary in the sense of the proof exactly when it is in the official
sense. -/
theorem isPseudoUnitary_iff (C : Type u) [Category.{v} C] [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
    [Canon.IsFusionCategory ℂ C] : Canon.IsPseudoUnitary C ↔ TensorCat.IsPseudounitary C := by
  have h := TensorCat.IsFusion.of_otherFusionCategory ℂ C
  rw [Canon.IsPseudoUnitary, ← SharedLemmasB.GlobalDim.globalDim_eq,
    FPDim.fpDimCategory_eq_FPdimCat]
  exact ⟨fun e => ⟨h, e⟩, fun ⟨_, e⟩ => e⟩

end Published3.Links.Pseudounitary
