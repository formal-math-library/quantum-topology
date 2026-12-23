import Canon.Other.Proofs.Category.DeligneKellyProduct
import Canon.Other.Proofs.Category.PresentableLinearCategory
import Canon.Other.Proofs.HigherCategory.BraidedMorita.AlgebraAdjunction
import Canon.Other.Proofs.HigherCategory.BraidedMorita.Duality
import Canon.Other.Proofs.HigherCategory.BraidedMorita.TensorDuality
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.Existence
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Duality.Existence
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.OppositeAdjoint.Existence
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.TensorDuality.Existence

/-!
# Dualizability in low degrees: proofs

Proof of the statement in `Canon.HigherCategory.BraidedMorita.Duality.Statements`.
-/

open CategoryTheory

namespace Canon

universe w

/-- Proof that tensor categories are 1-dualizable and that braided tensor
categories are 2-dualizable.

Route: Deligne–Kelly products exist by `exists_isDeligneKellyProduct`. The cited theorem of Lurie, that the multiplication opposite of an algebra is its dual,
is `TensorCat.exists_duality_mop`. The cited theorems of Scheimbauer and of Gwilliam and
Scheimbauer on `E_n`-algebras in a general symmetric monoidal category are not used: their
instances here are proved directly, `BraidedTensorCat.hasDual` with the braiding reverse as dual,
and `CentralAlgebra.hasAdjoints` with the two opposites as adjoints, the unit and counit being the
algebra itself over the composites. -/
theorem tensorCat_hasDual_and_braidedTensorCat_twoDualizable_proved (k : Type w) [Field k] :
    (∀ X Y : PresentableLinearCategory.{w, w, w + 1} k,
      ∃ (P : PresentableLinearCategory.{w, w, w + 1} k) (B : X.carrier ⥤ Y.carrier ⥤ P.carrier),
        IsDeligneKellyProduct k B) ∧
    (∀ C : TensorCat.{w, w, w + 1} k, C.HasDual) ∧
      (∀ A : BraidedTensorCat.{w, w, w + 1} k, A.HasDual) ∧
        ∀ (A B : BraidedTensorCat.{w, w, w + 1} k) (C : CentralAlgebra A B), C.HasAdjoints :=
  ⟨fun X Y ↦
      have := X.isLocallyPresentable
      have := Y.isLocallyPresentable
      let ⟨P, _, _, _, _, B, hB, _⟩ :=
        exists_isDeligneKellyProduct.{w, w + 1, w + 1, w + 1} k X.carrier Y.carrier
      ⟨⟨P⟩, B, hB⟩,
    TensorCat.hasDual, BraidedTensorCat.hasDual, fun _ _ C ↦ C.hasAdjoints⟩

end Canon
