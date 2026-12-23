import Canon.Other.Proofs.HigherCategory.BraidedMorita.Invertible
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.AlgebraComposite.Existence
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Duality.Evaluation
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.FusionProduct
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Invertible.CounitEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Invertible.UnitEquivalence

/-!
# Non-degenerate braided fusion categories are invertible

A non-degenerate braided fusion category over an algebraically closed field of characteristic zero
has its braiding reverse as inverse: the category itself, evaluated on the product, and its
monoidal opposite are inverse to each other as central algebras.

See more: Brochier, Jordan, Safronov, Snyder, *Invertible braided tensor categories*, Theorem 3.20.
-/

open CategoryTheory MonoidalCategory

namespace Canon.BraidedTensorCat

universe w

/-- A non-degenerate braided fusion category over an algebraically closed field of characteristic
zero is invertible. -/
theorem IsNondegenerate.isInvertible {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {A : BraidedTensorCat.{w, w, w + 1} k} (hA : A.IsBraidedFusion) (hN : A.IsNondegenerate) :
    A.IsInvertible := by
  obtain ⟨⟨P, ⟨π⟩, -⟩, -⟩ := hA.exists_product hA.rev
  obtain ⟨cs, θ, -, -⟩ :=
    π.exists_evaluationCentral (CentralAlgebra.id A : CentralAlgebra A A.rev.rev)
  let C : CentralAlgebra P (BraidedTensorCat.vect k) := ⟨(CentralAlgebra.id A).toTensorCat, cs⟩
  obtain ⟨X, ⟨γ⟩⟩ := CentralAlgebraComposition.exists_composition C C.mopInv
  obtain ⟨Y, ⟨δ⟩⟩ := CentralAlgebraComposition.exists_composition C.mopInv C
  exact ⟨A.rev, P, π, C, C.mopInv, X, Y, ⟨γ⟩, π.areEquivalent_id_product cs hA hN θ γ, ⟨δ⟩,
    π.areEquivalent_id_vect cs hA hN θ δ⟩

end Canon.BraidedTensorCat
