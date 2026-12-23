/-
Duals of braided tensor categories in the two presentations of the Morita 4-category.
-/
import Canon.BraidedDualizability.BrTensDuality.Proofs.DualExistence
import Canon.Bridge.Proofs.PrTensor.Cells
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Duality.Existence

/-!
# Duals of braided tensor categories

`BraidedDualizability.BrTensDuality ⊤ A D` says that `D` is a dual of the braided tensor category
`A` in the Morita 4-category, and `Canon.BraidedDuality` is a dual in the proof that every object
has one. Both consist of products of `A` and the dual, an evaluation, a coevaluation and two
zigzags up to equivalence of 1-morphisms. They differ in four points:

* in the first the dual is given, in the second it is part of the data;
* the first is stated in every sub-4-category, the second in the whole 4-category, which is `⊤`;
* the first is over a field, the second over a commutative ring;
* the zigzags of the first are composites over a triple product. In the second, evaluation and
  coevaluation are also given over the factors, as central algebras between `A` and the braiding
  reverse of the dual, and the zigzags are the composites of these two.

## Main results

* `Published5.isDual_bop`: in both senses the braiding reverse is a dual.
* `Published5.hasDual_iff`: a braided tensor category has a dual in one sense if and only if it has
  one in the other.
-/

open BraidedDualizability PrTensor Canon.Bridge.PrTensorCells

namespace Published5

universe u

variable {k : Type u} [Field k] (A : BrTensCat k)

/-- The braiding reverse of a braided tensor category is a dual of it in both senses. -/
theorem isDual_bop : Nonempty (BrTensDuality (⊤ : SubBrTens k) ⟨A, trivial⟩ ⟨A.bop, trivial⟩) ∧
    ∃ d : Canon.BraidedDuality (br A), d.dual = br A.bop := by
  constructor
  · obtain ⟨P, ⟨π⟩⟩ := exists_brProduct A A.bop
    obtain ⟨Q, ⟨ρ⟩⟩ := exists_brProduct A.bop A
    exact nonempty_brTensDuality_bop ⊤ trivial trivial π ρ trivial trivial
      (isBopZigzag_regular π ρ)
  · obtain ⟨P, ⟨π⟩⟩ := (br A).exists_product (br A).rev
    obtain ⟨Q, ⟨ρ⟩⟩ := (br A).rev.exists_product (br A)
    obtain ⟨ev, hev, -⟩ := π.exists_evaluation (Canon.CentralAlgebra.id (br A))
    obtain ⟨coev, hcoev, -⟩ := ρ.exists_coevaluation (Canon.CentralAlgebra.id (br A))
    exact ⟨.ofRev π ρ ev hev coev hcoev, rfl⟩

/-- A braided tensor category has a dual in the Morita 4-category if and only if it has one in the
sense of the proof that all have duals. -/
theorem hasDual_iff : (br A).HasDual ↔
    ∃ D, Nonempty (BrTensDuality (⊤ : SubBrTens k) ⟨A, trivial⟩ D) :=
  ⟨fun _ => ⟨_, (isDual_bop A).1⟩, fun _ => ⟨(isDual_bop A).2.choose⟩⟩

end Published5
