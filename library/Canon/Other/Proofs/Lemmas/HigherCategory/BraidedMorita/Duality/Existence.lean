import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Duality.Basic
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.ProductStructure.Existence

/-!
# Every braided tensor category has a dual

Products of braided tensor categories exist, so the braiding reverse of any braided tensor
category over a field is a dual.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 3.
-/

namespace Canon

universe w

/-- Every braided tensor category over a field has a dual. -/
theorem BraidedTensorCat.hasDual {k : Type w} [Field k] (A : BraidedTensorCat.{w, w, w + 1} k) :
    A.HasDual := by
  obtain ⟨P, ⟨π⟩⟩ := A.exists_product A.rev
  obtain ⟨Q, ⟨ρ⟩⟩ := A.rev.exists_product A
  exact BraidedTensorCat.hasDual_of_products π ρ

end Canon
