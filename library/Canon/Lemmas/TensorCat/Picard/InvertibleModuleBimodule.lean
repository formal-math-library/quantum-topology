/-
Invertible module categories as invertible bimodule categories.
-/
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.PicardClosed
import Canon.TensorCat.Picard.BrauerPicard

/-!
# The Picard 2-group inside the Brauer–Picard 2-group

* `TensorCat.SemisimpleModuleCat.IsInvertible.toBimod`: over a non-degenerate braided fusion
  category an invertible module category is an invertible bimodule category.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w

namespace SemisimpleModuleCat

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : FinTensorCat.{w, w, w + 1} k}
  [BraidedCategory C.carrier] [IsFusion k C.carrier] {M : SemisimpleModuleCat k C}

/-- An invertible module category is an invertible bimodule category. -/
theorem IsInvertible.toBimod (hC : HasTrivialMugerCenter C.carrier) (hM : M.IsInvertible) :
    M.toBimod.IsInvertible := by
  obtain ⟨N, ⟨c⟩, ⟨c'⟩⟩ := hM.exists_inverse hC
  have h : (selfToRegular C).toFunctor.IsEquivalence :=
    inferInstanceAs (𝟭 C.carrier).IsEquivalence
  exact ⟨N.toBimod, ⟨c.1.postcomp (selfToRegular C) h⟩, ⟨c'.1.postcomp (selfToRegular C) h⟩⟩

end SemisimpleModuleCat

end TensorCat

end
