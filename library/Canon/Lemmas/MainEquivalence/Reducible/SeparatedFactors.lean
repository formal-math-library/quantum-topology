import Canon.Lemmas.CategoryTheory.Monoidal.TensorTuple

/-!
# Products of pairs of factors

In a braided monoidal category the product of a tuple of products `a j ⊗ b j` maps to the product of
the `a j` times the product of the `b j`.

## Main definition

* `SatakeTheory.MainEquivalence.separateFactors`: pairs of factors separate.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace SatakeTheory.MainEquivalence

variable {𝒞 : Type*} [Category* 𝒞] [MonoidalCategory 𝒞] [BraidedCategory 𝒞]

/-- **Pairs of factors separate.** -/
def separateFactors : {n : ℕ} → (a b : Fin n → 𝒞) →
    (tensorTuple (fun j => a j ⊗ b j) ⟶ tensorTuple a ⊗ tensorTuple b)
  | 0, _, _ => (λ_ (𝟙_ 𝒞)).inv
  | _ + 1, a, b => (a 0 ⊗ b 0) ◁ separateFactors (fun j => a j.succ) (fun j => b j.succ) ≫
      tensorμ (a 0) (b 0) _ _

end SatakeTheory.MainEquivalence

end
