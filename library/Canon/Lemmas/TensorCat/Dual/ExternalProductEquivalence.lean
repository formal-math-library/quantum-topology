/-
An external product of finite bimodule categories depends on each factor only up to equivalence.
-/
import Canon.Lemmas.TensorCat.Dual.ZigzagProjective
import Canon.Lemmas.TensorCat.ExternalProductTransport

/-!
# External products and equivalent factors

Let `e` present the finite bimodule category `P` as the external product of `M` and `N`.
Then `P` is also an external product of `M` and `N'` for every finite bimodule category `N'`
equivalent to `N`, and of `M'` and `N` for every `M'` equivalent to `M`, where equivalences are
those of the bicategory of finite bimodule categories, right exact bimodule functors and
bimodule transformations. The presenting functors are `(m, n') ↦ m ⊠ Ψ n'` and
`(m', n) ↦ Ψ m' ⊠ n`, for `Ψ` the 1-morphism of the equivalence
(`FinBimodCat.ExternalProduct.precomp`).

* `FinBimodCat.ExternalProduct.nonempty_of_equivalence_right`: the second factor.
* `FinBimodCat.ExternalProduct.nonempty_of_equivalence_left`: the first factor.
-/

namespace TensorCat

open CategoryTheory

universe w

variable {k : Type w} [Field k] {A₁ A₂ A B₁ B₂ B : FinTensorCat.{w, w, w + 1} k}

/-- An external product depends on its second factor only up to equivalence: if `P` is an
external product of the finite bimodule categories `M` and `N`, and `N'` is equivalent to `N`,
then `P` is an external product of `M` and `N'`. -/
theorem FinBimodCat.ExternalProduct.nonempty_of_equivalence_right
    {M : FinBimodCat k A₁ B₁} {N N' : FinBimodCat k A₂ B₂}
    {TA : FinTensorCat.Product A₁ A₂ A} {TB : FinTensorCat.Product B₁ B₂ B}
    {P : FinBimodCat k A B} (e : FinBimodCat.ExternalProduct M N TA TB P)
    (Ψ : Bicategory.Equivalence N' N) : Nonempty (FinBimodCat.ExternalProduct M N' TA TB P) :=
  have := FinBimodCat.isEquivalence_of_equivalence Ψ
  ⟨e.precomp (𝟙 M) Ψ.hom⟩

/-- An external product depends on its first factor only up to equivalence: if `P` is an
external product of the finite bimodule categories `M` and `N`, and `M'` is equivalent to `M`,
then `P` is an external product of `M'` and `N`. -/
theorem FinBimodCat.ExternalProduct.nonempty_of_equivalence_left
    {M M' : FinBimodCat k A₁ B₁} {N : FinBimodCat k A₂ B₂}
    {TA : FinTensorCat.Product A₁ A₂ A} {TB : FinTensorCat.Product B₁ B₂ B}
    {P : FinBimodCat k A B} (e : FinBimodCat.ExternalProduct M N TA TB P)
    (Ψ : Bicategory.Equivalence M' M) : Nonempty (FinBimodCat.ExternalProduct M' N TA TB P) :=
  have := FinBimodCat.isEquivalence_of_equivalence Ψ
  ⟨e.precomp Ψ.hom (𝟙 N)⟩

end TensorCat
