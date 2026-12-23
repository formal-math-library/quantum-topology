/-
The identity bimodule categories of a Deligne–Kelly product of tensor categories: a product
of bimodule categories.
-/
import Canon.Lemmas.TensorCat.CurriedMonoidal
import Canon.PrTensor.ExternalProduct

/-!
# The product of identity bimodule categories

* `PrTensor.BimodCatB.ExternalProduct.regular TA`: a presentation `TA` of a tensor category
  `A` as the Deligne–Kelly product of tensor categories `A₁` and `A₂` presents the identity
  bimodule category of `A` as the product of the identity bimodule categories of `A₁` and
  `A₂`. The functor is `(m, n) ↦ m ⊠ n` itself, and both comparison isomorphisms
  `(a₁ ⊗ m) ⊠ (a₂ ⊗ n) ≅ (a₁ ⊠ a₂) ⊗ (m ⊠ n)` are the inverse of the tensorator of `TA`.
-/

namespace PrTensor

open CategoryTheory MonoidalCategory

open TensorCat (curry_δ_naturality_left curry_δ_naturality_right curry_δ_associativity
  curry_δ_associativity_inv curry_δ_left_unitality curry_δ_right_unitality)

universe u

namespace BimodCatB

variable {k : Type u} [Field k] {A₁ A₂ A : TensCat k}

/-- The functor of a presentation `TA` of `A` as `A₁ ⊠ A₂` presents the identity bimodule
category of `A` as the product of the identity bimodule categories of `A₁` and `A₂`: the
comparison isomorphisms are the inverses of the tensorator of `TA`, and the laws of an
external product are the laws of a monoidal functor. -/
def ExternalProduct.regular (TA : TensCat.Product A₁ A₂ A) :
    ExternalProduct (BimodCatB.regular A₁) (BimodCatB.regular A₂) TA TA
      (BimodCatB.regular A) where
  functor := Functor.curry.obj TA.functor
  isDeligneKellyProduct := TA.isDeligneKellyProduct
  leftIso a₁ a₂ m n := (Functor.Monoidal.μIso TA.functor (a₁, a₂) (m, n)).symm
  rightIso m n b₁ b₂ := (Functor.Monoidal.μIso TA.functor (m, n) (b₁, b₂)).symm
  leftIso_naturality f₁ f₂ g h := curry_δ_naturality_left TA.functor f₁ f₂ g h
  rightIso_naturality g h f₁ f₂ := curry_δ_naturality_right TA.functor g h f₁ f₂
  leftIso_associativity a₁ a₁' a₂ a₂' m n := curry_δ_associativity TA.functor a₁ a₁' m a₂ a₂' n
  leftIso_unitality m n := curry_δ_left_unitality TA.functor m n
  rightIso_associativity m n b₁ b₁' b₂ b₂' :=
    curry_δ_associativity_inv TA.functor m b₁ b₁' n b₂ b₂'
  rightIso_unitality m n := curry_δ_right_unitality TA.functor m n
  middle a₁ a₂ m n b₁ b₂ := curry_δ_associativity TA.functor a₁ m b₁ a₂ n b₂

end BimodCatB

end PrTensor
