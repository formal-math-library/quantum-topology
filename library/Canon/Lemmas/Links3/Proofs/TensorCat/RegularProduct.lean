import Canon.Bridge.Proofs.TensorCat.TC.BimoduleProduct
import Canon.Lemmas.TensorCat.CurriedMonoidal
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.ExternalProduct

/-!
# The product of regular bimodule categories

An official Deligne product of finite tensor categories is itself, as a bimodule category, the
official Deligne product of the two factors. In the proofs this is
`Canon.FiniteBimoduleCat.ExternalProduct.regular`.

## Main definition

* `Published3.Links.RegularProduct.regularProduct`: the official product.

## Main result

* `Published3.Links.RegularProduct.toOther_regularProduct`: it is the one of the proofs.
-/

universe w

noncomputable section

open CategoryTheory TensorCat

namespace Published3.Links.RegularProduct

variable {k : Type w} [Field k] {C D E : FinTensorCat.{w, w, w + 1} k}

/-- The regular bimodule category of a Deligne product as the product of the regular ones. -/
def regularProduct (T : FinTensorCat.Product C D E) :
    FinBimodCat.ExternalProduct (FinBimodCat.regular C) (FinBimodCat.regular D) T T
      (FinBimodCat.regular E) where
  functor := Functor.curry.obj T.functor
  isDeligneTensorProduct := T.isDeligneTensorProduct
  leftIso a₁ a₂ m n := (Functor.Monoidal.μIso T.functor (a₁, a₂) (m, n)).symm
  rightIso m n b₁ b₂ := (Functor.Monoidal.μIso T.functor (m, n) (b₁, b₂)).symm
  leftIso_naturality f₁ f₂ g h := curry_δ_naturality_left T.functor f₁ f₂ g h
  rightIso_naturality g h f₁ f₂ := curry_δ_naturality_right T.functor g h f₁ f₂
  leftIso_associativity a₁ a₁' a₂ a₂' m n := curry_δ_associativity T.functor a₁ a₁' m a₂ a₂' n
  leftIso_unitality m n := curry_δ_left_unitality T.functor m n
  rightIso_associativity m n b₁ b₁' b₂ b₂' :=
    curry_δ_associativity_inv T.functor m b₁ b₁' n b₂ b₂'
  rightIso_unitality m n := curry_δ_right_unitality T.functor m n
  middle a₁ a₂ m n b₁ b₂ := curry_δ_associativity T.functor a₁ m b₁ a₂ n b₂

/-- **Products of regular bimodule categories.** The official product of the regular bimodule
categories of two finite tensor categories is the one of the proofs. -/
theorem toOther_regularProduct (T : FinTensorCat.Product C D E) :
    (regularProduct T).toOther = Canon.FiniteBimoduleCat.ExternalProduct.regular T.toOther := by
  unfold FinBimodCat.ExternalProduct.toOther Canon.FiniteBimoduleCat.ExternalProduct.regular
  congr 1
  · exact Functor.uncurry_obj_curry_obj T.functor
  all_goals exact proof_irrel_heq _ _

end Published3.Links.RegularProduct
