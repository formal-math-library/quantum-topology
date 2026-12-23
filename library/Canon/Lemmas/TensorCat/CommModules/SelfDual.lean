/-
The zigzag equations for the self-duality of the modules over a commutative algebra whose
tensor powers are semisimple.
-/
import Canon.Lemmas.TensorCat.CommModules.Zigzag
import Canon.Lemmas.TensorCat.CommModules.ZigzagAlgebra

/-!
# The modules over a commutative algebra are their own dual

Let `S` be a commutative finite-dimensional algebra over a field `k` such that `S`, `S ⊗ S`
and `S ⊗ (S ⊗ S)` are semisimple: a finite product of finite separable extensions of `k`, for
instance. The finite tensor category `commAlg k S` of `S`-modules is its own dual in the
3-category of finite tensor categories:

* the product of `commAlg k S` with itself is `commAlg k (S ⊗ S)`;
* the evaluation and the coevaluation are the bimodule categories of modules over `S`, from
  `commAlg k (S ⊗ S)` to `Vect` and from `Vect` to `commAlg k (S ⊗ S)`, the algebra `S ⊗ S`
  acting on `S` through the multiplication (`DiagAlg k S`).

This file proves the two zigzag equations for these cells (`exists_zigzag_diagAlg`,
`exists_zigzag_diagAlg'`), in the form in which the structure of a duality asks for them.
The products `S ⊗ (S ⊗ S)` and `(S ⊗ S) ⊗ S` are both presented by `S ⊗ (S ⊗ S)`, through the
associativity isomorphism, and the zigzag isomorphism is
`(S ⊗ S) ⊗[S ⊗ (S ⊗ S)] (S ⊗ S) ≃ S`, the multiplication of the four factors (`zigzagEquiv`).
-/

open CategoryTheory TensorProduct

universe w

namespace TensorCat.CommModules

variable (k : Type w) [Field k] (S : Type w) [CommRing S] [Algebra k S] [Module.Finite k S]
  [IsSemisimpleRing S] [IsSemisimpleRing (S ⊗[k] S)] [IsSemisimpleRing (S ⊗[k] (S ⊗[k] S))]

/-- The first zigzag equation of the self-duality of the modules over a commutative algebra
`S` whose tensor powers are semisimple: with the modules over `S ⊗ S` as the product, and the
modules over `S` as the evaluation and as the coevaluation, the composite of `id ⊠ coev` and
`ev ⊠ id` is equivalent to the identity bimodule category of `commAlg k S`. -/
theorem exists_zigzag_diagAlg :
    ∃ (V : FinTensorCat.{w, w, w + 1} k)
      (T : FinTensorCat.Product (commAlg k S) (commAlg k (S ⊗[k] S)) V)
      (T' : FinTensorCat.Product (commAlg k (S ⊗[k] S)) (commAlg k S) V)
      (U : FinTensorCat.Product (commAlg k S) (FinTensorCat.vect k) (commAlg k S))
      (U' : FinTensorCat.Product (FinTensorCat.vect k) (commAlg k S) (commAlg k S))
      (I : FinBimodCat k (commAlg k S) V) (J : FinBimodCat k V (commAlg k S))
      (Z : FinBimodCat k (commAlg k S) (commAlg k S)),
      FinTensorCat.Product.IsAssociative (commProduct (AlgEquiv.refl : S ⊗[k] S ≃ₐ[k] S ⊗[k] S))
          (commProduct (AlgEquiv.refl : S ⊗[k] S ≃ₐ[k] S ⊗[k] S)) T T' ∧
        U.IsRightUnit ∧ U'.IsLeftUnit ∧
          Nonempty (FinBimodCat.ExternalProduct (FinBimodCat.regular (commAlg k S))
            (commBimod k k (S ⊗[k] S) (DiagAlg k S)) U T I) ∧
            Nonempty (FinBimodCat.ExternalProduct (commBimod k (S ⊗[k] S) k (DiagAlg k S))
              (FinBimodCat.regular (commAlg k S)) T' U' J) ∧
              Nonempty (FinBimodCat.Composite I J Z) ∧
                Nonempty (Bicategory.Equivalence Z (FinBimodCat.regular (commAlg k S))) :=
  exists_zigzag (P := S ⊗[k] S) (W := S ⊗[k] (S ⊗[k] S)) AlgEquiv.refl AlgEquiv.refl
    (Algebra.TensorProduct.assoc k k k S S S) (E := DiagAlg k S) (C₁ := IdCoevAlg k S)
    (C₂ := EvIdAlg k S) (assoc_tmul_tmul k) (idCoevEquiv k S) (algebraMap_idCoevAlg_rid k)
    (algebraMap_idCoevAlg_tmul' k) (evIdEquiv k S) (algebraMap_evIdAlg_assoc k)
    (algebraMap_evIdAlg_lid k) (zigzagEquiv k S) (zigzagEquiv_algebraMap_tmul_one k)
    (zigzagEquiv_one_tmul_algebraMap k)

/-- The second zigzag equation of the self-duality of the modules over a commutative algebra
`S` whose tensor powers are semisimple: with the modules over `S ⊗ S` as the product, and the
modules over `S` as the evaluation and as the coevaluation, the composite of `coev ⊠ id` and
`id ⊠ ev` is equivalent to the identity bimodule category of `commAlg k S`. -/
theorem exists_zigzag_diagAlg' :
    ∃ (V : FinTensorCat.{w, w, w + 1} k)
      (T : FinTensorCat.Product (commAlg k S) (commAlg k (S ⊗[k] S)) V)
      (T' : FinTensorCat.Product (commAlg k (S ⊗[k] S)) (commAlg k S) V)
      (U : FinTensorCat.Product (commAlg k S) (FinTensorCat.vect k) (commAlg k S))
      (U' : FinTensorCat.Product (FinTensorCat.vect k) (commAlg k S) (commAlg k S))
      (I : FinBimodCat k (commAlg k S) V) (J : FinBimodCat k V (commAlg k S))
      (Z : FinBimodCat k (commAlg k S) (commAlg k S)),
      FinTensorCat.Product.IsAssociative (commProduct (AlgEquiv.refl : S ⊗[k] S ≃ₐ[k] S ⊗[k] S))
          (commProduct (AlgEquiv.refl : S ⊗[k] S ≃ₐ[k] S ⊗[k] S)) T T' ∧
        U.IsRightUnit ∧ U'.IsLeftUnit ∧
          Nonempty (FinBimodCat.ExternalProduct (commBimod k k (S ⊗[k] S) (DiagAlg k S))
            (FinBimodCat.regular (commAlg k S)) U' T' I) ∧
            Nonempty (FinBimodCat.ExternalProduct (FinBimodCat.regular (commAlg k S))
              (commBimod k (S ⊗[k] S) k (DiagAlg k S)) T U J) ∧
              Nonempty (FinBimodCat.Composite I J Z) ∧
                Nonempty (Bicategory.Equivalence Z (FinBimodCat.regular (commAlg k S))) :=
  exists_zigzag' (P := S ⊗[k] S) (W := S ⊗[k] (S ⊗[k] S)) AlgEquiv.refl AlgEquiv.refl
    (Algebra.TensorProduct.assoc k k k S S S) (E := DiagAlg k S) (C₁ := IdCoevAlg k S)
    (C₂ := EvIdAlg k S) (assoc_tmul_tmul k) (idCoevEquiv k S) (algebraMap_idCoevAlg_rid k)
    (algebraMap_idCoevAlg_tmul' k) (evIdEquiv k S) (algebraMap_evIdAlg_assoc k)
    (algebraMap_evIdAlg_lid k) (zigzagEquiv k S) (zigzagEquiv_algebraMap_tmul_one k)
    (zigzagEquiv_one_tmul_algebraMap k)

end TensorCat.CommModules
