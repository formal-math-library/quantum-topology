/-
The zigzag equations for the self-duality of the finite tensor category of modules over a
commutative algebra, from presentations of its tensor powers.
-/
import Canon.Lemmas.TensorCat.CommModules.CompositeEquiv
import Canon.Lemmas.TensorCat.CommModules.External
import Canon.Lemmas.TensorCat.CommModules.Regular
import Canon.Lemmas.TensorCat.ExternalProductTransport

/-!
# The zigzag of a commutative algebra

Let `S` be a commutative semisimple finite-dimensional algebra over a field `k`, and suppose
that `P ≃ S ⊗ S` and `W ≃ S ⊗ P ≃ P ⊗ S` are again semisimple. The finite tensor category
`commAlg k S` of `S`-modules is then its own dual in the 3-category of finite tensor
categories. This file proves the two zigzag equations of this duality (`exists_zigzag`,
`exists_zigzag'`), in the form in which the structure of a duality asks for them:

* the products `C ⊠ C` are the modules over `P` (`commProduct`);
* the evaluation and the coevaluation are the modules over an algebra `E` over `P`, as a
  bimodule category from `commAlg k P` to `Vect` and from `Vect` to `commAlg k P`; for the
  duality one takes `E = S` with `P` acting through the multiplication;
* the 1-morphism `id ⊠ coev` is the bimodule category of modules over `C₁ ≃ S ⊗ E`, from
  `commAlg k S` to `commAlg k W`, and `ev ⊠ id` that of modules over `C₂ ≃ E ⊗ S`, from
  `commAlg k W` to `commAlg k S` (`commExternal`, transported to the identity bimodule
  category of `commAlg k S` by `ofRegular`);
* an isomorphism of algebras `z : C₁ ⊗[W] C₂ ≃ S` that respects the two structure maps of
  `S` makes the bimodule category of modules over `S` their composite (`commComposite`),
  and this one is equivalent to the identity bimodule category (`regularEquivalence`).

The second zigzag is the first one with the two factors exchanged. All algebras are type
variables with their structures as instance arguments; the hypotheses say how the structure
maps of `C₁` and `C₂` are those of the tensor products that they present.
-/

open CategoryTheory TensorProduct

universe w

namespace TensorCat.CommModules

section Zigzag

variable {k : Type w} [Field k] {S P W : Type w} [CommRing S] [CommRing P] [CommRing W]
  [Algebra k S] [Algebra k P] [Algebra k W] [Module.Finite k S] [Module.Finite k P]
  [Module.Finite k W] [IsSemisimpleRing S] [IsSemisimpleRing P] [IsSemisimpleRing W]
  (eP : S ⊗[k] S ≃ₐ[k] P) (e : S ⊗[k] P ≃ₐ[k] W) (e' : P ⊗[k] S ≃ₐ[k] W)
  {E : Type w} [Ring E] [Algebra k E] [Module.Finite k E] [Algebra P E] [IsScalarTower k P E]
  {C₁ : Type w} [Ring C₁] [Algebra k C₁] [Module.Finite k C₁] [Algebra S C₁]
  [IsScalarTower k S C₁] [Algebra W C₁] [IsScalarTower k W C₁]
  {C₂ : Type w} [Ring C₂] [Algebra k C₂] [Module.Finite k C₂] [Algebra W C₂]
  [IsScalarTower k W C₂] [Algebra S C₂] [IsScalarTower k S C₂]

/-- The 1-morphism `id ⊠ coev`: for an algebra `C₁ ≃ S ⊗ E` whose structure maps over `S`
and over `W ≃ S ⊗ P` are those of the tensor product, the modules over `C₁` are the
external product of the identity bimodule category of `commAlg k S` and the modules over
`E` as a bimodule category from `Vect` to `commAlg k P`. -/
noncomputable def externalRegularCoev (e₁ : S ⊗[k] E ≃ₐ[k] C₁)
    (h₁S : ∀ (s : S) (c : k),
      algebraMap S C₁ (Algebra.TensorProduct.rid k k S (s ⊗ₜ[k] c)) =
        e₁ (s ⊗ₜ[k] algebraMap k E c))
    (h₁W : ∀ (s : S) (p : P),
      algebraMap W C₁ (e (s ⊗ₜ[k] p)) = e₁ (s ⊗ₜ[k] algebraMap P E p)) :
    FinBimodCat.ExternalProduct (FinBimodCat.regular (commAlg k S)) (commBimod k k P E)
      (commProduct (Algebra.TensorProduct.rid k k S)) (commProduct e) (commBimod k S W C₁) :=
  (commExternal (Algebra.TensorProduct.rid k k S) e e₁ h₁S h₁W).precomp (ofRegular k S)
    (𝟙 (commBimod k k P E))

/-- The 1-morphism `ev ⊠ id`: for an algebra `C₂ ≃ E ⊗ S` whose structure maps over
`W ≃ P ⊗ S` and over `S` are those of the tensor product, the modules over `C₂` are the
external product of the modules over `E`, as a bimodule category from `commAlg k P` to
`Vect`, and the identity bimodule category of `commAlg k S`. -/
noncomputable def externalEvRegular (e₂ : E ⊗[k] S ≃ₐ[k] C₂)
    (h₂W : ∀ (p : P) (s : S),
      algebraMap W C₂ (e' (p ⊗ₜ[k] s)) = e₂ (algebraMap P E p ⊗ₜ[k] s))
    (h₂S : ∀ (c : k) (s : S),
      algebraMap S C₂ (Algebra.TensorProduct.lid k S (c ⊗ₜ[k] s)) =
        e₂ (algebraMap k E c ⊗ₜ[k] s)) :
    FinBimodCat.ExternalProduct (commBimod k P k E) (FinBimodCat.regular (commAlg k S))
      (commProduct e') (commProduct (Algebra.TensorProduct.lid k S)) (commBimod k W S C₂) :=
  (commExternal e' (Algebra.TensorProduct.lid k S) e₂ h₂W h₂S).precomp
    (𝟙 (commBimod k P k E)) (ofRegular k S)

/-- The 1-morphism `coev ⊠ id`: the modules over `C₂ ≃ E ⊗ S` are also the external product
of the modules over `E`, as a bimodule category from `Vect` to `commAlg k P`, and the
identity bimodule category of `commAlg k S`. -/
noncomputable def externalCoevRegular (e₂ : E ⊗[k] S ≃ₐ[k] C₂)
    (h₂W : ∀ (p : P) (s : S),
      algebraMap W C₂ (e' (p ⊗ₜ[k] s)) = e₂ (algebraMap P E p ⊗ₜ[k] s))
    (h₂S : ∀ (c : k) (s : S),
      algebraMap S C₂ (Algebra.TensorProduct.lid k S (c ⊗ₜ[k] s)) =
        e₂ (algebraMap k E c ⊗ₜ[k] s)) :
    FinBimodCat.ExternalProduct (commBimod k k P E) (FinBimodCat.regular (commAlg k S))
      (commProduct (Algebra.TensorProduct.lid k S)) (commProduct e') (commBimod k S W C₂) :=
  (commExternal (Algebra.TensorProduct.lid k S) e' e₂ h₂S h₂W).precomp
    (𝟙 (commBimod k k P E)) (ofRegular k S)

/-- The 1-morphism `id ⊠ ev`: the modules over `C₁ ≃ S ⊗ E` are also the external product
of the identity bimodule category of `commAlg k S` and the modules over `E` as a bimodule
category from `commAlg k P` to `Vect`. -/
noncomputable def externalRegularEv (e₁ : S ⊗[k] E ≃ₐ[k] C₁)
    (h₁S : ∀ (s : S) (c : k),
      algebraMap S C₁ (Algebra.TensorProduct.rid k k S (s ⊗ₜ[k] c)) =
        e₁ (s ⊗ₜ[k] algebraMap k E c))
    (h₁W : ∀ (s : S) (p : P),
      algebraMap W C₁ (e (s ⊗ₜ[k] p)) = e₁ (s ⊗ₜ[k] algebraMap P E p)) :
    FinBimodCat.ExternalProduct (FinBimodCat.regular (commAlg k S)) (commBimod k P k E)
      (commProduct e) (commProduct (Algebra.TensorProduct.rid k k S)) (commBimod k W S C₁) :=
  (commExternal e (Algebra.TensorProduct.rid k k S) e₁ h₁W h₁S).precomp (ofRegular k S)
    (𝟙 (commBimod k P k E))

/-- Exchanging the two factors of a tensor product of algebras over `W`, as an isomorphism
of algebras over the ground field. -/
noncomputable def relTensorComm : C₂ ⊗[W] C₁ ≃ₐ[k] C₁ ⊗[W] C₂ :=
  (Algebra.TensorProduct.comm W C₂ C₁).restrictScalars k

omit [Module.Finite k W] [IsSemisimpleRing W] [Module.Finite k C₁] [Module.Finite k C₂] in
/-- The exchange of the two factors on a pure tensor. -/
theorem relTensorComm_tmul (x : C₂) (y : C₁) :
    relTensorComm (k := k) (W := W) (x ⊗ₜ[W] y) = y ⊗ₜ[W] x := rfl

/-- The first zigzag equation of the self-duality of the modules over a commutative
semisimple algebra `S` whose tensor powers are semisimple. The data are presentations
`P ≃ S ⊗ S` and `W ≃ S ⊗ P ≃ P ⊗ S` of the tensor powers, an algebra `E` over `P` for the
evaluation and the coevaluation, presentations `C₁ ≃ S ⊗ E` and `C₂ ≃ E ⊗ S` of the algebras
of `id ⊠ coev` and `ev ⊠ id` with their structure maps over `S` and `W`, and the zigzag
isomorphism `C₁ ⊗[W] C₂ ≃ S`, which respects the structure maps of `S` on both sides. Then
the composite of `id ⊠ coev` and `ev ⊠ id` is equivalent to the identity bimodule category
of `commAlg k S`, the products being the modules over `P` and the evaluation and the
coevaluation the modules over `E`. -/
theorem exists_zigzag
    (hassoc : ∀ a b c : S, e (a ⊗ₜ[k] eP (b ⊗ₜ[k] c)) = e' (eP (a ⊗ₜ[k] b) ⊗ₜ[k] c))
    (e₁ : S ⊗[k] E ≃ₐ[k] C₁)
    (h₁S : ∀ (s : S) (c : k),
      algebraMap S C₁ (Algebra.TensorProduct.rid k k S (s ⊗ₜ[k] c)) =
        e₁ (s ⊗ₜ[k] algebraMap k E c))
    (h₁W : ∀ (s : S) (p : P),
      algebraMap W C₁ (e (s ⊗ₜ[k] p)) = e₁ (s ⊗ₜ[k] algebraMap P E p))
    (e₂ : E ⊗[k] S ≃ₐ[k] C₂)
    (h₂W : ∀ (p : P) (s : S),
      algebraMap W C₂ (e' (p ⊗ₜ[k] s)) = e₂ (algebraMap P E p ⊗ₜ[k] s))
    (h₂S : ∀ (c : k) (s : S),
      algebraMap S C₂ (Algebra.TensorProduct.lid k S (c ⊗ₜ[k] s)) =
        e₂ (algebraMap k E c ⊗ₜ[k] s))
    (z : C₁ ⊗[W] C₂ ≃ₐ[k] S)
    (hz₁ : ∀ s : S, z (algebraMap S C₁ s ⊗ₜ[W] (1 : C₂)) = s)
    (hz₂ : ∀ s : S, z ((1 : C₁) ⊗ₜ[W] algebraMap S C₂ s) = s) :
    ∃ (V : FinTensorCat.{w, w, w + 1} k)
      (T : FinTensorCat.Product (commAlg k S) (commAlg k P) V)
      (T' : FinTensorCat.Product (commAlg k P) (commAlg k S) V)
      (U : FinTensorCat.Product (commAlg k S) (FinTensorCat.vect k) (commAlg k S))
      (U' : FinTensorCat.Product (FinTensorCat.vect k) (commAlg k S) (commAlg k S))
      (I : FinBimodCat k (commAlg k S) V) (J : FinBimodCat k V (commAlg k S))
      (Z : FinBimodCat k (commAlg k S) (commAlg k S)),
      FinTensorCat.Product.IsAssociative (commProduct eP) (commProduct eP) T T' ∧
        U.IsRightUnit ∧ U'.IsLeftUnit ∧
          Nonempty (FinBimodCat.ExternalProduct (FinBimodCat.regular (commAlg k S))
            (commBimod k k P E) U T I) ∧
            Nonempty (FinBimodCat.ExternalProduct (commBimod k P k E)
              (FinBimodCat.regular (commAlg k S)) T' U' J) ∧
              Nonempty (FinBimodCat.Composite I J Z) ∧
                Nonempty (Bicategory.Equivalence Z (FinBimodCat.regular (commAlg k S))) :=
  ⟨commAlg k W, commProduct e, commProduct e',
    commProduct (Algebra.TensorProduct.rid k k S), commProduct (Algebra.TensorProduct.lid k S),
    commBimod k S W C₁, commBimod k W S C₂, commBimod k S S S,
    commProduct_isAssociative eP eP e e' hassoc, commProduct_isRightUnit k S,
    commProduct_isLeftUnit k S, ⟨externalRegularCoev e e₁ h₁S h₁W⟩,
    ⟨externalEvRegular e' e₂ h₂W h₂S⟩, ⟨commComposite k z hz₁ hz₂⟩,
    ⟨regularEquivalence k S⟩⟩

/-- The second zigzag equation of the self-duality of the modules over a commutative
semisimple algebra `S` whose tensor powers are semisimple, from the data of `exists_zigzag`:
the composite of `coev ⊠ id` and `id ⊠ ev` is equivalent to the identity bimodule category
of `commAlg k S`. It is the first zigzag with the two factors of `C₁ ⊗[W] C₂` exchanged. -/
theorem exists_zigzag'
    (hassoc : ∀ a b c : S, e (a ⊗ₜ[k] eP (b ⊗ₜ[k] c)) = e' (eP (a ⊗ₜ[k] b) ⊗ₜ[k] c))
    (e₁ : S ⊗[k] E ≃ₐ[k] C₁)
    (h₁S : ∀ (s : S) (c : k),
      algebraMap S C₁ (Algebra.TensorProduct.rid k k S (s ⊗ₜ[k] c)) =
        e₁ (s ⊗ₜ[k] algebraMap k E c))
    (h₁W : ∀ (s : S) (p : P),
      algebraMap W C₁ (e (s ⊗ₜ[k] p)) = e₁ (s ⊗ₜ[k] algebraMap P E p))
    (e₂ : E ⊗[k] S ≃ₐ[k] C₂)
    (h₂W : ∀ (p : P) (s : S),
      algebraMap W C₂ (e' (p ⊗ₜ[k] s)) = e₂ (algebraMap P E p ⊗ₜ[k] s))
    (h₂S : ∀ (c : k) (s : S),
      algebraMap S C₂ (Algebra.TensorProduct.lid k S (c ⊗ₜ[k] s)) =
        e₂ (algebraMap k E c ⊗ₜ[k] s))
    (z : C₁ ⊗[W] C₂ ≃ₐ[k] S)
    (hz₁ : ∀ s : S, z (algebraMap S C₁ s ⊗ₜ[W] (1 : C₂)) = s)
    (hz₂ : ∀ s : S, z ((1 : C₁) ⊗ₜ[W] algebraMap S C₂ s) = s) :
    ∃ (V : FinTensorCat.{w, w, w + 1} k)
      (T : FinTensorCat.Product (commAlg k S) (commAlg k P) V)
      (T' : FinTensorCat.Product (commAlg k P) (commAlg k S) V)
      (U : FinTensorCat.Product (commAlg k S) (FinTensorCat.vect k) (commAlg k S))
      (U' : FinTensorCat.Product (FinTensorCat.vect k) (commAlg k S) (commAlg k S))
      (I : FinBimodCat k (commAlg k S) V) (J : FinBimodCat k V (commAlg k S))
      (Z : FinBimodCat k (commAlg k S) (commAlg k S)),
      FinTensorCat.Product.IsAssociative (commProduct eP) (commProduct eP) T T' ∧
        U.IsRightUnit ∧ U'.IsLeftUnit ∧
          Nonempty (FinBimodCat.ExternalProduct (commBimod k k P E)
            (FinBimodCat.regular (commAlg k S)) U' T' I) ∧
            Nonempty (FinBimodCat.ExternalProduct (FinBimodCat.regular (commAlg k S))
              (commBimod k P k E) T U J) ∧
              Nonempty (FinBimodCat.Composite I J Z) ∧
                Nonempty (Bicategory.Equivalence Z (FinBimodCat.regular (commAlg k S))) :=
  ⟨commAlg k W, commProduct e, commProduct e',
    commProduct (Algebra.TensorProduct.rid k k S), commProduct (Algebra.TensorProduct.lid k S),
    commBimod k S W C₂, commBimod k W S C₁, commBimod k S S S,
    commProduct_isAssociative eP eP e e' hassoc, commProduct_isRightUnit k S,
    commProduct_isLeftUnit k S, ⟨externalCoevRegular e' e₂ h₂W h₂S⟩,
    ⟨externalRegularEv e e₁ h₁S h₁W⟩, ⟨commComposite k (relTensorComm.trans z) hz₂ hz₁⟩,
    ⟨regularEquivalence k S⟩⟩

end Zigzag

end TensorCat.CommModules
