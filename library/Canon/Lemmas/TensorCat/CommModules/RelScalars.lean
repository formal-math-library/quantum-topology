/-
The scalars of the cells of modules over commutative algebras, as explicit ring elements.
-/
import Canon.Lemmas.TensorCat.CommModules.Associator
import Canon.Lemmas.TensorCat.CommModules.ScalarFunctor

/-!
# The scalars of the bimodule categories of modules

An endomorphism `e` of the unit object of `commAlg k S`, the module `S`, is the
multiplication by the scalar `e 1`. On the bimodule categories of modules over algebras the
endomorphisms `leftScalar e M` and `rightScalar e M` that it induces are therefore the
multiplications by the image of `e 1` in the algebra:

* on `FinBimodCat.regular (commAlg k S)`: by `e 1` itself;
* on `commBimod k S T A`: by the images of `e 1` under the structure maps of `A`;
* on `relBimod k S W T A B`, the modules over `A ⊗[W] B`: by `s ⊗ 1` from the left and by
  `1 ⊗ t` from the right;
* on `relAssocBimod k S W V T A₁ A₂ A₃`, the modules over `A₁ ⊗[W] (A₂ ⊗[V] A₃)`: by
  `s ⊗ (1 ⊗ 1)` from the left and by `1 ⊗ (1 ⊗ t)` from the right.

The last two are stated for algebras in general position, so that the algebra structures
through the second factors never have to be named where the statements are used.
-/

open CategoryTheory MonoidalCategory TensorProduct

universe w

namespace TensorCat.CommModules

attribute [local instance] moduleOfAlgebraModule isScalarTower_of_algebraModule

section Regular

variable (k : Type w) [Field k] (S : Type w) [CommRing S] [Algebra k S] [Module.Finite k S]
  [IsSemisimpleRing S]

/-- On the identity bimodule category of `commAlg k S`, an endomorphism `e` of the module `S`
acts from the left as the scalar `e 1`. -/
theorem leftScalar_regular_apply
    (e : 𝟙_ (FGModuleCat.{w} S) ⟶ 𝟙_ (FGModuleCat.{w} S))
    (X : FGModuleCat.{w} S) (x : X) :
    (leftScalar (C := (commAlg k S).carrier)
        (M := (FinBimodCat.regular (commAlg k S)).carrier) e X).hom.hom x =
      e.hom.hom (1 : S) • x :=
  rfl

/-- On the identity bimodule category of `commAlg k S`, an endomorphism `e` of the module `S`
acts from the right as the scalar `e 1`. -/
theorem rightScalar_regular_apply
    (e : 𝟙_ (FGModuleCat.{w} S) ⟶ 𝟙_ (FGModuleCat.{w} S))
    (X : FGModuleCat.{w} S) (x : X) :
    (rightScalar (C := (commAlg k S).carrier)
        (M := (FinBimodCat.regular (commAlg k S)).carrier) e X).hom.hom x =
      e.hom.hom (1 : S) • x :=
  rfl

end Regular

section Comm

variable (k : Type w) [Field k] (S : Type w) [CommRing S] [Algebra k S] [Module.Finite k S]
  [IsSemisimpleRing S] (T : Type w) [CommRing T] [Algebra k T] [Module.Finite k T]
  [IsSemisimpleRing T] (A : Type w) [Ring A] [Algebra k A] [Module.Finite k A] [Algebra S A]
  [IsScalarTower k S A] [Algebra T A] [IsScalarTower k T A]

/-- On the modules over an algebra `A` over `S` and `T`, an endomorphism `e` of the module
`S` acts from the left as the image of the scalar `e 1` in `A`. -/
theorem leftScalar_commBimod_apply
    (e : 𝟙_ (FGModuleCat.{w} S) ⟶ 𝟙_ (FGModuleCat.{w} S))
    (M : FGModuleCat.{w} A) (x : M) :
    (leftScalar (C := (commAlg k S).carrier) (M := (commBimod k S T A).carrier) e M).hom.hom x =
      algebraMap S A (e.hom.hom (1 : S)) • x :=
  rfl

/-- On the modules over an algebra `A` over `S` and `T`, an endomorphism `e` of the module
`T` acts from the right as the image of the scalar `e 1` in `A`. -/
theorem rightScalar_commBimod_apply
    (e : 𝟙_ (FGModuleCat.{w} T) ⟶ 𝟙_ (FGModuleCat.{w} T))
    (M : FGModuleCat.{w} A) (x : M) :
    (rightScalar (C := (commAlg k T).carrier) (M := (commBimod k S T A).carrier) e M).hom.hom x =
      algebraMap T A (e.hom.hom (1 : T)) • x :=
  rfl

end Comm

section Rel

variable (k : Type w) [Field k] (S W T : Type w) [CommRing S] [CommRing W] [CommRing T]
  [Algebra k S] [Algebra k W] [Algebra k T] [Module.Finite k S] [Module.Finite k W]
  [Module.Finite k T] [IsSemisimpleRing S] [IsSemisimpleRing W] [IsSemisimpleRing T]
  (A B : Type w) [Ring A] [Ring B] [Algebra k A] [Algebra k B] [Module.Finite k A]
  [Module.Finite k B] [Algebra S A] [IsScalarTower k S A] [Algebra W A] [IsScalarTower k W A]
  [Algebra W B] [IsScalarTower k W B] [Algebra T B] [IsScalarTower k T B]

omit [Module.Finite k W] [IsSemisimpleRing W] in
/-- On the modules over `A ⊗[W] B`, for an algebra `A` over `S` and `W` and an algebra `B`
over `W` and `T`, an endomorphism `e` of the module `S` acts from the left as the element
`e 1 ⊗ 1`. -/
theorem leftScalar_relBimod_apply (e : 𝟙_ (FGModuleCat.{w} S) ⟶ 𝟙_ (FGModuleCat.{w} S))
    (M : FGModuleCat.{w} (A ⊗[W] B)) (x : M) :
    (leftScalar (C := (commAlg k S).carrier) (M := (relBimod k S W T A B).carrier) e M).hom.hom
        x = (algebraMap S A (e.hom.hom (1 : S)) ⊗ₜ[W] (1 : B)) • x :=
  rfl

omit [Module.Finite k W] [IsSemisimpleRing W] in
/-- On the modules over `A ⊗[W] B`, for an algebra `A` over `S` and `W` and an algebra `B`
over `W` and `T`, an endomorphism `e` of the module `T` acts from the right as the element
`1 ⊗ e 1`. -/
theorem rightScalar_relBimod_apply (e : 𝟙_ (FGModuleCat.{w} T) ⟶ 𝟙_ (FGModuleCat.{w} T))
    (M : FGModuleCat.{w} (A ⊗[W] B)) (x : M) :
    (rightScalar (C := (commAlg k T).carrier) (M := (relBimod k S W T A B).carrier) e M).hom.hom
        x = ((1 : A) ⊗ₜ[W] algebraMap T B (e.hom.hom (1 : T))) • x :=
  rfl

end Rel

section RelAssoc

variable (k : Type w) [Field k] (S W V T : Type w) [CommRing S] [Algebra k S]
  [Module.Finite k S] [IsSemisimpleRing S] [CommRing W] [Algebra k W] [Module.Finite k W]
  [IsSemisimpleRing W] [CommRing V] [Algebra k V] [Module.Finite k V] [IsSemisimpleRing V]
  [CommRing T] [Algebra k T] [Module.Finite k T] [IsSemisimpleRing T] (A₁ A₂ A₃ : Type w)
  [Ring A₁] [Ring A₂] [Ring A₃] [Algebra k A₁] [Algebra k A₂] [Algebra k A₃]
  [Module.Finite k A₁] [Module.Finite k A₂] [Module.Finite k A₃] [Algebra S A₁]
  [IsScalarTower k S A₁] [Algebra W A₁] [IsScalarTower k W A₁] [Algebra W A₂]
  [IsScalarTower k W A₂] [Algebra V A₂] [IsScalarTower k V A₂] [Algebra V A₃]
  [IsScalarTower k V A₃] [Algebra T A₃] [IsScalarTower k T A₃]

omit [Module.Finite k W] [IsSemisimpleRing W] [Module.Finite k V] [IsSemisimpleRing V] in
/-- On the modules over `A₁ ⊗[W] (A₂ ⊗[V] A₃)`, an endomorphism `e` of the module `S` acts
from the left as the element `e 1 ⊗ (1 ⊗ 1)`. -/
theorem leftScalar_relAssocBimod_apply
    (e : 𝟙_ (FGModuleCat.{w} S) ⟶ 𝟙_ (FGModuleCat.{w} S))
    (Z : FGModuleCat.{w} (A₁ ⊗[W] (A₂ ⊗[V] A₃))) (z : Z) :
    (leftScalar (C := (commAlg k S).carrier)
        (M := (relAssocBimod k S W V T A₁ A₂ A₃).carrier) e Z).hom.hom z =
      (algebraMap S A₁ (e.hom.hom (1 : S)) ⊗ₜ[W] ((1 : A₂) ⊗ₜ[V] (1 : A₃))) • z :=
  rfl

omit [Module.Finite k W] [IsSemisimpleRing W] [Module.Finite k V] [IsSemisimpleRing V] in
/-- On the modules over `A₁ ⊗[W] (A₂ ⊗[V] A₃)`, an endomorphism `e` of the module `T` acts
from the right as the element `1 ⊗ (1 ⊗ e 1)`. -/
theorem rightScalar_relAssocBimod_apply
    (e : 𝟙_ (FGModuleCat.{w} T) ⟶ 𝟙_ (FGModuleCat.{w} T))
    (Z : FGModuleCat.{w} (A₁ ⊗[W] (A₂ ⊗[V] A₃))) (z : Z) :
    (rightScalar (C := (commAlg k T).carrier)
        (M := (relAssocBimod k S W V T A₁ A₂ A₃).carrier) e Z).hom.hom z =
      ((1 : A₁) ⊗ₜ[W] ((1 : A₂) ⊗ₜ[V] algebraMap T A₃ (e.hom.hom (1 : T)))) • z :=
  rfl

end RelAssoc

end TensorCat.CommModules
