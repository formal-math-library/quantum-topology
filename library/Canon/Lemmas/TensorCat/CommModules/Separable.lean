/-
Tensor products of finite unramified commutative algebras over a field are semisimple, and
the bimodule categories of modules over semisimple algebras are semisimple.
-/
import Canon.Lemmas.TensorCat.CommModules.Cells
import Canon.Lemmas.TensorCat.ModuleAdjoint.AdjointChain
import Mathlib.Algebra.Ring.Fin
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Unramified.Pi

/-!
# Separable commutative algebras and semisimple module categories

A finite-dimensional commutative algebra `S` over a field `k` is separable when it is
formally unramified over `k` (Mathlib's `Algebra.FormallyUnramified k S`): for such algebras
this is equivalent to being étale, and to `S ⊗[k] S` being reduced. Finite products of copies
of `k` and finite separable field extensions of `k` are of this kind.

* `formallyUnramified_tensorProduct`: the tensor product of two formally unramified algebras
  is formally unramified.
* `isSemisimpleRing_of_formallyUnramified`, `isSemisimpleRing_tensorProduct`,
  `isSemisimpleRing_tensorProduct₃`: a finite-dimensional formally unramified commutative
  algebra `S` is semisimple, and so are `S ⊗[k] T` and `S ⊗[k] (T ⊗[k] U)` for algebras of
  this kind.
* `formallyUnramified_relTensorProduct`, `isSemisimpleRing_relTensorProduct`: the same for
  the tensor product `A ⊗[T] B` over a commutative `k`-algebra `T`.
* `formallyUnramified_prod_self`: the product of two copies of a formally unramified algebra
  is formally unramified; in particular `k × k` is.
* `isSemisimpleRing_tensorProduct_of_isSeparable`: the tensor square of a finite separable
  field extension is semisimple.
* `isSemisimple_commAlg`, `isSemisimple_commBimod_iff`: the categories of finitely generated
  modules over semisimple algebras are semisimple.
* `isSemisimple_fgModuleCat_relTensorProduct`: the modules over `A ⊗[T] B` form a semisimple
  category, for finite-dimensional formally unramified commutative algebras `A` and `B`.
* `hasAdjointChain_commBimod`: every 2-morphism between the bimodule categories of modules
  over two semisimple algebras is part of an infinite chain of adjunctions.
-/

open CategoryTheory TensorProduct

universe w

namespace TensorCat.CommModules

section Unramified

variable (k : Type*) [Field k] (S T U : Type*) [CommRing S] [CommRing T] [CommRing U]
  [Algebra k S] [Algebra k T] [Algebra k U]

/-- The tensor product of two formally unramified commutative algebras over `k` is formally
unramified over `k`: it is a base change of the second algebra to the first. -/
theorem formallyUnramified_tensorProduct [Algebra.FormallyUnramified k S]
    [Algebra.FormallyUnramified k T] : Algebra.FormallyUnramified k (S ⊗[k] T) :=
  Algebra.FormallyUnramified.comp k S (S ⊗[k] T)

/-- A finite-dimensional commutative algebra that is formally unramified over the field `k`
is a semisimple ring: it is Artinian and reduced. -/
theorem isSemisimpleRing_of_formallyUnramified [Module.Finite k S]
    [Algebra.FormallyUnramified k S] : IsSemisimpleRing S := by
  have : IsArtinianRing S := IsArtinianRing.of_finite k S
  have : IsReduced S := Algebra.FormallyUnramified.isReduced_of_field k S
  exact IsArtinianRing.isSemisimpleRing_of_isReduced S

/-- The tensor product over `k` of two finite-dimensional commutative algebras that are
formally unramified over `k` is a semisimple ring. -/
theorem isSemisimpleRing_tensorProduct [Module.Finite k S] [Module.Finite k T]
    [Algebra.FormallyUnramified k S] [Algebra.FormallyUnramified k T] :
    IsSemisimpleRing (S ⊗[k] T) :=
  have := formallyUnramified_tensorProduct k S T
  isSemisimpleRing_of_formallyUnramified k (S ⊗[k] T)

/-- The tensor product over `k` of three finite-dimensional commutative algebras that are
formally unramified over `k` is a semisimple ring. -/
theorem isSemisimpleRing_tensorProduct₃ [Module.Finite k S] [Module.Finite k T]
    [Module.Finite k U] [Algebra.FormallyUnramified k S] [Algebra.FormallyUnramified k T]
    [Algebra.FormallyUnramified k U] : IsSemisimpleRing (S ⊗[k] (T ⊗[k] U)) :=
  have := formallyUnramified_tensorProduct k T U
  isSemisimpleRing_tensorProduct k S (T ⊗[k] U)

/-- The product of two copies of a formally unramified commutative algebra over `k` is
formally unramified over `k`; in particular `k × k` is. -/
theorem formallyUnramified_prod_self [Algebra.FormallyUnramified k S] :
    Algebra.FormallyUnramified k (S × S) :=
  Algebra.FormallyUnramified.of_equiv
    (AlgEquiv.ofRingEquiv (f := RingEquiv.piFinTwo fun _ : Fin 2 => S) fun _ => rfl :
      (Fin 2 → S) ≃ₐ[k] S × S)

/-- A finite separable field extension of `k` is a semisimple ring whose tensor square over
`k` is semisimple. -/
theorem isSemisimpleRing_tensorProduct_of_isSeparable (K : Type*) [Field K] [Algebra k K]
    [Module.Finite k K] [Algebra.IsSeparable k K] : IsSemisimpleRing (K ⊗[k] K) :=
  have := Algebra.FormallyUnramified.of_isSeparable k K
  isSemisimpleRing_tensorProduct k K K

end Unramified

section Relative

variable (k : Type*) [Field k] (T A B : Type*) [CommRing T] [CommRing A] [CommRing B]
  [Algebra k T] [Algebra k A] [Algebra k B] [Algebra T A] [Algebra T B] [IsScalarTower k T A]
  [IsScalarTower k T B]

/-- The tensor product over a commutative `k`-algebra `T` of two commutative `T`-algebras that
are formally unramified over `k` is formally unramified over `k`: the second factor is
formally unramified over `T`, so the tensor product is formally unramified over the first
factor. -/
theorem formallyUnramified_relTensorProduct [Algebra.FormallyUnramified k A]
    [Algebra.FormallyUnramified k B] : Algebra.FormallyUnramified k (A ⊗[T] B) :=
  have : Algebra.FormallyUnramified T B := Algebra.FormallyUnramified.of_restrictScalars k T B
  Algebra.FormallyUnramified.comp k A (A ⊗[T] B)

/-- The tensor product over `T` of two finite-dimensional commutative `T`-algebras that are
formally unramified over the field `k` is a semisimple ring. For `T = S ⊗[k] S` and
`A = B = S` this is the semisimplicity of `S ⊗[S ⊗[k] S] S`. -/
theorem isSemisimpleRing_relTensorProduct [Module.Finite k A] [Module.Finite k B]
    [Algebra.FormallyUnramified k A] [Algebra.FormallyUnramified k B] :
    IsSemisimpleRing (A ⊗[T] B) :=
  have := formallyUnramified_relTensorProduct k T A B
  have : Module.Finite T B := Module.Finite.of_restrictScalars_finite k T B
  have : Module.Finite k (A ⊗[T] B) := Module.Finite.trans A (A ⊗[T] B)
  isSemisimpleRing_of_formallyUnramified k (A ⊗[T] B)

end Relative

section Cells

variable (k : Type w) [Field k] (S : Type w) [CommRing S] [Algebra k S] [Module.Finite k S]
  [IsSemisimpleRing S] (T : Type w) [CommRing T] [Algebra k T] [Module.Finite k T]
  [IsSemisimpleRing T]

/-- The finite tensor category of modules over a commutative semisimple algebra is
semisimple. -/
theorem isSemisimple_commAlg : IsSemisimple (commAlg k S).carrier :=
  have : IsNoetherianRing S := IsNoetherianRing.of_finite k S
  FiniteModules.isSemisimple_iff_isSemisimpleRing.2 inferInstance

variable (A : Type w) [Ring A] [Algebra k A] [Module.Finite k A] [Algebra S A]
  [IsScalarTower k S A] [Algebra T A] [IsScalarTower k T A]

/-- The bimodule category of modules over an algebra `A` is semisimple exactly when `A` is a
semisimple ring. -/
theorem isSemisimple_commBimod_iff :
    IsSemisimple (commBimod k S T A).carrier ↔ IsSemisimpleRing A :=
  have : IsNoetherianRing A := IsNoetherianRing.of_finite k A
  FiniteModules.isSemisimple_iff_isSemisimpleRing

variable {A} (B : Type w) [Ring B] [Algebra k B] [Module.Finite k B] [Algebra S B]
  [IsScalarTower k S B] [Algebra T B] [IsScalarTower k T B]

/-- Every 2-morphism between the bimodule categories of modules over two semisimple algebras
is part of an infinite chain of adjunctions of 2-morphisms. -/
theorem hasAdjointChain_commBimod [IsSemisimpleRing A] [IsSemisimpleRing B]
    (f : commBimod k S T A ⟶ commBimod k S T B) : FinBimodCat.HasAdjointChain f :=
  have := (isSemisimple_commBimod_iff k S T A).2 inferInstance
  have := (isSemisimple_commBimod_iff k S T B).2 inferInstance
  FinBimodCat.hasAdjointChain_of_isSemisimple f

end Cells

section RelativeCells

variable (k : Type w) [Field k] (T A B : Type w) [CommRing T] [CommRing A] [CommRing B]
  [Algebra k T] [Algebra k A] [Algebra k B] [Algebra T A] [Algebra T B] [IsScalarTower k T A]
  [IsScalarTower k T B] [Module.Finite k A] [Module.Finite k B]
  [Algebra.FormallyUnramified k A] [Algebra.FormallyUnramified k B]

include k in
/-- The category of finitely generated modules over the tensor product `A ⊗[T] B` of two
finite-dimensional commutative algebras that are formally unramified over `k` is semisimple.
These are the categories underlying the composites of the bimodule categories of modules
over `A` and over `B`. -/
theorem isSemisimple_fgModuleCat_relTensorProduct :
    IsSemisimple (FGModuleCat.{w} (A ⊗[T] B)) :=
  have := isSemisimpleRing_relTensorProduct k T A B
  have : Module.Finite T B := Module.Finite.of_restrictScalars_finite k T B
  have : Module.Finite k (A ⊗[T] B) := Module.Finite.trans A (A ⊗[T] B)
  have : IsNoetherianRing (A ⊗[T] B) := IsNoetherianRing.of_finite k (A ⊗[T] B)
  FiniteModules.isSemisimple_iff_isSemisimpleRing.2 inferInstance

end RelativeCells

end TensorCat.CommModules
