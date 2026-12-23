/-
Modules over commutative semisimple algebras as finite tensor categories, and modules over
algebras over two of them as finite bimodule categories.
-/
import Canon.Lemmas.TensorCat.CommModules.Action
import Canon.Lemmas.TensorCat.CommModules.Rigid
import Canon.Lemmas.TensorCat.FiniteModules.Semisimple
import Canon.TensorCat.TC.Vect

/-!
# Finite tensor categories of modules over commutative semisimple algebras

Let `k` be a field. A commutative semisimple finite-dimensional `k`-algebra `S` gives a finite
tensor category over `k`: the finitely generated `S`-modules with the tensor product over
`S` (`commAlg k S`). For `S = k` this is the category of finite-dimensional vector spaces
(`commAlg_self`); for a finite extension field it is the category of vector spaces over the
extension, whose unit object has endomorphisms of dimension `[S : k]`; for `S = k × k` it is
a direct sum of two copies of the vector spaces.

A finite-dimensional algebra `A` over two such algebras `S` and `T` (compatibly with `k`)
gives a finite bimodule category from `commAlg k S` to `commAlg k T`: the finitely generated
`A`-modules, with `X ⊙ₗ M = M ⊗[S] X` and `M ⊙ᵣ Y = M ⊗[T] Y` (`commBimod k S T A`). The
identity bimodule category of `commAlg k S` is `commBimod k S S S` up to the symmetry of the
tensor product.
-/

open CategoryTheory MonoidalCategory TensorProduct

universe w

namespace TensorCat.CommModules

section Tensor

variable (k : Type w) [Field k] (S : Type w) [CommRing S] [Algebra k S]

/-- A scalar of `k` acts on a morphism of `S`-modules as its image in `S` does. -/
theorem smul_hom_eq {V W : FGModuleCat.{w} S} (r : k) (f : V ⟶ W) :
    r • f = algebraMap k S r • f := by
  apply FGModuleCat.hom_ext
  ext x
  change algebraMap k S r • f.hom.hom x = algebraMap k S r • f.hom.hom x
  rfl

/-- The tensor product of finitely generated modules over a commutative `k`-algebra is
`k`-bilinear on morphisms. -/
theorem monoidalLinear : MonoidalLinear k (FGModuleCat.{w} S) where
  whiskerLeft_smul X _ _ r f := by
    rw [smul_hom_eq k S r f, smul_hom_eq k S r (X ◁ f), MonoidalLinear.whiskerLeft_smul]
  smul_whiskerRight r _ _ f X := by
    rw [smul_hom_eq k S r f, smul_hom_eq k S r (f ▷ X), MonoidalLinear.smul_whiskerRight]

variable [Module.Finite k S] [IsSemisimpleRing S]

/-- The finitely generated modules over a commutative semisimple finite-dimensional
`k`-algebra `S`, with the tensor product over `S`, as a finite tensor category over `k`. -/
noncomputable def commAlg : FinTensorCat.{w, w, w + 1} k where
  carrier := FGModuleCat.{w} S
  isFiniteAbelian := FiniteModules.isFiniteAbelian k S
  tensor_bilinear :=
    haveI := monoidalLinear k S
    isRightExactBilinear_curriedTensor_of_rigid k _ (nonempty_rigidCategory S)
  rigid := nonempty_rigidCategory S

/-- The objects of `commAlg k S` are the finitely generated `S`-modules. -/
theorem commAlg_carrier : (commAlg k S).carrier = FGModuleCat.{w} S :=
  rfl

end Tensor

/-- For `S = k` the finite tensor category `commAlg k S` is the category of
finite-dimensional vector spaces, the unit object of the 3-category. -/
theorem commAlg_self (k : Type w) [Field k] : commAlg k k = FinTensorCat.vect k :=
  rfl

section Bimodule

variable (k : Type w) [Field k] (S : Type w) [CommRing S] [Algebra k S] [Module.Finite k S]
  [IsSemisimpleRing S] (T : Type w) [CommRing T] [Algebra k T] [Module.Finite k T]
  [IsSemisimpleRing T] (A : Type w) [Ring A] [Algebra k A] [Module.Finite k A] [Algebra S A]
  [IsScalarTower k S A] [Algebra T A] [IsScalarTower k T A]

/-- The finitely generated modules over a finite-dimensional algebra `A` over two commutative
semisimple algebras `S` and `T`, as a finite bimodule category from `commAlg k S` to
`commAlg k T`: an `S`-module `X` acts from the left by `X ⊙ₗ M = M ⊗[S] X` and a `T`-module
`Y` acts from the right by `M ⊙ᵣ Y = M ⊗[T] Y`. -/
noncomputable def commBimod : FinBimodCat k (commAlg k S) (commAlg k T) where
  carrier := FGModuleCat.{w} A
  leftAction := leftAction S A
  rightAction := rightAction T A
  bimodule := bimoduleCategory S T A
  isFiniteAbelian := FiniteModules.isFiniteAbelian k A
  leftAction_bilinear := isRightExactBilinear_leftAction k S A
  rightAction_bilinear := isRightExactBilinear_rightAction k T A

/-- The objects of `commBimod k S T A` are the finitely generated `A`-modules. -/
theorem commBimod_carrier : (commBimod k S T A).carrier = FGModuleCat.{w} A :=
  rfl

end Bimodule

end TensorCat.CommModules
