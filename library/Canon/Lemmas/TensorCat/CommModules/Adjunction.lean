/-
The adjunction between the two bimodule categories of modules over a commutative algebra
over two commutative semisimple algebras, and its infinite chain.
-/
import Canon.Lemmas.TensorCat.CommModules.AdjunctionUnit
import Canon.Lemmas.TensorCat.CommModules.AdjunctionCounit
import Canon.Lemmas.TensorCat.CommModules.AdjunctionCounitRight
import Canon.Lemmas.TensorCat.CommModules.Separable
import Canon.Lemmas.TensorCat.ModuleAdjoint.AdjunctionChain

/-!
# Adjunctions between bimodule categories of modules over a commutative algebra

Let `S` and `T` be commutative semisimple finite-dimensional algebras over a field `k` and
`A` a commutative finite-dimensional algebra over both. The modules over `A` form a
1-morphism `commBimod k S T A` from `commAlg k S` to `commAlg k T` of the 3-category of
finite tensor categories, and a 1-morphism `commBimod k T S A` in the other direction.

* `commAdjunction k S T A`: the 1-morphism `commBimod k S T A` is left adjoint to
  `commBimod k T S A`. The composites are the modules over `A ⊗[T] A` and over `A ⊗[S] A`;
  the unit is `X ↦ A ⊗[S] X` (`adjUnit`), the counit takes the coinvariants `Q ↦ Q / J Q`
  for the kernel `J` of the multiplication of `A` (`adjCounit`).
* `commAdjunctionChain k S T A`: as the roles of `S` and `T` are symmetric, the two
  1-morphisms are adjoint on both sides, and `commBimod k S T A` is part of the infinite
  chain of adjunctions that alternates between them.
* `hasAdjointChains_commAdjunctionChain`: when `A` is moreover formally unramified over
  `k`, that is, separable, the units and the counits of this chain are themselves part of
  infinite chains of adjunctions of 2-morphisms.
-/

open CategoryTheory MonoidalCategory TensorProduct

open scoped MonoidalLeftAction MonoidalRightAction

universe w

namespace TensorCat.CommModules

attribute [local instance] moduleOfAlgebraModule isScalarTower_of_algebraModule

variable (k : Type w) [Field k] (S : Type w) [CommRing S] [Algebra k S] [Module.Finite k S]
  [IsSemisimpleRing S] (T : Type w) [CommRing T] [Algebra k T] [Module.Finite k T]
  [IsSemisimpleRing T] (A : Type w) [CommRing A] [Algebra k A] [Module.Finite k A]
  [Algebra S A] [IsScalarTower k S A] [Algebra T A] [IsScalarTower k T A]

/-- The left zigzag of the adjunction between `commBimod k S T A` and `commBimod k T S A`:
the composite of `m ↦ A ⊗[S] m`, the associativity equivalence and the coinvariants for
the last two factors is isomorphic to the identity of `commBimod k S T A`. -/
theorem exists_left_zigzag :
    ∃ (X Y : FinBimodCat k (commAlg k S) (commAlg k T))
      (cX : FinBimodCat.Composite (relBimod k S T S A A) (commBimod k S T A) X)
      (cY : FinBimodCat.Composite (commBimod k S T A) (relBimod k T S T A A) Y)
      (h₁ : commBimod k S T A ⟶ X) (a : X ⟶ Y) (h₂ : Y ⟶ commBimod k S T A),
      (FinBimodCat.Composite.leftUnit (commBimod k S T A)).IsInduced cX (adjUnit k S T A)
          (𝟙 (commBimod k S T A)) h₁ ∧
        FinBimodCat.Composite.IsAssociator (composite k S T S A A) cX (composite k T S T A A)
          cY a ∧
        cY.IsInduced (FinBimodCat.Composite.rightUnit (commBimod k S T A))
          (𝟙 (commBimod k S T A)) (adjCounit k T S A) h₂ ∧
        Nonempty (h₁ ≫ a ≫ h₂ ≅ 𝟙 (commBimod k S T A)) :=
  ⟨_, _, relAssocComposite k S T S T A A A, relAssocCompositeRight k S T S T A A A,
    adjUnitLeft k S T A, 𝟙 _, adjCoinvRight k S T A, isInduced_adjUnitLeft k S T A,
    isAssociator_relAssocComposite k S T S T A A A, isInduced_adjCoinvRight k S T A,
    ⟨isoOfNatIsoOfCommAlg k (zigzagLeftIso k S T A)⟩⟩

/-- The adjunction between the two bimodule categories of modules over a commutative
algebra `A` over commutative semisimple algebras `S` and `T`: the 1-morphism
`commBimod k S T A` from `commAlg k S` to `commAlg k T` is left adjoint to
`commBimod k T S A`. The composites are the categories of modules over `A ⊗[T] A` and over
`A ⊗[S] A`, the unit is the functor `X ↦ A ⊗[S] X` and the counit is the functor of
coinvariants `Q ↦ Q / J Q`, for the kernel `J` of the multiplication `A ⊗[S] A → A`. -/
noncomputable def commAdjunction :
    FinBimodCat.Adjunction (commBimod k S T A) (commBimod k T S A) where
  GF := relBimod k S T S A A
  compGF := composite k S T S A A
  FG := relBimod k T S T A A
  compFG := composite k T S T A A
  unit := adjUnit k S T A
  counit := adjCounit k T S A
  left_zigzag := exists_left_zigzag k S T A
  right_zigzag := exists_right_zigzag k S T A

/-- The infinite chain of adjunctions through the bimodule category of modules over a
commutative algebra `A` over `S` and `T`: the 1-morphisms `commBimod k S T A` and
`commBimod k T S A` are adjoint on both sides, so the chain alternates between them. -/
noncomputable def commAdjunctionChain : FinBimodCat.AdjunctionChain (commBimod k S T A) where
  forward _ := commBimod k S T A
  backward _ := commBimod k T S A
  forward_zero := rfl
  adjunction _ := commAdjunction k S T A
  adjunction' _ := commAdjunction k T S A

/-- When the commutative algebra `A` is formally unramified over `k`, that is, separable,
the units and the counits of the chain of adjunctions through `commBimod k S T A` are part
of infinite chains of adjunctions of 2-morphisms: the categories of modules over `S`, `T`,
`A ⊗[T] A` and `A ⊗[S] A` are then semisimple. -/
theorem hasAdjointChains_commAdjunctionChain [Algebra.FormallyUnramified k A] :
    (commAdjunctionChain k S T A).HasAdjointChains :=
  have := isSemisimple_commAlg k S
  have := isSemisimple_commAlg k T
  FinBimodCat.AdjunctionChain.hasAdjointChains_of_isSemisimple (commAdjunctionChain k S T A)
    (fun _ => isSemisimple_fgModuleCat_relTensorProduct k T A A)
    (fun _ => isSemisimple_fgModuleCat_relTensorProduct k S A A)
    (fun _ => isSemisimple_fgModuleCat_relTensorProduct k S A A)
    (fun _ => isSemisimple_fgModuleCat_relTensorProduct k T A A)

end TensorCat.CommModules
