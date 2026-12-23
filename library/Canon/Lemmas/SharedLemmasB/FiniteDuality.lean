/-
A duality between finite tensor categories is a duality in `Alg₁(Cat_k)`.
-/
import Canon.HigherFusion.GappedBoundary.AlgCatC.Dualizable
import Canon.Lemmas.SharedLemmasB.FiniteKellyProduct
import Canon.Lemmas.HigherFusion.GappedBoundary.FinToAlgCatC.Composite
import Canon.Lemmas.TensorCat.Dual.ProductSwap
import Canon.TensorCat.TC.Dualizable

/-!
# Dual finite tensor categories in `Alg₁(Cat_k)`

The library has dual objects in two symmetric monoidal 3-categories of tensor categories: the
finite tensor categories with their finite bimodule categories,
`TensorCat.FinTensorCat.Duality`, and the tensor categories with finite colimits,
`HigherFusion.TensorCatC.Duality`.  A duality in the first is one in the second, over any field.
An `A`–`B`-bimodule category leads from `A` to `B` in the first and from `B` to `A` in the second,
so the evaluation and the coevaluation exchange their roles.

* `SharedLemmasB.FiniteDuality.product`, `SharedLemmasB.FiniteDuality.externalProduct`: products of
  finite tensor categories and of finite bimodule categories are products in `Alg₁(Cat_k)`.
* `SharedLemmasB.FiniteDuality.duality`: dualities.
* `SharedLemmasB.FiniteDuality.fullDualizability`: full dualizability.
-/

namespace SharedLemmasB.FiniteDuality

open CategoryTheory MonoidalCategory TensorCat HigherFusion

universe w

variable {k : Type w} [Field k]

/-- A product of finite tensor categories is a product in `Alg₁(Cat_k)`. -/
def product {C D E : FinTensorCat.{w, w, w + 1} k} (T : FinTensorCat.Product C D E) :
    TensorCatC.Product (finToCatC C) (finToCatC D) (finToCatC E) where
  functor := T.functor
  monoidal := T.monoidal
  isDeligneKellyProduct := FiniteKellyProduct.isDeligneKellyProduct T.isDeligneTensorProduct

/-- A product of finite bimodule categories is a product of 1-morphisms in `Alg₁(Cat_k)`; source
and target are exchanged. -/
def externalProduct {A₁ A₂ A B₁ B₂ B : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k A₁ B₁}
    {N : FinBimodCat k A₂ B₂} {TA : FinTensorCat.Product A₁ A₂ A}
    {TB : FinTensorCat.Product B₁ B₂ B} {P : FinBimodCat k A B}
    (e : FinBimodCat.ExternalProduct M N TA TB P) :
    BimodCatC.ExternalProduct (finBimodToCatC M) (finBimodToCatC N) (product TB) (product TA)
      (finBimodToCatC P) where
  functor := e.functor
  isDeligneKellyProduct := FiniteKellyProduct.isDeligneKellyProduct e.isDeligneTensorProduct
  leftIso := e.leftIso
  rightIso := e.rightIso
  leftIso_naturality := e.leftIso_naturality
  rightIso_naturality := e.rightIso_naturality
  leftIso_associativity := e.leftIso_associativity
  leftIso_unitality := e.leftIso_unitality
  rightIso_associativity := e.rightIso_associativity
  rightIso_unitality := e.rightIso_unitality
  middle := e.middle

/-- **A duality between finite tensor categories is a duality in `Alg₁(Cat_k)`**, with the
coevaluation as evaluation and the evaluation as coevaluation. -/
noncomputable def duality {C D : FinTensorCat.{w, w, w + 1} k} (d : FinTensorCat.Duality C D) :
    TensorCatC.Duality (finToCatC C) (finToCatC D) where
  prod := finToCatC d.prod'
  prodPresentation := product d.prodPresentation'.swap
  prod' := finToCatC d.prod
  prodPresentation' := product d.prodPresentation.swap
  ev := finBimodToCatC d.coev
  coev := finBimodToCatC d.ev
  zigzag := by
    obtain ⟨W, T, T', U, U', I, J, Z, hT, hU, hU', ⟨eI⟩, ⟨eJ⟩, ⟨hZ⟩, ⟨eZ⟩⟩ := d.zigzag
    exact ⟨finToCatC W, product T'.swap, product T.swap, product U'.swap, product U.swap,
      finBimodToCatC J, finBimodToCatC I, finBimodToCatC Z, hT.swap, hU'.swap, hU.swap,
      ⟨externalProduct eJ.swap⟩, ⟨externalProduct eI.swap⟩, ⟨finCompositeToCatC hZ⟩,
      ⟨⟨eZ.hom, eZ.inv, eZ.unit, eZ.counit, eZ.left_triangle⟩⟩⟩
  zigzag' := by
    obtain ⟨W, T, T', U, U', I, J, Z, hT, hU, hU', ⟨eI⟩, ⟨eJ⟩, ⟨hZ⟩, ⟨eZ⟩⟩ := d.zigzag'
    exact ⟨finToCatC W, product T'.swap, product T.swap, product U'.swap, product U.swap,
      finBimodToCatC J, finBimodToCatC I, finBimodToCatC Z, hT.swap, hU'.swap, hU.swap,
      ⟨externalProduct eJ.swap⟩, ⟨externalProduct eI.swap⟩, ⟨finCompositeToCatC hZ⟩,
      ⟨⟨eZ.hom, eZ.inv, eZ.unit, eZ.counit, eZ.left_triangle⟩⟩⟩

variable {A B : FinTensorCat.{w, w, w + 1} k}

/-- The unit and the counit of an adjunction of finite bimodule categories keep their chains of
adjunctions in `Alg₁(Cat_k)`, also when the right adjoint is named by another index. -/
theorem hasAdjointChain_cast {F : FinBimodCat k A B} (G : ℤ → FinBimodCat k B A) {i j : ℤ}
    (h : i = j) {a : FinBimodCat.Adjunction F (G i)}
    (ha : FinTensorCat.FullDualizability.HasAdjointChains a) :
    let a' := finAdjunctionToCatC (cast (congrArg (fun j => FinBimodCat.Adjunction F (G j)) h) a)
    BimodCatC.HasAdjointChain a'.unit ∧ BimodCatC.HasAdjointChain a'.counit := by
  subst h
  exact ⟨hasAdjointChain_finHomToCatC ha.1, hasAdjointChain_finHomToCatC ha.2⟩

/-- A chain of adjunctions of finite bimodule categories whose units and counits lie in chains of
adjunctions is one in `Alg₁(Cat_k)`. -/
theorem hasAdjointChains {M : FinBimodCat k A B} (e : FinBimodCat.AdjunctionChain M)
    (h : ∀ n : ℤ, FinTensorCat.FullDualizability.HasAdjointChains (e.adjunction n) ∧
      FinTensorCat.FullDualizability.HasAdjointChains (e.adjunction' n)) :
    (finAdjunctionChainToCatC e).HasAdjointChains := fun n =>
  have h₁ := hasAdjointChain_cast e.forward (show -n - 1 + 1 = -n by omega) (h (-n - 1)).2
  have h₂ := hasAdjointChain_cast e.backward (show -(n + 1) = -n - 1 by omega) (h (-(n + 1))).1
  ⟨h₁.1, h₁.2, h₂.1, h₂.2⟩

/-- **A fully dualizable finite tensor category is fully dualizable in `Alg₁(Cat_k)`**, over any
field. -/
noncomputable def fullDualizability (d : A.FullDualizability) :
    (finToCatC A).FullDualizability where
  dual := finToCatC d.dual
  duality := duality d.duality
  chains := by
    obtain ⟨e, he⟩ := d.ev_chain
    obtain ⟨c, hc⟩ := d.coev_chain
    exact ⟨⟨finAdjunctionChainToCatC c, hasAdjointChains c hc⟩,
      ⟨finAdjunctionChainToCatC e, hasAdjointChains e he⟩⟩

end SharedLemmasB.FiniteDuality
