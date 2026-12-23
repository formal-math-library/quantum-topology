/-
Over a field that is not perfect, two finite tensor categories need not have a Deligne tensor
product among finite tensor categories.
-/
import Canon.Lemmas.TensorCat.CommModules.Product
import Canon.Lemmas.TensorCat.Dual.ZigzagSemisimple
import Canon.Lemmas.TensorCat.DualNumberModules
import Canon.Lemmas.TensorCat.DualProjective
import Canon.Lemmas.TensorCat.FiniteModules.Inseparable
import Canon.Lemmas.TensorCat.RelativeDeligneUnit
import Canon.Lemmas.FieldTheory.RatFuncImperfect

/-!
# Deligne tensor products over imperfect fields

The monoidal product of the 3-category of finite tensor categories needs a perfect ground
field. For a finite inseparable extension `K` of `k` the vector spaces over `K` form a
semisimple finite tensor category over `k`, and its Deligne square, as a linear category, is
the category of modules over `K ⊗[k] K`, in which the image of the two units is free. A rigid
category with a projective unit has only projective objects, and this one is not semisimple;
so no finite tensor category is a Deligne tensor product of the two factors.

* `TensorCat.projective_of_projective_tensorUnit`: in a rigid monoidal category with
  projective unit every object is projective.
* `TensorCat.exists_isEmpty_product_of_not_perfectField`: over every field that is not
  perfect there are semisimple finite tensor categories `C`, `D` without a product.
* `TensorCat.isEmpty_product_commAlg_of_not_isSeparable`: for every finite inseparable
  extension `K` the category of vector spaces over `K` has no square.
* `TensorCat.exists_not_perfectField_isEmpty_product`: such a field exists in characteristic
  `p`, for every prime `p`.
-/

open CategoryTheory MonoidalCategory TensorProduct

universe w v u

namespace TensorCat

/-- In a rigid monoidal category whose unit object is projective every object is projective. -/
theorem projective_of_projective_tensorUnit {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] (h : Projective (𝟙_ C)) (X : C) : Projective X := by
  have := projective_tensor_of_exactPairing (𝟙_ C) X (HasRightDual.rightDual X)
    (HasRightDual.rightDual (HasRightDual.rightDual X))
  exact Projective.of_iso (λ_ X) this

open CommModules FiniteModules in
/-- For a finite field extension `K` of `k` such that the modules over `K ⊗[k] K` are not
semisimple, the finite tensor category of vector spaces over `K` has no Deligne tensor square
among finite tensor categories. -/
theorem isEmpty_product_commAlg_of_not_isSemisimple (k K : Type w) [Field k] [Field K]
    [Algebra k K] [Module.Finite k K]
    (hns : ¬ IsSemisimple (FGModuleCat.{w} (K ⊗[k] K))) (E : FinTensorCat.{w, w, w + 1} k) :
    IsEmpty (FinTensorCat.Product (commAlg k K) (commAlg k K) E) := by
  refine ⟨fun T => hns ?_⟩
  obtain ⟨e, -, ⟨φ⟩⟩ := T.isDeligneTensorProduct.exists_equivalence
    (isDeligneTensorProduct_curry_prodFunctor
      (AlgEquiv.refl : K ⊗[k] K ≃ₐ[k] K ⊗[k] K))
  let u : FGModuleCat.{w} K := 𝟙_ (FGModuleCat.{w} K)
  have h₁ : e.functor.obj (𝟙_ E.carrier) ≅ 𝟙_ (FGModuleCat.{w} (K ⊗[k] K)) :=
    e.functor.mapIso (Functor.Monoidal.εIso T.functor) ≪≫ (φ.app u).app u ≪≫
      (prodεIso (AlgEquiv.refl : K ⊗[k] K ≃ₐ[k] K ⊗[k] K)).symm
  have hu : Projective (𝟙_ E.carrier) :=
    (e.map_projective_iff _).1 (Projective.of_iso h₁.symm (projective_unit_fgModuleCat _))
  obtain ⟨_⟩ := E.rigid
  have hall : ∀ X : E.carrier, Projective X := projective_of_projective_tensorUnit hu
  have := isFiniteAbelian k (K ⊗[k] K)
  refine IsFiniteAbelian.isSemisimple_of_forall_projective k _ fun X => ?_
  exact (e.symm.map_projective_iff X).1 (hall _)

open CommModules FiniteModules in
/-- For every finite inseparable field extension `K` of `k`, the finite tensor category of
vector spaces over `K` has no Deligne tensor square among finite tensor categories. -/
theorem isEmpty_product_commAlg_of_not_isSeparable (k K : Type w) [Field k] [Field K]
    [Algebra k K] [Module.Finite k K] (hK : ¬ Algebra.IsSeparable k K)
    (E : FinTensorCat.{w, w, w + 1} k) :
    IsEmpty (FinTensorCat.Product (commAlg k K) (commAlg k K) E) :=
  have : IsNoetherianRing (K ⊗[k] K) := IsNoetherianRing.of_finite k (K ⊗[k] K)
  isEmpty_product_commAlg_of_not_isSemisimple k K
    (fun h => not_isSemisimpleRing_tensorProduct k K hK (isSemisimple_iff_isSemisimpleRing.1 h)) E

open CommModules FiniteModules in
/-- Over a field that is not perfect two semisimple finite tensor categories can be without a
Deligne tensor product in finite tensor categories: no finite tensor category receives a
universal monoidal functor from their product. -/
theorem exists_isEmpty_product_of_not_perfectField (k : Type w) [Field k]
    (hk : ¬ PerfectField k) :
    ∃ C D : FinTensorCat.{w, w, w + 1} k, IsSemisimple C.carrier ∧ IsSemisimple D.carrier ∧
      ∀ E : FinTensorCat.{w, w, w + 1} k, IsEmpty (FinTensorCat.Product C D E) := by
  obtain ⟨K, _, _, _, hK, hns⟩ := exists_isSemisimple_not_isSemisimple_tensorProduct k hk
  exact ⟨commAlg k K, commAlg k K, hK, hK,
    isEmpty_product_commAlg_of_not_isSemisimple k K hns⟩

/-- For every prime `p` there is a field of characteristic `p` over which some pair of
semisimple finite tensor categories has no Deligne tensor product. -/
theorem exists_not_perfectField_isEmpty_product (p : ℕ) [Fact p.Prime] :
    ∃ (k : Type) (_ : Field k), CharP k p ∧ ¬ PerfectField k ∧
      ∃ C D : FinTensorCat.{0, 0, 1} k,
        ∀ E : FinTensorCat.{0, 0, 1} k, IsEmpty (FinTensorCat.Product C D E) := by
  have hk := RatFunc.not_perfectField_zmod p
  obtain ⟨C, D, -, -, h⟩ := exists_isEmpty_product_of_not_perfectField _ hk
  exact ⟨RatFunc (ZMod p), inferInstance,
    charP_of_injective_algebraMap (algebraMap (ZMod p) (RatFunc (ZMod p))).injective p, hk,
    C, D, h⟩

end TensorCat
