/-
Compact objects of categories of modules: examples for the ∞-operad of locally finitely
presentable linear categories.
-/
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.TensorProduct.Finite
import Canon.Lemmas.PrTensor.ModuleCompact

/-!
# Compact modules

* `PrTensor.not_isFinitelyPresentable_finsupp_nat`: a free module of countably infinite rank
  over a nonzero commutative ring is not a finitely presentable object.
* `PrTensor.isFinitelyPresentable_tensorObj`: over a field, the tensor product of two finitely
  presentable objects of the category of vector spaces is finitely presentable.
* `PrTensor.not_isFinitelyPresentable_tensorObj_finsupp_nat`: the tensor product of the free
  module of countably infinite rank with the ring is not finitely presentable.
-/

universe w

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace PrTensor

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- A free module of countably infinite rank over a nonzero commutative ring is not a finitely
presentable object of the category of modules: it is not finitely generated. -/
theorem not_isFinitelyPresentable_finsupp_nat (k : Type w) [CommRing k] [Nontrivial k] :
    ¬ IsFinitelyPresentable.{w} (ModuleCat.of k (ℕ →₀ k)) := by
  intro h
  have hfin : Module.Finite k (ℕ →₀ k) :=
    PrTensorLemmas.moduleFinite_of_isFinitelyPresentable (ModuleCat.of k (ℕ →₀ k)) h
  rcases Module.finite_finsupp_self_iff.1 hfin with h' | h'
  · exact not_subsingleton k h'
  · exact not_finite ℕ

/-- Over a field, the tensor product of two finitely presentable objects of the category of
vector spaces is finitely presentable: the finitely presentable objects are the vector spaces
of finite dimension. -/
theorem isFinitelyPresentable_tensorObj {K : Type w} [Field K] (V W : ModuleCat.{w} K)
    (hV : IsFinitelyPresentable.{w} V) (hW : IsFinitelyPresentable.{w} W) :
    IsFinitelyPresentable.{w} (V ⊗ W) := by
  have := (PrTensorLemmas.isFinitelyPresentable_iff_finite V).1 hV
  have := (PrTensorLemmas.isFinitelyPresentable_iff_finite W).1 hW
  exact (PrTensorLemmas.isFinitelyPresentable_iff_finite (V ⊗ W)).2
    (inferInstanceAs (Module.Finite K (TensorProduct K V W)))

/-- Over a nonzero commutative ring, the tensor product of the free module of countably
infinite rank with the ring is not a finitely presentable object: it is isomorphic to the free
module. -/
theorem not_isFinitelyPresentable_tensorObj_finsupp_nat (k : Type w) [CommRing k]
    [Nontrivial k] :
    ¬ IsFinitelyPresentable.{w} (ModuleCat.of k (ℕ →₀ k) ⊗ ModuleCat.of k k) := by
  intro h
  have h' : IsFinitelyPresentable.{w} (ModuleCat.of k (ℕ →₀ k)) :=
    isCardinalPresentable_of_iso ((ρ_ (ModuleCat.of k (ℕ →₀ k))).trans (Iso.refl _)) _
  exact not_isFinitelyPresentable_finsupp_nat k h'

end PrTensor
