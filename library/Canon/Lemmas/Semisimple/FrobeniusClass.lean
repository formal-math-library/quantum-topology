import Canon.Lemmas.Semisimple.SchurClass
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Retract
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Counting morphisms in a monoidal class of semisimple objects

In a linear monoidal category, tensoring with an invertible object does not change the dimension
of a space of morphisms (`CategoryTheory.finrank_tensorLeft_hom`,
`CategoryTheory.finrank_tensorRight_hom`).

A *Frobenius class* (`CategoryTheory.ObjectProperty.IsFrobeniusClass`) is a Schur class of
objects of a linear monoidal category which contains the unit object, is closed under tensor
products and retracts, and has a generator `G` satisfying Frobenius reciprocity on both sides.
In such a class the multiplicities of a tensor product with `G` are computed by a matrix
(`CategoryTheory.ObjectProperty.HasMultiplicity.tensorRight`,
`CategoryTheory.ObjectProperty.HasMultiplicity.tensorLeft`).
-/

open CategoryTheory Limits Module MonoidalCategory

universe v u

namespace CategoryTheory

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-! ### Tensoring with an invertible object -/

section Invertible

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Tensoring on the left with an invertible object `S` does not change the dimension of a
space of morphisms: the functor `S ⊗ -` is an equivalence of categories, with inverse
`S' ⊗ -`, and it is linear. -/
theorem finrank_tensorLeft_hom {S S' : C} (e : S' ⊗ S ≅ 𝟙_ C) (e' : S ⊗ S' ≅ 𝟙_ C) (A B : C) :
    finrank k (S ⊗ A ⟶ S ⊗ B) = finrank k (A ⟶ B) := by
  let E : C ≌ C := Equivalence.mk (tensorLeft S) (tensorLeft S')
    ((leftUnitorNatIso C).symm ≪≫ (curriedTensor C).mapIso e.symm ≪≫ tensorLeftTensor S' S)
    ((tensorLeftTensor S S').symm ≪≫ (curriedTensor C).mapIso e' ≪≫ leftUnitorNatIso C)
  have hE : (tensorLeft S).IsEquivalence := E.isEquivalence_functor
  exact (LinearEquiv.ofBijective ((tensorLeft S).mapLinearMap k)
    ⟨(tensorLeft S).map_injective, (tensorLeft S).map_surjective⟩).finrank_eq.symm

/-- Tensoring on the right with an invertible object `S` does not change the dimension of a
space of morphisms: the functor `- ⊗ S` is an equivalence of categories, with inverse
`- ⊗ S'`, and it is linear. -/
theorem finrank_tensorRight_hom {S S' : C} (e : S ⊗ S' ≅ 𝟙_ C) (e' : S' ⊗ S ≅ 𝟙_ C) (A B : C) :
    finrank k (A ⊗ S ⟶ B ⊗ S) = finrank k (A ⟶ B) := by
  let E : C ≌ C := Equivalence.mk (tensorRight S) (tensorRight S')
    ((rightUnitorNatIso C).symm ≪≫ (tensoringRight C).mapIso e.symm ≪≫ tensorRightTensor S S')
    ((tensorRightTensor S' S).symm ≪≫ (tensoringRight C).mapIso e' ≪≫ rightUnitorNatIso C)
  have hE : (tensorRight S).IsEquivalence := E.isEquivalence_functor
  exact (LinearEquiv.ofBijective ((tensorRight S).mapLinearMap k)
    ⟨(tensorRight S).map_injective, (tensorRight S).map_surjective⟩).finrank_eq.symm

end Invertible

/-! ### Frobenius classes -/

variable [HasBinaryBiproducts C]

variable (k) in
/-- A *Frobenius class* with generator `G`: a Schur class `K` of objects of a `k`-linear
monoidal category that contains the unit object, whose endomorphisms are the scalars, is closed
under tensor products and retracts, and contains `G`, where `G` is its own dual on both sides
as far as dimensions of spaces of morphisms go (Frobenius reciprocity). -/
structure ObjectProperty.IsFrobeniusClass (K : ObjectProperty C) (G : C) : Prop
    extends K.IsSchurClass k where
  /-- The class contains the unit object. -/
  prop_unit : K (𝟙_ C)
  /-- The class is closed under tensor products. -/
  prop_tensor : ∀ {A B : C}, K A → K B → K (A ⊗ B)
  /-- The class is closed under retracts. -/
  prop_of_retract : ∀ {A B : C}, Retract A B → K B → K A
  /-- The class contains the generator. -/
  prop_gen : K G
  /-- Frobenius reciprocity on the right. -/
  finrank_tensorRight : ∀ {A B : C}, K A → K B →
    finrank k (A ⊗ G ⟶ B) = finrank k (A ⟶ B ⊗ G)
  /-- Frobenius reciprocity on the left. -/
  finrank_tensorLeft : ∀ {A B : C}, K A → K B →
    finrank k (G ⊗ A ⟶ B) = finrank k (A ⟶ G ⊗ B)
  /-- The endomorphisms of the unit object are the scalars. -/
  finrank_end_unit : finrank k (𝟙_ C ⟶ 𝟙_ C) = 1

namespace ObjectProperty.HasMultiplicity

variable {K : ObjectProperty C} {G : C} (hK : K.IsFrobeniusClass k G) {ι : Type*} [Fintype ι]
  {T : ι → C}

include hK

/-- If `T a ⊗ G` is the direct sum of `Q b a` copies of `T b` for every `a`, and `Z` is the
direct sum of `n a` copies of `T a`, then `Z ⊗ G` is the direct sum of `(Q.mulVec n) b` copies
of `T b`. -/
theorem tensorRight (hT : ∀ a, K (T a)) (Q : Matrix ι ι ℕ)
    (hQ : ∀ a, K.HasMultiplicity k T (fun b => Q b a) (T a ⊗ G)) {n : ι → ℕ} {Z : C}
    (h : K.HasMultiplicity k T n Z) : K.HasMultiplicity k T (Q.mulVec n) (Z ⊗ G) := by
  refine ⟨hK.prop_tensor h.1 hK.prop_gen, fun W hW => ?_⟩
  have hWG : K (W ⊗ G) := hK.prop_tensor hW hK.prop_gen
  rw [hK.finrank_tensorRight h.1 hW, h.2 _ hWG]
  have h1 : ∀ a, finrank k (T a ⟶ W ⊗ G) = ∑ b, Q b a * finrank k (T b ⟶ W) := fun a => by
    rw [← hK.finrank_tensorRight (hT a) hW, (hQ a).2 W hW]
  simp only [h1, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

/-- If `G ⊗ T a` is the direct sum of `Q b a` copies of `T b` for every `a`, and `Z` is the
direct sum of `n a` copies of `T a`, then `G ⊗ Z` is the direct sum of `(Q.mulVec n) b` copies
of `T b`. -/
theorem tensorLeft (hT : ∀ a, K (T a)) (Q : Matrix ι ι ℕ)
    (hQ : ∀ a, K.HasMultiplicity k T (fun b => Q b a) (G ⊗ T a)) {n : ι → ℕ} {Z : C}
    (h : K.HasMultiplicity k T n Z) : K.HasMultiplicity k T (Q.mulVec n) (G ⊗ Z) := by
  refine ⟨hK.prop_tensor hK.prop_gen h.1, fun W hW => ?_⟩
  have hGW : K (G ⊗ W) := hK.prop_tensor hK.prop_gen hW
  rw [hK.finrank_tensorLeft h.1 hW, h.2 _ hGW]
  have h1 : ∀ a, finrank k (T a ⟶ G ⊗ W) = ∑ b, Q b a * finrank k (T b ⟶ W) := fun a => by
    rw [← hK.finrank_tensorLeft (hT a) hW, (hQ a).2 W hW]
  simp only [h1, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

end ObjectProperty.HasMultiplicity

end CategoryTheory
