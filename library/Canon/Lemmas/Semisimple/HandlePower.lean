import Canon.Lemmas.Semisimple.TensorClass
import Canon.BraidRep.Basic

/-!
# Morphisms into tensor powers of a direct sum

Let `C` be a monoidal linear category over a field `k`.  This file computes, without any
class of semisimple categories, spaces of morphisms `A ⟶ (⨁ f) ⊗ (⨁ f) ⊗ ⋯` into the tensor
powers `BraidRep.tensorPow (⨁ f) g` of a finite direct sum.

## Main results

* `CategoryTheory.Semisimple.tensorPowAddIso`: `X^{⊗(m + n)} ≅ X^{⊗m} ⊗ X^{⊗n}`;
  `tensorPowSuccIso`: `X ⊗ X^{⊗n} ≅ X^{⊗n} ⊗ X`.
* `CategoryTheory.Semisimple.finrank_hom_biproduct_tensor_eq_sum`:
  `dim (A ⟶ (⨁ f) ⊗ P) = ∑ i, dim (A ⟶ f i ⊗ P)`.
* `CategoryTheory.Semisimple.finrank_hom_tensorPow_one`: `dim (A ⟶ (⨁ f)^{⊗1}) = ∑ i, dim (A ⟶ f i)`,
  and `finrank_unit_hom_tensorPow_one_of_exactPairing`: for `f i = V i ⊗ W i` with `W i` dual to
  `V i` and `A` the unit object this is `∑ i, dim (V i ⟶ V i)`.
* `CategoryTheory.Semisimple.finrank_hom_tensorPow_of_iso_unit`: if every `f i` is isomorphic
  to the unit object, then `dim (A ⟶ (⨁ f)^{⊗g}) = n ^ g * dim (A ⟶ 𝟙)` for `n` the number of
  summands.
-/

open CategoryTheory CategoryTheory.Limits Module MonoidalCategory

universe w v u

namespace CategoryTheory.Semisimple

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The isomorphism `X ⊗ X^{⊗n} ≅ X^{⊗n} ⊗ X`: the tensor power with one more factor on the
left is the tensor power with one more factor on the right. -/
def tensorPowSuccIso (X : C) :
    (n : ℕ) → (BraidRep.tensorPow X (n + 1) ≅ BraidRep.tensorPow X n ⊗ X)
  | 0 => ρ_ X ≪≫ (λ_ X).symm
  | n + 1 => whiskerLeftIso X (tensorPowSuccIso X n) ≪≫ (α_ X (BraidRep.tensorPow X n) X).symm

/-- The isomorphism `X^{⊗(m + n)} ≅ X^{⊗m} ⊗ X^{⊗n}`. -/
def tensorPowAddIso (X : C) (m : ℕ) :
    (n : ℕ) → (BraidRep.tensorPow X (m + n) ≅ BraidRep.tensorPow X m ⊗ BraidRep.tensorPow X n)
  | 0 => (ρ_ (BraidRep.tensorPow X m)).symm
  | n + 1 => whiskerLeftIso X (tensorPowAddIso X m n) ≪≫
      (α_ X (BraidRep.tensorPow X m) (BraidRep.tensorPow X n)).symm ≪≫
      whiskerRightIso (tensorPowSuccIso X m) (BraidRep.tensorPow X n) ≪≫
      α_ (BraidRep.tensorPow X m) X (BraidRep.tensorPow X n)

end Monoidal

section Linear

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
variable [MonoidalCategory C] [MonoidalPreadditive C]

omit [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] in
/-- The identity of a finite direct sum is the sum of the projections followed by the
inclusions, for an index type in any universe. -/
theorem sum_biproduct_π_comp_ι {ι : Type w} [Fintype ι] (f : ι → C) [HasBiproduct f] :
    ∑ j, biproduct.π f j ≫ biproduct.ι f j = 𝟙 (⨁ f) := by
  classical
  refine biproduct.hom_ext _ _ fun i => ?_
  rw [Preadditive.sum_comp, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [biproduct.ι_π_ne f hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Morphisms into `(⨁ f) ⊗ P` are the families of morphisms into the `f i ⊗ P`. -/
noncomputable def homBiproductTensorLinearEquiv {ι : Type w} [Fintype ι] (f : ι → C)
    [HasBiproduct f] (A P : C) : (A ⟶ (⨁ f) ⊗ P) ≃ₗ[k] (∀ i, A ⟶ f i ⊗ P) where
  toFun g i := g ≫ biproduct.π f i ▷ P
  invFun h := ∑ i, h i ≫ biproduct.ι f i ▷ P
  map_add' g g' := by
    funext i
    simp
  map_smul' r g := by
    funext i
    simp
  left_inv g := by
    simp only [Category.assoc, ← comp_whiskerRight]
    rw [← Preadditive.comp_sum, ← sum_whiskerRight, sum_biproduct_π_comp_ι,
      id_whiskerRight, Category.comp_id]
  right_inv h := by
    classical
    funext i
    simp only [Preadditive.sum_comp, Category.assoc, ← comp_whiskerRight, biproduct.ι_π]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi

/-- The dimension of the space of morphisms into `(⨁ f) ⊗ P` is the sum of the dimensions of
the spaces of morphisms into the `f i ⊗ P`. -/
theorem finrank_hom_biproduct_tensor_eq_sum {ι : Type w} [Fintype ι] (f : ι → C)
    [HasBiproduct f] (A P : C) [∀ i, Module.Finite k (A ⟶ f i ⊗ P)] :
    finrank k (A ⟶ (⨁ f) ⊗ P) = ∑ i, finrank k (A ⟶ f i ⊗ P) := by
  rw [(homBiproductTensorLinearEquiv (k := k) f A P).finrank_eq, finrank_pi_fintype]

end Linear

section Power

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
variable [MonoidalCategory C] [MonoidalPreadditive C]

variable {ι : Type w} [Fintype ι] (f : ι → C) [HasBiproduct f]

/-- The dimension of the space of morphisms into the tensor power `(⨁ f)^{⊗(g + 1)}` is the sum
of the dimensions of the spaces of morphisms into the `f i ⊗ (⨁ f)^{⊗g}`. -/
theorem finrank_hom_tensorPow_succ (A : C) (g : ℕ)
    [∀ i, Module.Finite k (A ⟶ f i ⊗ BraidRep.tensorPow (⨁ f) g)] :
    finrank k (A ⟶ BraidRep.tensorPow (⨁ f) (g + 1)) =
      ∑ i, finrank k (A ⟶ f i ⊗ BraidRep.tensorPow (⨁ f) g) :=
  finrank_hom_biproduct_tensor_eq_sum f A (BraidRep.tensorPow (⨁ f) g)

omit [MonoidalPreadditive C] in
/-- The dimension of the space of morphisms into the first tensor power `(⨁ f)^{⊗1}` is the sum
of the dimensions of the spaces of morphisms into the summands `f i`. -/
theorem finrank_hom_tensorPow_one (A : C) [∀ i, Module.Finite k (A ⟶ f i)] :
    finrank k (A ⟶ BraidRep.tensorPow (⨁ f) 1) = ∑ i, finrank k (A ⟶ f i) := by
  rw [← finrank_hom_biproduct_eq_sum]
  exact (Linear.homCongr k (Iso.refl A) (ρ_ (⨁ f))).finrank_eq

/-- **The pointed case.** If every summand `f i` is isomorphic to the unit object, then the
dimension of the space of morphisms `A ⟶ (⨁ f)^{⊗g}` is `n ^ g` times the dimension of
`A ⟶ 𝟙`, where `n` is the number of summands. -/
theorem finrank_hom_tensorPow_of_iso_unit (hf : ∀ i, Nonempty (f i ≅ 𝟙_ C)) (A : C)
    [Module.Finite k (A ⟶ 𝟙_ C)] (g : ℕ) :
    finrank k (A ⟶ BraidRep.tensorPow (⨁ f) g) = Fintype.card ι ^ g * finrank k (A ⟶ 𝟙_ C) := by
  suffices h : Module.Finite k (A ⟶ BraidRep.tensorPow (⨁ f) g) ∧
      finrank k (A ⟶ BraidRep.tensorPow (⨁ f) g) =
        Fintype.card ι ^ g * finrank k (A ⟶ 𝟙_ C) from h.2
  induction g with
  | zero => exact ⟨inferInstanceAs (Module.Finite k (A ⟶ 𝟙_ C)), by rw [pow_zero, one_mul]; rfl⟩
  | succ g ih =>
    obtain ⟨hfin, hrank⟩ := ih
    let e : ∀ i, (A ⟶ f i ⊗ BraidRep.tensorPow (⨁ f) g) ≃ₗ[k]
        (A ⟶ BraidRep.tensorPow (⨁ f) g) := fun i =>
      Linear.homCongr k (Iso.refl A)
        (whiskerRightIso (hf i).some (BraidRep.tensorPow (⨁ f) g) ≪≫ λ_ _)
    have hfin' : ∀ i, Module.Finite k (A ⟶ f i ⊗ BraidRep.tensorPow (⨁ f) g) := fun i =>
      Module.Finite.equiv (e i).symm
    refine ⟨Module.Finite.equiv
      (homBiproductTensorLinearEquiv (k := k) f A (BraidRep.tensorPow (⨁ f) g)).symm, ?_⟩
    rw [finrank_hom_tensorPow_succ, Finset.sum_congr rfl fun i _ => (e i).finrank_eq,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, hrank, pow_succ]
    ring

end Power

section Genus

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
variable {I : Type w} [Fintype I] (V W : I → C) [∀ i, ExactPairing (V i) (W i)]
variable [HasBiproduct fun i => V i ⊗ W i]

/-- **Genus one.** For duals `W i` of the objects `V i`, the dimension of the space of morphisms
from the unit object to the first tensor power of `⨁ V i ⊗ W i` is the sum of the dimensions of
the endomorphism spaces of the `V i`. -/
theorem finrank_unit_hom_tensorPow_one_of_exactPairing [∀ i, Module.Finite k (V i ⟶ V i)] :
    finrank k (𝟙_ C ⟶ BraidRep.tensorPow (⨁ fun i => V i ⊗ W i) 1) =
      ∑ i, finrank k (V i ⟶ V i) := by
  have hfin : ∀ i, Module.Finite k (𝟙_ C ⟶ V i ⊗ W i) := fun i =>
    Module.Finite.equiv ((Linear.homCongr k (λ_ (V i)) (Iso.refl (V i))).symm.trans
      (tensorRightHomLinearEquiv (k := k) (𝟙_ C) (V i) (W i) (V i)))
  rw [finrank_hom_tensorPow_one]
  exact Finset.sum_congr rfl fun i _ => finrank_unit_hom_tensor (V i) (W i)

/-- Genus one for objects with scalar endomorphisms: for duals `W i` of objects `V i` whose
endomorphism spaces have dimension one, the dimension of the space of morphisms from the unit
object to the first tensor power of `⨁ V i ⊗ W i` is the number of the `V i`. -/
theorem finrank_unit_hom_tensorPow_one_of_finrank_end_eq_one
    (hV : ∀ i, finrank k (V i ⟶ V i) = 1) :
    finrank k (𝟙_ C ⟶ BraidRep.tensorPow (⨁ fun i => V i ⊗ W i) 1) = Fintype.card I := by
  have hfin : ∀ i, Module.Finite k (V i ⟶ V i) := fun i =>
    Module.finite_of_finrank_eq_succ (hV i)
  rw [finrank_unit_hom_tensorPow_one_of_exactPairing, Finset.sum_congr rfl fun i _ => hV i,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]

end Genus

end CategoryTheory.Semisimple
