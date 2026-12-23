/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.TensorCat.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Scalars on the simple objects of a semisimple category

Scalars on the simple objects of a semisimple category that agree on isomorphic ones are those of an
endomorphism of the identity functor.  In a monoidal category it is monoidal when the scalars
multiply as the simple objects do.

## Main results

* `SatakeTheory.exists_endId`: the endomorphism.
* `SatakeTheory.exists_isMonoidal_endId`: it is monoidal.
-/

open CategoryTheory MonoidalCategory Limits

namespace SatakeTheory

section Preadditive

variable {C : Type*} [Category* C] [Preadditive C] [TensorCat.IsSemisimple C]

/-- In a semisimple category the identity is a sum of maps through simple objects. -/
theorem exists_simple_sum (M : C) :
    ∃ (n : ℕ) (S : Fin n → C) (i : ∀ l, S l ⟶ M) (p : ∀ l, M ⟶ S l),
      (∀ l, Simple (S l)) ∧ ∑ l, p l ≫ i l = 𝟙 M := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := TensorCat.IsSemisimple.isSemisimpleObject M
  refine ⟨n, S, fun l => b.ι l ≫ e.inv, fun l => e.hom ≫ b.π l, hS, ?_⟩
  have h : ∑ l, (e.hom ≫ b.π l) ≫ b.ι l ≫ e.inv = e.hom ≫ (∑ l, b.π l ≫ b.ι l) ≫ e.inv := by
    simp [Preadditive.comp_sum, Preadditive.sum_comp]
  rw [h, IsBilimit.total hb, Category.id_comp, e.hom_inv_id]

/-- Maps out of an object of a semisimple category are determined on simple objects. -/
theorem hom_ext_simple {M N : C} {f g : M ⟶ N}
    (h : ∀ (S : C) [Simple S] (s : S ⟶ M), s ≫ f = s ≫ g) : f = g := by
  obtain ⟨n, S, i, p, hS, hip⟩ := exists_simple_sum M
  rw [← Category.id_comp f, ← Category.id_comp g, ← hip, Preadditive.sum_comp,
    Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun l _ => by
    have := hS l
    rw [Category.assoc, Category.assoc, h]

/-- A nonzero object of a semisimple category has a nonzero map from a simple object. -/
theorem exists_simple_hom_ne_zero {M : C} (hM : ¬ IsZero M) :
    ∃ (S : C) (_ : Simple S) (s : S ⟶ M), s ≠ 0 := by
  by_contra! h
  refine hM ((IsZero.iff_id_eq_zero M).2 (hom_ext_simple fun S hS s => ?_))
  rw [h S hS s, zero_comp, zero_comp]

variable {k : Type*} [Field k] [Linear k C] [HasKernels C]

/-- Scalars on the simple objects of a semisimple category, equal on isomorphic ones, are those of
an endomorphism of the identity functor. -/
theorem exists_endId (c : C → k)
    (hc : ∀ (S T : C) [Simple S] [Simple T], Nonempty (S ≅ T) → c S = c T) :
    ∃ η : 𝟭 C ⟶ 𝟭 C, ∀ (S : C) [Simple S], η.app S = c S • 𝟙 S := by
  have key : ∀ M : C, ∃ f : M ⟶ M, ∀ (S : C) [Simple S] (s : S ⟶ M), s ≫ f = c S • s := fun M => by
    obtain ⟨n, S, i, p, hS, hip⟩ := exists_simple_sum M
    refine ⟨∑ l, c (S l) • p l ≫ i l, fun T _ s => ?_⟩
    rw [← Category.comp_id (c T • s), ← hip, Preadditive.comp_sum, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have := hS l
    rw [Linear.comp_smul, Linear.smul_comp, ← Category.assoc]
    rcases eq_or_ne (s ≫ p l) 0 with h | h
    · rw [h, zero_comp, smul_zero, smul_zero]
    · have := isIso_of_hom_simple h
      rw [hc _ _ ⟨asIso (s ≫ p l)⟩]
  choose f hf using key
  refine ⟨⟨f, fun M N g => hom_ext_simple fun S _ s => ?_⟩, fun S _ => ?_⟩
  · have h₁ : (s ≫ g) ≫ f N = c S • s ≫ g := hf N S _
    have h₂ : s ≫ f M = c S • s := hf M S s
    calc s ≫ g ≫ f N = c S • s ≫ g := (Category.assoc _ _ _).symm.trans h₁
      _ = s ≫ f M ≫ g := by rw [← Linear.smul_comp, ← h₂, Category.assoc]
  · exact (Category.id_comp _).symm.trans (hf S S (𝟙 S))

end Preadditive

section Monoidal

variable {k C : Type*} [Field k] [Category* C] [Preadditive C] [Linear k C] [HasKernels C]
  [TensorCat.IsSemisimple C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [Simple (𝟙_ C)]

omit [HasKernels C] [Linear k C] [MonoidalLinear k C] [Simple (𝟙_ C)] in
/-- Maps out of a tensor product in a semisimple category are determined on simple objects. -/
theorem tensor_hom_ext_simple {M N P : C} {f g : M ⊗ N ⟶ P}
    (h : ∀ (S T : C) [Simple S] [Simple T] (s : S ⟶ M) (t : T ⟶ N),
      (s ⊗ₘ t) ≫ f = (s ⊗ₘ t) ≫ g) : f = g := by
  obtain ⟨m, S, i, p, hS, hip⟩ := exists_simple_sum M
  obtain ⟨n, T, j, q, hT, hjq⟩ := exists_simple_sum N
  have e : ∀ x : M ⊗ N ⟶ P, x = ∑ l, ∑ l', (p l ⊗ₘ q l') ≫ (i l ⊗ₘ j l') ≫ x := fun x => by
    conv_lhs => rw [← Category.id_comp x, ← id_tensorHom_id, ← hip, ← hjq, sum_tensor,
      Preadditive.sum_comp]
    simp only [tensor_sum, Preadditive.sum_comp, ← tensorHom_comp_tensorHom, Category.assoc]
  rw [e f, e g]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => by
    have := hS l
    have := hT l'
    rw [h]

/-- **Multiplicative scalars** on the simple objects of a semisimple monoidal category are those of
a monoidal endomorphism of the identity functor. -/
theorem exists_isMonoidal_endId (c : C → k) (hc₀ : ∀ (S : C) [Simple S], c S ≠ 0)
    (hc : ∀ (S T U : C) [Simple S] [Simple T] [Simple U] (f : S ⟶ T ⊗ U), f ≠ 0 → c S = c T * c U) :
    ∃ η : 𝟭 C ⟶ 𝟭 C, NatTrans.IsMonoidal η ∧ ∀ (S : C) [Simple S], η.app S = c S • 𝟙 S := by
  have h1 : c (𝟙_ C) = 1 := by
    have h := hc (𝟙_ C) (𝟙_ C) (𝟙_ C) (λ_ (𝟙_ C)).inv fun h => id_nonzero (𝟙_ C) (by
      rw [← (λ_ (𝟙_ C)).inv_hom_id, h, zero_comp])
    exact mul_left_cancel₀ (hc₀ (𝟙_ C)) (by rw [← h, mul_one])
  obtain ⟨η, hη⟩ := exists_endId c fun S T _ _ ⟨e⟩ => by
    rw [hc S T (𝟙_ C) (e.hom ≫ (ρ_ T).inv) fun h => id_nonzero S (by
      rw [← e.hom_inv_id, ← cancel_mono (e.hom ≫ (ρ_ T).inv), h, comp_zero, comp_zero]), h1,
      mul_one]
  have hn : ∀ {M N : C} (f : M ⟶ N), f ≫ η.app N = η.app M ≫ f := fun f => η.naturality f
  have hST : ∀ (S T : C) [Simple S] [Simple T], η.app (S ⊗ T) = (c S * c T) • 𝟙 (S ⊗ T) :=
    fun S T _ _ => hom_ext_simple fun U _ u => by
      rw [Linear.comp_smul]
      refine (hn u).trans ?_
      rw [hη U, Linear.smul_comp]
      rcases eq_or_ne u 0 with rfl | hu
      · simp
      · rw [hc U S T u hu]
        simp
  refine ⟨η, ⟨?_, fun M N => ?_⟩, fun S _ => hη S⟩
  · simp [hη, h1]
  · simp only [Functor.LaxMonoidal.id_μ, Category.id_comp, Category.comp_id]
    refine tensor_hom_ext_simple fun S T _ _ s t => ?_
    have hs : ∀ {S M : C} [Simple S] (s : S ⟶ M), s ≫ η.app M = c S • s := fun {S M} _ s => by
      rw [hn, hη, Linear.smul_comp]
      exact congrArg (c S • ·) (Category.id_comp s)
    refine (hn _).trans ?_
    rw [hST, Linear.smul_comp]
    refine Eq.trans ?_ (tensorHom_comp_tensorHom _ _ _ _).symm
    refine Eq.trans ?_ (congrArg₂ (· ⊗ₘ ·) (hs s).symm (hs t).symm)
    simp [MonoidalCategory.tensorHom_def, smul_smul, mul_comm]

end Monoidal

end SatakeTheory
