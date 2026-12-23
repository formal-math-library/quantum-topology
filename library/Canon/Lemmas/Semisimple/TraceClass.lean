/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Semisimple.SchurClass
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Retract
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# A class of objects with a non-degenerate trace is a Schur class

In a linear category with binary direct sums and split idempotents, let `K` be a class of
objects closed under isomorphisms, binary direct sums and retracts, with finite-dimensional
spaces of morphisms, and let `tr` be a family of linear forms on the endomorphisms for which the
pairing `(f, g) ↦ tr (f ≫ g)` of `A ⟶ B` with `B ⟶ A` is non-degenerate on the left.  Then `K`
is a Schur class (`CategoryTheory.ObjectProperty.IsSchurClass`): the pairing compares the
dimensions of `A ⟶ B` and `B ⟶ A`, and a non-zero morphism out of an object with scalar
endomorphisms has a left inverse up to a scalar, so the object splits off.

## Main statements

* `CategoryTheory.finrank_hom_le_of_trace`: a pairing by composition that no non-zero morphism
  `A ⟶ B` annihilates bounds the dimension of `A ⟶ B` by that of `B ⟶ A`.
* `CategoryTheory.exists_iso_biprod_of_retract`: a retract is a direct summand, with a
  complement which is a retract.
* `CategoryTheory.ObjectProperty.isSchurClass_of_trace`: the criterion.
-/

open CategoryTheory Limits Module

universe v u

namespace CategoryTheory

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- If composition followed by a linear form `tr` on the endomorphisms of `A` is a pairing of
`A ⟶ B` and `B ⟶ A` which no non-zero morphism `A ⟶ B` annihilates, then `A ⟶ B` has at most
the dimension of `B ⟶ A`. -/
theorem finrank_hom_le_of_trace {A B : C} [Module.Finite k (B ⟶ A)]
    (tr : (A ⟶ A) →ₗ[k] k) (hnd : ∀ f : A ⟶ B, f ≠ 0 → ∃ g : B ⟶ A, tr (f ≫ g) ≠ 0) :
    finrank k (A ⟶ B) ≤ finrank k (B ⟶ A) := by
  let φ : (A ⟶ B) →ₗ[k] Module.Dual k (B ⟶ A) := (Linear.comp (S := k) A B A).compr₂ tr
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    by_contra hne
    obtain ⟨g, hg⟩ := hnd f hne
    exact hg (congrArg (fun ψ : Module.Dual k (B ⟶ A) => ψ g) hf)
  calc finrank k (A ⟶ B) ≤ finrank k (Module.Dual k (B ⟶ A)) :=
        LinearMap.finrank_le_finrank_of_injective hφ
    _ = finrank k (B ⟶ A) := Subspace.dual_finrank_eq

variable [HasBinaryBiproducts C] [IsIdempotentComplete C]

omit [Linear k C] in
/-- A retract `T` of `Z` by `f : T ⟶ Z` and `g : Z ⟶ T` is a direct summand: the complementary
idempotent `𝟙 - g ≫ f` splits, and `Z` is the direct sum of `T` and of the object `Z'` that
splits it, which is a retract of `Z`. -/
theorem exists_iso_biprod_of_retract {T Z : C} (f : T ⟶ Z) (g : Z ⟶ T) (hfg : f ≫ g = 𝟙 T) :
    ∃ (Z' : C) (_ : Retract Z' Z), Nonempty (Z ≅ T ⊞ Z') := by
  have hidem : (𝟙 Z - g ≫ f) ≫ (𝟙 Z - g ≫ f) = 𝟙 Z - g ≫ f := by
    have h1 : (g ≫ f) ≫ g ≫ f = g ≫ f := by
      rw [Category.assoc, ← Category.assoc f g f, hfg, Category.id_comp]
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id,
      h1, sub_self, sub_zero]
  obtain ⟨Z', i, p, hip, hpi⟩ := IsIdempotentComplete.idempotents_split Z _ hidem
  have hfp : f ≫ p = 0 := by
    have h1 : f ≫ p = f ≫ (p ≫ i) ≫ p := by
      rw [Category.assoc, hip, Category.comp_id]
    rw [h1, hpi, Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp,
      Category.assoc, ← Category.assoc f g, hfg, Category.id_comp, sub_self]
  have hig : i ≫ g = 0 := by
    have h1 : i ≫ g = i ≫ (p ≫ i) ≫ g := by
      rw [← Category.assoc i, ← Category.assoc, hip, Category.id_comp]
    rw [h1, hpi, Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp,
      Category.assoc, hfg, Category.comp_id, sub_self]
  refine ⟨Z', ⟨i, p, hip⟩, ⟨⟨biprod.lift g p, biprod.desc f i, ?_, ?_⟩⟩⟩
  · rw [biprod.lift_desc, hpi]
    abel
  · apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp [hfg, hfp, hig, hip]

/-- A class of objects of a linear category with binary direct sums and split idempotents that
is closed under isomorphisms, binary direct sums and retracts, has finite-dimensional spaces of
morphisms and a family of linear forms on its endomorphisms that is non-degenerate (`f ≠ 0` has
a `g` with `tr (f ≫ g) ≠ 0`) is a Schur class. -/
theorem ObjectProperty.isSchurClass_of_trace (K : ObjectProperty C)
    (hiso : ∀ {A B : C}, (A ≅ B) → K A → K B) (hbiprod : ∀ {A B : C}, K A → K B → K (A ⊞ B))
    (hretract : ∀ {A B : C}, Retract A B → K B → K A)
    (hfin : ∀ {A B : C}, K A → K B → Module.Finite k (A ⟶ B))
    (tr : ∀ A : C, (A ⟶ A) →ₗ[k] k)
    (hnd : ∀ {A B : C}, K A → K B → ∀ f : A ⟶ B, f ≠ 0 → ∃ g : B ⟶ A, tr A (f ≫ g) ≠ 0) :
    K.IsSchurClass k := by
  refine ⟨hiso, hbiprod, hfin, fun {A B} hA hB => ?_, fun {T Z} hT hZ h1 hne => ?_⟩
  · have := hfin hA hB
    have := hfin hB hA
    exact le_antisymm (finrank_hom_le_of_trace (tr A) (hnd hA hB))
      (finrank_hom_le_of_trace (tr B) (hnd hB hA))
  · have := hfin hT hZ
    have := hfin hT hT
    obtain ⟨f, hf⟩ : ∃ f : T ⟶ Z, f ≠ 0 := by
      by_contra hcon
      have h0 : ∀ f : T ⟶ Z, f = 0 := fun f => by_contra fun hf => hcon ⟨f, hf⟩
      have : Subsingleton (T ⟶ Z) := ⟨fun a b => (h0 a).trans (h0 b).symm⟩
      exact hne Module.finrank_zero_of_subsingleton
    obtain ⟨g, hg⟩ := hnd hT hZ f hf
    have hid : (𝟙 T : T ⟶ T) ≠ 0 := by
      intro h0
      have : Subsingleton (T ⟶ T) := ⟨fun a b => by
        rw [← Category.comp_id a, ← Category.comp_id b, h0, Limits.comp_zero, Limits.comp_zero]⟩
      rw [Module.finrank_zero_of_subsingleton] at h1
      exact zero_ne_one h1
    obtain ⟨c, hc⟩ : ∃ c : k, c • 𝟙 T = f ≫ g :=
      (finrank_eq_one_iff_of_nonzero' (𝟙 T) hid).1 h1 (f ≫ g)
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hc
      exact hg (by rw [← hc, map_zero])
    obtain ⟨Z', r, ⟨e⟩⟩ := exists_iso_biprod_of_retract f (c⁻¹ • g)
      (by rw [Linear.comp_smul, ← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul])
    exact ⟨Z', hretract r hZ, ⟨e⟩⟩

end CategoryTheory
