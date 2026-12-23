import Canon.Lemmas.TensorCat.SlightlyDegenerate
import Canon.Other.Proofs.Category.SuperVector
import Canon.Published3.TensorCat.Fermion

/-!
# Fermions and super vector spaces

The proofs characterise fermions and the category of super vector spaces as the official
definitions do.  Over a field with `2 ≠ 0` a fermion is never isomorphic to the unit object.

## Main results

* `isFermion_iff`: the fermions are the same.
* `isSuperVectorCategory_iff`: the categories of super vector spaces are the same.
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace Published3.Links.Fermion

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [BraidedCategory C]

/-- **The fermions agree.** -/
theorem isFermion_iff (f : C) : Canon.IsFermion f ↔ IsFermion f :=
  ⟨fun h => ⟨h.simple, h.tensor_self, h.braiding_self⟩, fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, h₃⟩⟩

/-- A fermion of a fusion category is not the unit object if `2 ≠ 0`. -/
theorem isEmpty_iso_unit {k : Type w} [Field k] [Linear k C] [TensorCat.IsFusion k C]
    (h2 : (2 : k) ≠ 0) {f : C} (hf : IsFermion f) : IsEmpty (f ≅ 𝟙_ C) := by
  have := TensorCat.IsFusion.simple_unit k C
  have := TensorCat.IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  refine ⟨fun e => ?_⟩
  have hβ : (β_ (𝟙_ C) (𝟙_ C)).hom = -𝟙 _ :=
    TensorCat.braiding_self_eq_neg_id_of_iso e.symm hf.2.2
  rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id, eq_neg_iff_add_eq_zero,
    ← two_smul k, smul_eq_zero] at hβ
  have : Simple (𝟙_ C ⊗ 𝟙_ C) := Simple.of_iso (λ_ (𝟙_ C))
  exact hβ.elim h2 (id_nonzero (𝟙_ C ⊗ 𝟙_ C))

/-- **The categories of super vector spaces agree** among the braided fusion categories over a field
with `2 ≠ 0`. -/
theorem isSuperVectorCategory_iff {k : Type w} [Field k] [Linear k C] [TensorCat.IsFusion k C]
    (h2 : (2 : k) ≠ 0) : Canon.IsSuperVectorCategory C ↔ IsSuperVectorCategory k C := by
  constructor
  · rintro ⟨h, f, hf, hs⟩
    refine ⟨inferInstance, ?_, f, (isFermion_iff f).1 hf, ?_, hs⟩
    · exact top_unique fun X _ Y _ => h X Y
    · exact isEmpty_iso_unit h2 ((isFermion_iff f).1 hf)
  · rintro ⟨-, h, f, hf, -, hs⟩
    have h' (X : C) : TensorCat.mugerCenter C X := h ▸ trivial
    exact ⟨fun X Y => h' X Y trivial, f, (isFermion_iff f).2 hf, hs⟩

end Published3.Links.Fermion
