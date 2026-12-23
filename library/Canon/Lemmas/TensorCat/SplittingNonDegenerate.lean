import Canon.Lemmas.TensorCat.PivotalCyclic
import Canon.Lemmas.TensorCat.SemisimpleSpherical

/-!
# A splitting family makes the traces non-degenerate

In a pivotal category whose unit object is simple and that has a splitting family of objects every
simple object has a non-zero dimension, and the pairing of morphisms by the trace is
non-degenerate.  So the condition of non-degeneracy in Barrett and Westbury's semisimple spherical
categories follows from the others.

## Main results

* `CategoryTheory.IsSplittingFamily.isNonDegenerate`: the pairing by the trace is non-degenerate.
* `CategoryTheory.isSemisimpleSpherical_iff`: an additive spherical category is semisimple as soon
  as it has a splitting set of objects.
-/

universe w v u

namespace CategoryTheory

open MonoidalCategory PivotalCategoryB

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C]

section Linear

variable [Preadditive C] [Linear k C] {J : Type*} {S : J → C} (h : IsSplittingFamily k S)

include h

/-- A non-zero morphism stays so after some morphism to a member of a splitting family. -/
theorem IsSplittingFamily.exists_comp_ne_zero {X Y : C} {f : X ⟶ Y} (hf : f ≠ 0) :
    ∃ j, ∃ p : Y ⟶ S j, f ≫ p ≠ 0 := by
  obtain ⟨n, a, ha⟩ := h.exists_sum_comp_eq_id Y
  by_contra hcon
  push Not at hcon
  refine hf ?_
  rw [← Category.comp_id f, ← ha, Preadditive.comp_sum]
  exact Finset.sum_eq_zero fun m _ => by rw [← Category.assoc, hcon, Limits.zero_comp]

/-- A non-zero morphism stays so before some morphism from a member of a splitting family. -/
theorem IsSplittingFamily.exists_ne_zero_comp {X Y : C} {f : X ⟶ Y} (hf : f ≠ 0) :
    ∃ j, ∃ q : S j ⟶ X, q ≫ f ≠ 0 := by
  obtain ⟨n, a, ha⟩ := h.exists_sum_comp_eq_id X
  by_contra hcon
  push Not at hcon
  refine hf ?_
  rw [← Category.id_comp f, ← ha, Preadditive.sum_comp]
  exact Finset.sum_eq_zero fun m _ => by rw [Category.assoc, hcon, Limits.comp_zero]

end Linear

variable [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] {J : Type*} {S : J → C}

/-- In a pivotal category with a simple unit object and a splitting family the dimension of a
simple object is not zero. -/
theorem IsSplittingFamily.dim_ne_zero (h : IsSplittingFamily k S)
    (hunit : IsSimpleObject k (𝟙_ C)) {X : C} (hX : IsSimpleObject k X) : dim X ≠ 0 := by
  set u : 𝟙_ C ⟶ (Xᘁ : C) ⊗ X := η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ (pivotalIso X).inv
    with hu
  have hu0 : u ≠ 0 := fun h0 => by
    have hη : η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) = 0 := by
      rw [← Category.comp_id (η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)), ← whiskerLeft_id,
        ← (pivotalIso X).inv_hom_id, whiskerLeft_comp, ← Category.assoc, ← hu, h0, Limits.zero_comp]
    have h1 := ExactPairing.coevaluation_evaluation (Xᘁ : C) ((Xᘁ : C)ᘁ : C)
    rw [hη, MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp] at h1
    refine hX.id_ne_zero ?_
    rw [← (pivotalIso X).hom_inv_id, ← Category.id_comp (pivotalIso X).inv,
      ← (ρ_ ((Xᘁ : C)ᘁ : C)).inv_hom_id, ← Category.comp_id (ρ_ ((Xᘁ : C)ᘁ : C)).hom,
      ← (λ_ ((Xᘁ : C)ᘁ : C)).inv_hom_id, ← Category.assoc (ρ_ ((Xᘁ : C)ᘁ : C)).hom, ← h1]
    simp
  obtain ⟨j, p, hp⟩ := h.exists_comp_ne_zero hu0
  obtain ⟨i, ⟨e⟩⟩ := h.exists_iso hunit
  obtain rfl : i = j := by
    by_contra hij
    refine hp ?_
    rw [← Category.id_comp (u ≫ p), ← e.hom_inv_id, Category.assoc,
      h.eq_zero_of_ne hij (e.inv ≫ u ≫ p), Limits.comp_zero]
  obtain ⟨c, hc⟩ : ∃ c : k, p ≫ e.inv = c • ε_ X (Xᘁ : C) := by
    obtain ⟨g, hg⟩ := (tensorLeftHomEquiv X X (Xᘁ : C) (𝟙_ C)).symm.surjective (p ≫ e.inv)
    obtain ⟨c, hc⟩ := hX.exists_smul_id_eq (g ≫ (ρ_ X).hom)
    refine ⟨c, ?_⟩
    have hg' : g = c • (ρ_ X).inv := by
      rw [← Category.comp_id g, ← (ρ_ X).hom_inv_id, ← Category.assoc, ← hc, Linear.smul_comp,
        Category.id_comp]
    rw [← hg, hg']
    simp [tensorLeftHomEquiv, ← unitors_inv_equal]
  intro h0
  refine hp ?_
  have h1 : u ≫ p ≫ e.inv = 0 := by
    rw [hc, Linear.comp_smul, hu, Category.assoc]
    have h2 : η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ (pivotalIso X).inv ≫ ε_ X (Xᘁ : C) = 0 := by
      simpa [dim, leftTrace] using h0
    rw [h2, smul_zero]
  rw [← Category.comp_id p, ← e.inv_hom_id, ← Category.assoc p, ← Category.assoc u, h1,
    Limits.zero_comp]

/-- In a pivotal category with a simple unit object and a splitting family the pairing of
morphisms by the trace is non-degenerate. -/
theorem IsSplittingFamily.isNonDegenerate (h : IsSplittingFamily k S)
    (hunit : IsSimpleObject k (𝟙_ C)) : IsNonDegenerate C := by
  have key : ∀ {X Y : C} (f : X ⟶ Y), f ≠ 0 → ∃ g : Y ⟶ X, leftTrace (f ≫ g) ≠ 0 := by
    intro X Y f hf
    obtain ⟨j, p, hp⟩ := h.exists_comp_ne_zero hf
    obtain ⟨i, q, hq⟩ := h.exists_ne_zero_comp hp
    obtain rfl : i = j := by
      by_contra hij
      exact hq (h.eq_zero_of_ne hij _)
    obtain ⟨c, hc⟩ := h.exists_smul_id_eq _ (q ≫ f ≫ p)
    refine ⟨p ≫ q, fun h0 => ?_⟩
    rw [← Category.assoc, leftTrace_comp_comm, ← hc, leftTrace_smul] at h0
    rcases smul_eq_zero.1 h0 with rfl | h1
    · exact hq (by rw [← hc, zero_smul])
    · exact h.dim_ne_zero hunit (h.isSimpleObject _) h1
  refine fun X Y => ⟨fun f hf => ?_, fun g hg => ?_⟩
  · by_contra hne
    obtain ⟨g, hg⟩ := key f hne
    exact hg (hf g)
  · by_contra hne
    obtain ⟨f, hf⟩ := key g hne
    exact hf (by rw [leftTrace_comp_comm, hg])

/-- An additive spherical category is semisimple as soon as it has a splitting set of objects: that
it is non-degenerate follows. -/
theorem isSemisimpleSpherical_iff : IsSemisimpleSpherical k C ↔
    IsAdditiveSpherical k C ∧ ∃ A : Set C, IsSplittingFamily k fun a : A => (a : C) :=
  ⟨fun h => ⟨h.1, h.2.2⟩, fun ⟨h, A, hA⟩ =>
    ⟨h, hA.isNonDegenerate h.algebraMap_bijective, A, hA⟩⟩

end CategoryTheory
