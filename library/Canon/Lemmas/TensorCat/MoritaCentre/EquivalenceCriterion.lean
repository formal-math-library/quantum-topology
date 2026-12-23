/-
A criterion for a monoidal functor out of a fusion category to be a tensor equivalence.
-/
import Canon.Lemmas.TensorCat.FullOfUnit
import Canon.Lemmas.TensorCat.FaithfulOfFusion
import Canon.Lemmas.SemisimpleAbelian.Fusion
import Canon.TensorCat.Functor

/-!
# Monoidal functors that are equivalences

Let `F` be a linear monoidal functor out of a fusion category to a category whose unit object has
scalar endomorphisms. Suppose that every object `d` has an endomorphism `n`, a sum of morphisms
through the unit object, that every morphism `F 𝟙 ⟶ F d` absorbs, and that every object of the
target is a retract of a value. Then `F` is a tensor equivalence.

* `TensorCat.MoritaCentre.full_of_absorb`: fullness;
* `TensorCat.MoritaCentre.essSurj_of_retract`: essential surjectivity;
* `TensorCat.MoritaCentre.isTensorEquivalent_of_absorb`: the criterion.
-/

universe w v₁ u₁ v₂ u₂

namespace TensorCat.MoritaCentre

open CategoryTheory CategoryTheory.Limits MonoidalCategory Functor.LaxMonoidal
open Functor.OplaxMonoidal

/-- A fully faithful functor out of an idempotent complete category through whose values every
object of the target splits off is essentially surjective. -/
theorem essSurj_of_retract {D : Type u₁} [Category.{v₁} D] {E : Type u₂} [Category.{v₂} E]
    [IsIdempotentComplete D] (F : D ⥤ E) [F.Full] [F.Faithful]
    (h : ∀ X : E, ∃ (d : D) (i : X ⟶ F.obj d) (p : F.obj d ⟶ X), i ≫ p = 𝟙 X) : F.EssSurj where
  mem_essImage X := by
    obtain ⟨d, i, p, hip⟩ := h X
    obtain ⟨Y, ι, π, hι, hπ⟩ := IsIdempotentComplete.idempotents_split d (F.preimage (p ≫ i))
      (F.map_injective (by
        rw [F.map_comp, F.map_preimage, Category.assoc, reassoc_of% hip]))
    refine ⟨Y, ⟨{ hom := F.map ι ≫ p, inv := i ≫ F.map π, hom_inv_id := ?_, inv_hom_id := ?_ }⟩⟩
    · rw [Category.assoc, ← Category.assoc p, ← F.map_preimage (p ≫ i), ← hπ, F.map_comp,
        Category.assoc, ← F.map_comp_assoc, hι, F.map_id, Category.id_comp, ← F.map_comp, hι,
        F.map_id]
    · rw [Category.assoc, ← F.map_comp_assoc, hπ, F.map_preimage, Category.assoc,
        reassoc_of% hip, hip]

variable (k : Type w) [Field k] {D : Type u₁} [Category.{v₁} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] {E : Type u₂} [Category.{v₂} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] (F : D ⥤ E) [F.Monoidal] [F.Additive] [F.Linear k]

/-- A linear monoidal functor is full when, for every object `d`, the morphisms `F 𝟙 ⟶ F d`
absorb an endomorphism of `d` that is a sum of morphisms through the unit object, and the unit
object of the target has scalar endomorphisms. -/
theorem full_of_absorb (hdual : ∀ X : D, ∃ Y : D, Nonempty (ExactPairing X Y))
    (hunit : ∀ f : 𝟙_ E ⟶ 𝟙_ E, ∃ c : k, f = c • 𝟙 _)
    (habs : ∀ d : D, ∃ (n : ℕ) (a : Fin n → (d ⟶ 𝟙_ D)) (b : Fin n → (𝟙_ D ⟶ d)),
      ∀ g : F.obj (𝟙_ D) ⟶ F.obj d, g ≫ F.map (∑ j, a j ≫ b j) = g) : F.Full := by
  refine full_of_full_unit F hdual fun d g => ?_
  obtain ⟨n, a, b, h⟩ := habs d
  choose c hc using fun j => hunit (ε F ≫ g ≫ F.map (a j) ≫ η F)
  have hc' : ∀ j, g ≫ F.map (a j) = c j • 𝟙 (F.obj (𝟙_ D)) := by
    intro j
    calc g ≫ F.map (a j) = η F ≫ (ε F ≫ g ≫ F.map (a j) ≫ η F) ≫ ε F := by simp
      _ = c j • 𝟙 _ := by
        rw [hc j, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Functor.Monoidal.η_ε]
  refine ⟨∑ j, c j • b j, ?_⟩
  calc F.map (∑ j, c j • b j) = ∑ j, (g ≫ F.map (a j)) ≫ F.map (b j) := by
        simp [Functor.map_sum, Functor.map_smul, hc']
    _ = g ≫ F.map (∑ j, a j ≫ b j) := by
        simp [Functor.map_sum, Preadditive.comp_sum]
    _ = g := h g

/-- A linear monoidal functor out of a fusion category is a tensor equivalence when the unit
object of the target is nonzero with scalar endomorphisms, the morphisms out of the image of the
unit absorb sums of morphisms through the unit object, and every object is a retract of a
value. -/
theorem isTensorEquivalent_of_absorb [IsFusion k D] [MonoidalPreadditive E]
    (hne : 𝟙 (𝟙_ E) ≠ 0) (hunit : ∀ f : 𝟙_ E ⟶ 𝟙_ E, ∃ c : k, f = c • 𝟙 _)
    (habs : ∀ d : D, ∃ (n : ℕ) (a : Fin n → (d ⟶ 𝟙_ D)) (b : Fin n → (𝟙_ D ⟶ d)),
      ∀ g : F.obj (𝟙_ D) ⟶ F.obj d, g ≫ F.map (∑ j, a j ≫ b j) = g)
    (hret : ∀ X : E, ∃ (d : D) (i : X ⟶ F.obj d) (p : F.obj d ⟶ X), i ≫ p = 𝟙 X) :
    IsTensorEquivalent k D E := by
  let _ : RigidCategory D := IsMultitensor.rigidCategory k D
  have : IsIdempotentComplete D := SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite k
  have : F.Faithful := faithful_of_isFusion k F hne
  have : F.Full := full_of_absorb k F (fun X => ⟨Xᘁ, ⟨inferInstance⟩⟩) hunit habs
  have : F.EssSurj := essSurj_of_retract F hret
  have : F.IsEquivalence := { }
  exact ⟨F, inferInstance, ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance⟩, inferInstance⟩

end TensorCat.MoritaCentre
