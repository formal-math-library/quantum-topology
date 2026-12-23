import Canon.CategoryTheory.Bicategory.Linear.PseudomonoidCategory
import Canon.Lemmas.ShortProofs.TuraevViro.ConstantTheory.Homomorphism
import Canon.TensorCat.Ribbon

/-!
# The balanced category of the constant homomorphism

The constant homomorphism at the unit category gives every balanced pseudomonoid a balanced
category in which each object is a sum of units.  Its twist is trivial, so an invertible object with
a non-trivial twist has no image in it under a braided functor that respects the twists.

* `Supplements.ConstantCircle.twist_eq_id`: the twist is trivial.
* `Supplements.ConstantCircle.not_preservesTwist`: the consequence for invertible objects.
-/

universe w₁ v₁ u₁ v₂ u₂ v u

open CategoryTheory Limits MonoidalCategory TensorCat
open Bicategory (SymMonBicat BalancedPseudomonoid)
open BordismPresentation.DeligneUnit ShortProofs.TuraevViroConstant

noncomputable section

namespace Supplements.ConstantCircle

/-- A twist is trivial on the unit object. -/
theorem twist_unit {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]
    {θ : 𝟭 A ≅ 𝟭 A} (h : IsTwist θ) : θ.hom.app (𝟙_ A) = 𝟙 (𝟙_ A) := by
  have hβ : (β_ (𝟙_ A) (𝟙_ A)).hom ≫ (λ_ (𝟙_ A)).hom = (λ_ (𝟙_ A)).hom := by
    rw [braiding_leftUnitor, unitors_equal]
  have h1 : θ.hom.app (𝟙_ A ⊗ 𝟙_ A) ≫ (λ_ (𝟙_ A)).hom = (λ_ (𝟙_ A)).hom ≫ θ.hom.app (𝟙_ A) :=
    (θ.hom.naturality (λ_ (𝟙_ A)).hom).symm
  have h2 (t : 𝟙_ A ⟶ 𝟙_ A) : (t ⊗ₘ t) ≫ (λ_ (𝟙_ A)).hom = (λ_ (𝟙_ A)).hom ≫ t ≫ t := by
    rw [tensorHom_def, Category.assoc, leftUnitor_naturality, ← Category.assoc, unitors_equal,
      rightUnitor_naturality, Category.assoc]
  have h3 := h1
  rw [h (𝟙_ A) (𝟙_ A), Category.assoc, Category.assoc, h2, reassoc_of% hβ, reassoc_of% hβ] at h3
  have h4 := (cancel_epi (λ_ (𝟙_ A)).hom).1 h3
  have : IsIso (θ.hom.app (𝟙_ A)) := inferInstance
  exact (cancel_epi (θ.hom.app (𝟙_ A))).1 (h4.trans (Category.comp_id _).symm)

/-- Where each object is a sum of units, a twist is trivial. -/
theorem twist_eq_id_of_equivalence {k : Type} [Field k] {A : Type u₂} [Category.{v₂} A]
    [MonoidalCategory A] [BraidedCategory A] (E : A ≌ FinSum (Line.{v, u} k))
    (ε : E.functor.obj (𝟙_ A) ≅ one.{v, u} k) {θ : 𝟭 A ≅ 𝟭 A} (hθ : IsTwist θ) (X : A) :
    θ.hom.app X = 𝟙 X := by
  obtain ⟨n, b, ⟨hb⟩, ⟨φ⟩⟩ := exists_biproduct_one.{v, u} k (E.functor.obj X)
  have key (i : Fin n) : b.ι i ≫ φ.hom ≫ E.functor.map (θ.hom.app X) = b.ι i ≫ φ.hom := by
    obtain ⟨a, ha⟩ := E.functor.map_surjective (ε.hom ≫ b.ι i ≫ φ.hom)
    have hn : a ≫ θ.hom.app X = a := by
      refine (θ.hom.naturality a).trans ?_
      rw [twist_unit hθ]
      exact Category.id_comp a
    have h1 : E.functor.map a ≫ E.functor.map (θ.hom.app X) = E.functor.map a :=
      (E.functor.map_comp _ _).symm.trans (congrArg E.functor.map hn)
    rw [ha, Category.assoc, Category.assoc] at h1
    exact (cancel_epi ε.hom).1 h1
  have ht := IsBilimit.total hb
  have h2 : φ.hom ≫ E.functor.map (θ.hom.app X) = φ.hom := by
    rw [← Category.id_comp φ.hom, ← ht, Category.assoc, Preadditive.sum_comp, Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun i _ => by rw [Category.assoc, key, Category.assoc]
  exact E.functor.map_injective (((cancel_epi φ.hom).1 (h2.trans (Category.comp_id _).symm)).trans
    (E.functor.map_id X).symm)

/-- Where the unit corresponds to the object `1`, its identity does not vanish. -/
theorem id_unit_ne_zero {k : Type} [Field k] {A : Type u₂} [Category.{v₂} A] [Preadditive A]
    [MonoidalCategory A] (E : A ≌ FinSum (Line.{v, u} k)) [E.functor.Additive]
    (ε : E.functor.obj (𝟙_ A) ≅ one.{v, u} k) : 𝟙 (𝟙_ A) ≠ 0 := by
  intro h
  have h6 : 𝟙 (one.{v, u} k) = 0 := by
    rw [← ε.inv_hom_id, ← Category.id_comp ε.hom, ← E.functor.map_id, h, E.functor.map_zero,
      zero_comp, comp_zero]
  exact one_ne_zero ((smul_id_one_bijective.{v, u} k).1
    (show (1 : k) • 𝟙 (one.{v, u} k) = (0 : k) • 𝟙 _ by rw [h6, smul_zero, smul_zero]))

variable {k : Type} [Field k] [IsAlgClosed k] {M : SymMonBicat.{w₁, v₁, u₁}}
  {P : BalancedPseudomonoid M} {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [BraidedCategory A] {θ : 𝟭 A ≅ 𝟭 A}

/-- The balanced category of a balanced pseudomonoid under the constant homomorphism has the trivial
twist, and its unit is not zero. -/
theorem twist_eq_id
    (h : (sumStructure.{v, u} k).IsBalancedCategoryOfImage (constHom.{w₁, v₁, u₁, v, u} k M) P A θ) :
    (∀ X : A, θ.hom.app X = 𝟙 X) ∧ 𝟙 (𝟙_ A) ≠ 0 := by
  obtain ⟨hθ, E, hadd, hlin, ⟨-, -, -, ε, -⟩, -⟩ := h
  exact ⟨@twist_eq_id_of_equivalence.{v, u, v, u} k _ A _ _ _ E ε θ hθ,
    @id_unit_ne_zero.{v, u, v, u} k _ A _ _ _ E hadd ε⟩

variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [BraidedCategory D] {θ' : 𝟭 D ≅ 𝟭 D}

/-- A category with an invertible object whose twist is a scalar different from `1` has no braided
linear functor to the balanced category of the constant homomorphism that respects the twists. -/
theorem not_preservesTwist
    (h : (sumStructure.{v, u} k).IsBalancedCategoryOfImage (constHom.{w₁, v₁, u₁, v, u} k M) P A θ)
    (G : D ⥤ A) [G.Braided] [G.Additive] [G.Linear k] {X Y : D} (i : X ⊗ Y ≅ 𝟙_ D) {c : k}
    (hc : c ≠ 1) (hX : θ'.hom.app X = c • 𝟙 X) : ¬ PreservesTwist G θ' θ := by
  intro hG
  have h1 : c • 𝟙 (G.obj X) = 𝟙 (G.obj X) := by
    have h0 := (hG X).trans ((twist_eq_id h).1 _)
    rw [hX, Functor.map_smul] at h0
    exact (congrArg (c • ·) (G.map_id X)).symm.trans h0
  have h2 : 𝟙 (G.obj X) = 0 := by
    have h3 : (c - 1) • 𝟙 (G.obj X) = 0 := by rw [sub_smul, h1, one_smul, sub_self]
    exact (smul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hc)
  -- the zero morphism of `X` has the identity as its image, and so has that of `X ⊗ Y`
  have h3 : G.map (0 : X ⟶ X) = 𝟙 (G.obj X) := by rw [G.map_zero, h2]
  have h4 : 𝟙 (G.obj (X ⊗ Y)) = 0 := by
    have h5 : G.map ((0 : X ⟶ X) ▷ Y) = 𝟙 (G.obj (X ⊗ Y)) := by
      rw [Functor.Monoidal.map_whiskerRight, h3, id_whiskerRight, Category.id_comp,
        Functor.Monoidal.δ_μ]
    rw [← h5, MonoidalPreadditive.zero_whiskerRight, G.map_zero]
  refine (twist_eq_id h).2 ?_
  have h6 : 𝟙 (G.obj (𝟙_ D)) = 0 := by
    rw [← G.map_id, ← i.inv_hom_id, G.map_comp, ← Category.id_comp (G.map i.hom), h4, zero_comp,
      comp_zero]
  rw [← (Functor.Monoidal.εIso G).hom_inv_id,
    ← Category.id_comp (Functor.Monoidal.εIso G).inv, h6, zero_comp, comp_zero]

/-- A category with an invertible object whose twist is a scalar different from `1` has no braided
linear functor that respects the twists to any balanced category of the constant homomorphism. -/
theorem not_exists_preservesTwist (P : BalancedPseudomonoid M) {X Y : D} (i : X ⊗ Y ≅ 𝟙_ D) {c : k}
    (hc : c ≠ 1) (hX : θ'.hom.app X = c • 𝟙 X) :
    ¬ ∃ (A : Type u) (_ : Category.{v} A) (_ : Preadditive A) (_ : Linear k A)
      (_ : MonoidalCategory A) (_ : BraidedCategory A) (θ : 𝟭 A ≅ 𝟭 A) (G : D ⥤ A) (_ : G.Braided)
      (_ : G.Additive) (_ : G.Linear k),
      (sumStructure.{v, u} k).IsBalancedCategoryOfImage (constHom.{w₁, v₁, u₁, v, u} k M) P A θ ∧
        PreservesTwist G θ' θ :=
  fun ⟨_, _, _, _, _, _, _, G, _, _, _, hA, hG⟩ => not_preservesTwist hA G i hc hX hG

end Supplements.ConstantCircle

end
