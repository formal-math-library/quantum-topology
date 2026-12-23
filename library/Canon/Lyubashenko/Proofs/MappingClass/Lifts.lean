/-
Natural families on the strands of the coend, as automorphisms of the coend.
-/
import Canon.Lemmas.TensorCat.DualCoendTensor
import Canon.Lyubashenko.Proofs.MappingClass.StrandTwists

/-!
# Families on the strands of the coend

A leg `X ⊗ X∨ ⟶ F` has two strands. A natural family of automorphisms of `U ⊗ Y` acts on the first
strand of a leg to the right of `U`, and one of `Y ⊗ W` on the second strand of a leg to the left of
`W`; both descend to the coend. So the twists of the strands descend to it.

## Main results

* `Lyubashenko.MappingClass.hasStrandTwists_of_isDualCoend`: the coend has the strand twists.
-/

universe v u

namespace Lyubashenko.MappingClass

open CategoryTheory MonoidalCategory TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F} (hF : IsDualCoend (𝟭 C) F i)
include hF

/-- A natural family of morphisms on the first strand of the legs. -/
theorem exists_liftLeft {U : C} (f : ∀ Y : C, (End (U ⊗ Y))ˣ)
    (hf : ∀ {Y Y' : C} (g : Y ⟶ Y'), Intertwines (U ◁ g) (f Y) (f Y')) :
    ∃ k : U ⊗ F ⟶ U ⊗ F, ∀ X : C,
      legMap i U X ≫ k = (f X).1.asHom ▷ (ᘁX : C) ≫ legMap i U X := by
  have hn {A B : C} (g : A ⟶ B) : U ◁ g ≫ (f B).1.asHom = (f A).1.asHom ≫ U ◁ g := hf g
  have hd {A B : C} (g : A ⟶ B) : g ▷ (ᘁB : C) ≫ i B = A ◁ (ᘁg) ≫ i A := hF.1 g
  obtain ⟨k, hk, -⟩ := hF.existsUnique_whiskerLeft_comp (ᘁU : C) U
    (fun X => (α_ U X (ᘁX : C)).inv ≫ (f X).1.asHom ▷ (ᘁX : C) ≫ legMap i U X) fun A B g => by
      simp only [Functor.id_map, legMap]
      rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, hn,
        comp_whiskerRight_assoc, associator_naturality_middle_assoc,
        ← MonoidalCategory.whiskerLeft_comp, hd, MonoidalCategory.whiskerLeft_comp,
        ← associator_naturality_right_assoc, ← whisker_exchange_assoc,
        ← associator_inv_naturality_right_assoc]
  exact ⟨k, fun X => by rw [legMap, Category.assoc, hk X, Iso.hom_inv_id_assoc, legMap]⟩

/-- A natural family of automorphisms on the first strand descends to the coend. -/
theorem exists_actsBy {U : C} (f : ∀ Y : C, (End (U ⊗ Y))ˣ)
    (hf : ∀ {Y Y' : C} (g : Y ⟶ Y'), Intertwines (U ◁ g) (f Y) (f Y')) :
    ∃ D : (End (U ⊗ F))ˣ, ActsBy i f D := by
  obtain ⟨a, ha⟩ := exists_liftLeft hF f hf
  obtain ⟨b, hb⟩ := exists_liftLeft hF (fun Y => (f Y)⁻¹) fun g => (hf g).inv
  refine ⟨⟨End.of a, End.of b, legMap_ext hF.isLegFamily fun X => ?_,
    legMap_ext hF.isLegFamily fun X => ?_⟩, ha⟩
  · refine Eq.trans ?_ (Category.comp_id _).symm
    show legMap i U X ≫ b ≫ a = _
    rw [reassoc_of% hb X, ha X, ← comp_whiskerRight_assoc, inv_asHom_comp, id_whiskerRight,
      Category.id_comp]
  · refine Eq.trans ?_ (Category.comp_id _).symm
    show legMap i U X ≫ a ≫ b = _
    rw [reassoc_of% ha X, hb X, ← comp_whiskerRight_assoc, asHom_comp_inv, id_whiskerRight,
      Category.id_comp]

/-- A natural family of morphisms on the second strand of the legs. -/
theorem exists_liftRight {W : C} (f : ∀ Y : C, (End (Y ⊗ W))ˣ)
    (hf : ∀ {Y Y' : C} (g : Y ⟶ Y'), Intertwines (g ▷ W) (f Y) (f Y')) :
    ∃ k : F ⊗ W ⟶ F ⊗ W, ∀ X : C, ((α_ X (ᘁX : C) W).inv ≫ i X ▷ W) ≫ k =
      X ◁ (f (ᘁX : C)).1.asHom ≫ (α_ X (ᘁX : C) W).inv ≫ i X ▷ W := by
  have hn {A B : C} (g : A ⟶ B) : g ▷ W ≫ (f B).1.asHom = (f A).1.asHom ≫ g ▷ W := hf g
  have hd {A B : C} (g : A ⟶ B) : g ▷ (ᘁB : C) ≫ i B = A ◁ (ᘁg) ≫ i A := hF.1 g
  obtain ⟨k, hk, -⟩ := hF.existsUnique_whiskerRight_comp W (Wᘁ : C)
    (fun X => (α_ X (ᘁX : C) W).hom ≫ X ◁ (f (ᘁX : C)).1.asHom ≫ (α_ X (ᘁX : C) W).inv ≫ i X ▷ W)
    fun A B g => by
      simp only [Functor.id_map]
      rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
        associator_inv_naturality_left_assoc, ← comp_whiskerRight, hd, comp_whiskerRight,
        ← associator_inv_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, ← hn,
        MonoidalCategory.whiskerLeft_comp_assoc, associator_naturality_middle_assoc]
  exact ⟨k, fun X => by rw [Category.assoc, hk X, Iso.inv_hom_id_assoc]⟩

/-- A natural family of automorphisms on the second strand descends to the coend. -/
theorem exists_intertwines_right {W : C} (f : ∀ Y : C, (End (Y ⊗ W))ˣ)
    (hf : ∀ {Y Y' : C} (g : Y ⟶ Y'), Intertwines (g ▷ W) (f Y) (f Y')) :
    ∃ D : (End (F ⊗ W))ˣ, ∀ X : C,
      Intertwines ((α_ X (ᘁX : C) W).inv ≫ i X ▷ W) (onRight X _ (f (ᘁX : C))) D := by
  obtain ⟨a, ha⟩ := exists_liftRight hF f hf
  obtain ⟨b, hb⟩ := exists_liftRight hF (fun Y => (f Y)⁻¹) fun g => (hf g).inv
  refine ⟨⟨End.of a, End.of b, suffix_ext hF.isLegFamily fun X => ?_,
    suffix_ext hF.isLegFamily fun X => ?_⟩, ha⟩
  · refine Eq.trans ?_ (Category.comp_id _).symm
    show _ ≫ b ≫ a = _
    rw [← Category.assoc, hb X, Category.assoc, ha X, ← MonoidalCategory.whiskerLeft_comp_assoc,
      inv_asHom_comp, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  · refine Eq.trans ?_ (Category.comp_id _).symm
    show _ ≫ a ≫ b = _
    rw [← Category.assoc, ha X, Category.assoc, hb X, ← MonoidalCategory.whiskerLeft_comp_assoc,
      asHom_comp_inv, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- The twists of the strands descend to the coend. -/
theorem hasStrandTwists_of_isDualCoend (θ : 𝟭 C ≅ 𝟭 C) : HasStrandTwists θ i := by
  have hl (U : C) : ∃ D : (End (U ⊗ F))ˣ, ActsBy i (fun Y => twistUnit θ (U ⊗ Y)) D :=
    exists_actsBy hF _ fun g => intertwines_twistUnit θ (U ◁ g)
  choose D hD using hl
  refine { hF.isLegFamily with
    exists_prefix := fun U => ⟨D U, hD U⟩
    exists_suffix := fun W => exists_intertwines_right hF _ fun g => intertwines_twistUnit θ (g ▷ W)
    exists_inner := ?_ }
  obtain ⟨E, hE⟩ := exists_intertwines_right hF D fun {Y Y'} g =>
    Intertwines.of_family (fun X : C => legMap i Y X) (legMap_ext hF.isLegFamily) _ (hD Y) fun X =>
      (((intertwines_twistUnit θ (g ▷ X)).onLeft (ᘁX : C)).comp (hD Y' X)).congr_hom <| by
        rw [legMap, legMap, Category.assoc, whisker_exchange, associator_naturality_left_assoc]
  refine ⟨E, fun X Y => (((hD (ᘁX : C) Y).onRight X).comp (hE X)).congr_hom ?_⟩
  rw [legMap, MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc,
    ← MonoidalCategory.tensorHom_def']

end Lyubashenko.MappingClass
