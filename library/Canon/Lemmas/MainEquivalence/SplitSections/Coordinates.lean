import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.RingTheory.Ideal.Operations

/-!
# Coordinates of sections

Let the coevaluation of an object `E` with a dual be a sum of products of sections.  Then the
identity of `E` is a sum of maps through the unit, so a section of `E` has coordinates, and it
splits exactly where they generate the unit ideal.

## Main results

* `MainEquivalence.sum_coordinates`: the identity as a sum of maps through the unit.
* `MainEquivalence.isSplitMono_map_iff_span_eq_top`: where a section splits.
-/

open CategoryTheory MonoidalCategory

namespace MainEquivalence

variable {C : Type*} [Category* C] [Preadditive C] {ι : Type*} [Fintype ι]

/-- **Coordinates on an object with a dual**: if the coevaluation is a sum of products of sections,
the identity is a sum of maps through the unit. -/
theorem sum_coordinates [MonoidalCategory C] [MonoidalPreadditive C] {o o' : C} [ExactPairing o o']
    {a : ι → (𝟙_ C ⟶ o)} {a' : ι → (𝟙_ C ⟶ o')}
    (h : η_ o o' = ∑ i, (λ_ (𝟙_ C)).inv ≫ (a i ⊗ₘ a' i)) :
    ∑ i, ((λ_ o).inv ≫ a' i ▷ o ≫ ε_ o o') ≫ a i = 𝟙 o := by
  have h₁ : (λ_ o).inv ≫ (η_ o o' ▷ o ≫ (α_ o o' o).hom ≫ o ◁ ε_ o o') ≫ (ρ_ o).hom = 𝟙 o := by
    simp
  rw [← h₁, h]
  simp only [sum_whiskerRight, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h₂ : (a i ⊗ₘ a' i) = 𝟙_ C ◁ a' i ≫ a i ▷ o' := tensorHom_def' _ _
  have h₃ : a i ▷ o' ▷ o ≫ (α_ o o' o).hom ≫ o ◁ ε_ o o' ≫ (ρ_ o).hom =
      (α_ (𝟙_ C) o' o).hom ≫ (𝟙_ C) ◁ ε_ o o' ≫ (ρ_ (𝟙_ C)).hom ≫ a i := by
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]
  rw [h₂]
  simp only [comp_whiskerRight, Category.assoc]
  rw [h₃]
  simp [← unitors_equal]

/-- Being a split monomorphism only depends on the functor up to isomorphism. -/
theorem isSplitMono_map_of_iso {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D} (e : F ≅ G)
    {A B : C} {f : A ⟶ B} (h : IsSplitMono (F.map f)) : IsSplitMono (G.map f) :=
  ⟨⟨e.inv.app B ≫ retraction (F.map f) ≫ e.hom.app A, by
    rw [e.inv.naturality_assoc, IsSplitMono.id_assoc, e.inv_hom_id_app]⟩⟩

/-- Being a split monomorphism does not change by isomorphisms in front. -/
theorem isSplitMono_isIso_comp_iff {C : Type*} [Category* C] {A B D : C} {i : A ⟶ B} [IsIso i]
    {f : B ⟶ D} : IsSplitMono (i ≫ f) ↔ IsSplitMono f :=
  ⟨fun _ => ⟨⟨retraction (i ≫ f) ≫ i, by
    rw [← cancel_epi i, ← Category.assoc, ← Category.assoc, IsSplitMono.id, Category.id_comp,
      Category.comp_id]⟩⟩, fun _ => inferInstance⟩

variable {D : Type*} [Category* D] [Preadditive D] {A : Type*} [CommRing A] [Linear A D]
  (G : C ⥤ D) [G.Additive] {O E : C} {κ : O ⟶ E} {e : ι → (O ⟶ E)} {f : ι → (E ⟶ O)}

/-- **A map with coordinates splits exactly where its coordinates generate the unit ideal.** -/
theorem isSplitMono_map_iff_span_eq_top (h : ∑ i, f i ≫ e i = 𝟙 E)
    (hO : Function.Bijective fun a : A => a • 𝟙 (G.obj O)) {a : ι → A}
    (ha : ∀ i, G.map (κ ≫ f i) = a i • 𝟙 (G.obj O)) :
    IsSplitMono (G.map κ) ↔ Ideal.span (Set.range a) = ⊤ := by
  rw [Ideal.eq_top_iff_one, Ideal.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨⟨r, hr⟩⟩
    choose b hb using fun i => hO.2 (G.map (e i) ≫ r)
    refine ⟨b, hO.1 ?_⟩
    have h₂ : G.map κ ≫ r = ∑ i, G.map (κ ≫ f i) ≫ G.map (e i) ≫ r := by
      conv_lhs => rw [← Category.comp_id κ, ← h]
      simp [Preadditive.comp_sum, Preadditive.sum_comp]
    dsimp only at hb ⊢
    rw [one_smul, Finset.sum_smul]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (h₂.symm.trans hr)
    rw [ha, ← hb, Linear.smul_comp, Category.id_comp, smul_smul, mul_comm]
  · rintro ⟨b, hb⟩
    refine ⟨⟨⟨∑ i, b i • G.map (f i), ?_⟩⟩⟩
    rw [Preadditive.comp_sum, ← one_smul A (𝟙 (G.obj O)), ← hb, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Linear.comp_smul, ← G.map_comp, ha, smul_smul]

end MainEquivalence
