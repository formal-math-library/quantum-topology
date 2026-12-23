import Canon.Other.Proofs.Category.Semisimple
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Semisimple abelian categories

In a semisimple abelian category every monomorphism and every epimorphism splits, every simple
object that maps nontrivially to an object is a direct summand of it, and nonzero morphisms are
detected by simple summands.
-/

universe v u

namespace Canon

open CategoryTheory Limits

variable {C : Type u} [Category.{v} C]

section Preadditive

variable [Preadditive C]

/-- The identity of a semisimple object is a sum of projections followed by injections through
simple objects. -/
theorem IsSemisimpleObject.exists_total {X : C} (h : IsSemisimpleObject X) :
    ∃ (n : ℕ) (f : Fin n → C) (p : ∀ i, X ⟶ f i) (s : ∀ i, f i ⟶ X),
      (∀ i, Simple (f i)) ∧ (∀ i, s i ≫ p i = 𝟙 (f i)) ∧ ∑ i, p i ≫ s i = 𝟙 X := by
  obtain ⟨n, f, hf, b, ⟨hb⟩, ⟨e⟩⟩ := h
  refine ⟨n, f, fun i => e.hom ≫ b.π i, fun i => b.ι i ≫ e.inv, hf,
    fun i => by simp, ?_⟩
  have := congrArg (fun x => e.hom ≫ x ≫ e.inv) (IsBilimit.total hb)
  simpa [Preadditive.comp_sum, Preadditive.sum_comp] using this

theorem exists_simple_retract_comp_ne_zero [IsSemisimpleCategory C] {X Y : C} {f : X ⟶ Y}
    (hf : f ≠ 0) :
    ∃ (S : C) (_ : Simple S) (r : Retract S X), r.i ≫ f ≠ 0 := by
  obtain ⟨n, g, p, s, hg, hsp, htot⟩ :=
    (IsSemisimpleCategory.isSemisimpleObject X).exists_total
  obtain ⟨i, hi⟩ : ∃ i, s i ≫ f ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    refine hf ?_
    rw [← Category.id_comp f, ← htot, Preadditive.sum_comp]
    simp [hall]
  exact ⟨g i, hg i, ⟨s i, p i, hsp i⟩, hi⟩

theorem exists_simple_retract_of_comp_ne_zero [IsSemisimpleCategory C] {X Y : C} {f : X ⟶ Y}
    (hf : f ≠ 0) :
    ∃ (S : C) (_ : Simple S) (r : Retract S Y), f ≫ r.r ≠ 0 := by
  obtain ⟨n, g, p, s, hg, hsp, htot⟩ :=
    (IsSemisimpleCategory.isSemisimpleObject Y).exists_total
  obtain ⟨i, hi⟩ : ∃ i, f ≫ p i ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    refine hf ?_
    rw [← Category.comp_id f, ← htot, Preadditive.comp_sum]
    simp [reassoc_of% hall]
  exact ⟨g i, hg i, ⟨s i, p i, hsp i⟩, hi⟩

end Preadditive

variable [Abelian C] [IsSemisimpleCategory C]

/-- A monomorphism out of a simple object splits. -/
theorem exists_retraction_of_simple {S Y : C} [Simple S] (i : S ⟶ Y) [Mono i] :
    ∃ r : Y ⟶ S, i ≫ r = 𝟙 S := by
  have hi : i ≠ 0 := fun h => id_nonzero S (by rw [← cancel_mono i, h]; simp)
  obtain ⟨T, _, r, hr⟩ := exists_simple_retract_of_comp_ne_zero hi
  have := isIso_of_hom_simple hr
  exact ⟨r.r ≫ inv (i ≫ r.r), by rw [← Category.assoc, IsIso.hom_inv_id]⟩

/-- An epimorphism onto a simple object splits. -/
theorem exists_section_of_simple {S Y : C} [Simple S] (p : Y ⟶ S) [Epi p] :
    ∃ s : S ⟶ Y, s ≫ p = 𝟙 S := by
  have hp : p ≠ 0 := fun h => id_nonzero S (by rw [← cancel_epi p, h]; simp)
  obtain ⟨T, _, r, hr⟩ := exists_simple_retract_comp_ne_zero hp
  have := isIso_of_hom_simple hr
  exact ⟨inv (r.i ≫ p) ≫ r.i, by rw [Category.assoc, IsIso.inv_hom_id]⟩

/-- Every object of a semisimple abelian category is injective. -/
theorem injective_of_isSemisimpleCategory (X : C) : Injective X where
  factors {A B} g f _ := by
    obtain ⟨n, T, p, s, hT, hsp, htot⟩ :=
      (IsSemisimpleCategory.isSemisimpleObject X).exists_total
    have key : ∀ i, ∃ h : B ⟶ T i, f ≫ h = g ≫ p i := fun i => by
      have := hT i
      obtain ⟨r, hr⟩ := exists_retraction_of_simple (pushout.inr f (g ≫ p i))
      exact ⟨pushout.inl f (g ≫ p i) ≫ r, by rw [pushout.condition_assoc, hr, Category.comp_id]⟩
    choose h hh using key
    refine ⟨∑ i, h i ≫ s i, ?_⟩
    simp only [Preadditive.comp_sum, reassoc_of% hh]
    rw [← Preadditive.comp_sum, htot, Category.comp_id]

/-- Every object of a semisimple abelian category is projective. -/
theorem projective_of_isSemisimpleCategory (X : C) : Projective X where
  factors {E B} g e _ := by
    obtain ⟨n, T, p, s, hT, hsp, htot⟩ :=
      (IsSemisimpleCategory.isSemisimpleObject X).exists_total
    have key : ∀ i, ∃ h : T i ⟶ E, h ≫ e = s i ≫ g := fun i => by
      have := hT i
      obtain ⟨r, hr⟩ := exists_section_of_simple (pullback.fst (s i ≫ g) e)
      exact ⟨r ≫ pullback.snd (s i ≫ g) e,
        by rw [Category.assoc, ← pullback.condition, ← Category.assoc, hr, Category.id_comp]⟩
    choose h hh using key
    refine ⟨∑ i, p i ≫ h i, ?_⟩
    simp only [Preadditive.sum_comp, Category.assoc, hh]
    simp only [← Category.assoc, ← Preadditive.sum_comp, htot, Category.id_comp]

/-- A subobject in a semisimple abelian category is a direct summand. -/
theorem exists_retract_of_mono {X Y : C} (i : X ⟶ Y) [Mono i] :
    ∃ r : Retract X Y, r.i = i :=
  have := injective_of_isSemisimpleCategory X
  ⟨⟨i, Injective.factorThru (𝟙 X) i, Injective.comp_factorThru _ _⟩, rfl⟩

/-- A quotient object in a semisimple abelian category is a direct summand. -/
theorem exists_retract_of_epi {X Y : C} (p : X ⟶ Y) [Epi p] :
    ∃ r : Retract Y X, r.r = p :=
  have := projective_of_isSemisimpleCategory Y
  ⟨⟨Projective.factorThru (𝟙 Y) p, p, Projective.factorThru_comp _ _⟩, rfl⟩

end Canon
