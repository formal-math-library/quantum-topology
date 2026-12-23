/-
Components of the unit object as its indecomposable direct summands.
-/
import Canon.Aliases.CategoryD
import Canon.Lemmas.TensorCat.UnitComponentFamily

/-!
# Components of the unit object as direct summands

`TensorCat.UnitComponent` gives a component of the unit object as the image of a primitive
idempotent.  In an abelian category the components are the indecomposable direct summands of the
unit object, given with their inclusions.

## Main results

* `SharedLemmasB.exists_unitComponent_iff`: an inclusion into the unit object is that of a component
  exactly when it is that of an indecomposable direct summand.
-/

universe v u

open CategoryTheory Limits MonoidalCategory TensorCat

namespace SharedLemmasB

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]

/-- **The components of the unit object are its indecomposable direct summands.** -/
theorem exists_unitComponent_iff {X : C} (i : X ⟶ 𝟙_ C) :
    (∃ (c : UnitComponent C) (e : c.obj ≅ X), e.hom ≫ i = c.ι) ↔
      IsSplitMono i ∧ Indecomposable X := by
  rw [(Aliases.CategoryD.indecomposable_iff_idempotents X).2]
  constructor
  · rintro ⟨c, e, h⟩
    have hi : i = e.inv ≫ c.ι := by rw [← h, e.inv_hom_id_assoc]
    refine ⟨IsSplitMono.mk' ⟨c.π ≫ e.hom, by simp [hi, reassoc_of% c.ι_comp_π]⟩,
      fun h0 => c.not_isZero_obj (h0.of_iso e), fun p hp => ?_⟩
    rcases c.idem_comp_eq_zero_or_eq (c.π ≫ e.hom ≫ p ≫ e.inv ≫ c.ι)
      (by simp [reassoc_of% c.ι_comp_π, reassoc_of% hp]) with h0 | h1
    · left
      have := congrArg (fun g => e.inv ≫ c.ι ≫ g ≫ c.π ≫ e.hom) h0
      simpa [← c.π_comp_ι, c.ι_comp_π, reassoc_of% c.ι_comp_π] using this
    · right
      have := congrArg (fun g => e.inv ≫ c.ι ≫ g ≫ c.π ≫ e.hom) h1
      simpa [← c.π_comp_ι, c.ι_comp_π, reassoc_of% c.ι_comp_π] using this
  · rintro ⟨h, h0, hX⟩
    have hr : i ≫ retraction i = 𝟙 X := IsSplitMono.id i
    refine ⟨⟨retraction i ≫ i, by simp [reassoc_of% hr], fun h1 => h0 ?_,
      fun e f he hf hef hfe hs => ?_, X, retraction i, i, inferInstance, inferInstance, rfl⟩,
      Iso.refl X, Category.id_comp i⟩
    · refine (IsZero.iff_id_eq_zero X).2 ?_
      rw [← hr, ← Category.comp_id (retraction i), ← hr, reassoc_of% h1, zero_comp, comp_zero]
    · have he' : (retraction i ≫ i) ≫ e ≫ retraction i ≫ i = e := by
        rw [← hs]
        simp [he, hef, hfe]
      rcases hX (i ≫ e ≫ retraction i) (by
        have : e ≫ (retraction i ≫ i) ≫ e = e := by rw [← hs]; simp [he, hfe]
        simp only [Category.assoc] at this ⊢
        rw [reassoc_of% this]) with hp | hp
      · left
        rw [← he', Category.assoc, ← Category.assoc e, ← Category.assoc i, hp, zero_comp,
          comp_zero]
      · right
        rw [Category.assoc, ← Category.assoc e, ← Category.assoc i, hp, Category.id_comp,
          ← hs] at he'
        exact left_eq_add.1 he'.symm

end SharedLemmasB
