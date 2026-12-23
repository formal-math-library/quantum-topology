import Canon.CategoryTheory.Monoidal.Fusion.Multi.Basic
import Canon.Lemmas.TensorCat.Column.CentralSummand

/-!
# Central idempotents of an indecomposable monoidal category

An endomorphism of the unit object of a monoidal category acts on every object from the left and
from the right; it is central when the two actions agree.  A central idempotent splits the category
into a product, so in an indecomposable category only `0` and the identity are central idempotents.

## Main results

* `TensorCat.CentralSummand.eq_zero_or_eq_id_of_isIndecomposable`: this statement.
-/

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

noncomputable section

namespace TensorCat.CentralSummand

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C] [HasBinaryBiproducts C] [IsIdempotentComplete C]

/-- In an indecomposable monoidal category an idempotent endomorphism of the unit object that acts
in the same way from both sides on every object is `0` or the identity. -/
theorem eq_zero_or_eq_id_of_isIndecomposable (hC : MonoidalCategory.IsIndecomposable C)
    {f : 𝟙_ C ⟶ 𝟙_ C} (hff : f ≫ f = f)
    (hf : ∀ X : C, (λ_ X).inv ≫ f ▷ X ≫ (λ_ X).hom = (ρ_ X).inv ≫ X ◁ f ≫ (ρ_ X).hom) :
    f = 0 ∨ f = 𝟙 _ := by
  -- split the unit object
  obtain ⟨V, i, r, hir, hri⟩ := IsIdempotentComplete.idempotents_split (𝟙_ C) f hff
  have hff' : (𝟙 _ - f) ≫ (𝟙 _ - f) = 𝟙 (𝟙_ C) - f := by simp [hff]
  obtain ⟨V', i', r', hir', hri'⟩ := IsIdempotentComplete.idempotents_split (𝟙_ C) _ hff'
  let R : Retract V (𝟙_ C) := ⟨i, r, hir⟩
  let R' : Retract V' (𝟙_ C) := ⟨i', r', hir'⟩
  have hR : IsCentral R := fun X => by
    change (ρ_ X).inv ≫ X ◁ (r ≫ i) ≫ (ρ_ X).hom = (λ_ X).inv ≫ (r ≫ i) ▷ X ≫ (λ_ X).hom
    rw [hri, hf]
  have hR' : IsCentral R' := fun X => by
    change (ρ_ X).inv ≫ X ◁ (r' ≫ i') ≫ (ρ_ X).hom =
      (λ_ X).inv ≫ (r' ≫ i') ▷ X ≫ (λ_ X).hom
    have hl : X ◁ (𝟙 _ - f) = X ◁ 𝟙 _ - X ◁ f := (tensorLeft X).map_sub
    have hr : (𝟙 _ - f) ▷ X = 𝟙 _ ▷ X - f ▷ X := (tensorRight X).map_sub
    rw [hri', hl, hr, Preadditive.sub_comp, Preadditive.sub_comp, Preadditive.comp_sub,
      Preadditive.comp_sub, hf]
    simp
  have h0 : i ≫ r' = 0 := by
    have h : i ≫ r' = i ≫ (r ≫ i) ≫ (r' ≫ i') ≫ r' := by simp [hir', reassoc_of% hir]
    rw [h, hri, hri', ← Category.assoc f]
    simp [hff]
  have h0' : i' ≫ r = 0 := by
    have h : i' ≫ r = i' ≫ (r' ≫ i') ≫ (r ≫ i) ≫ r := by simp [hir, reassoc_of% hir']
    rw [h, hri, hri', ← Category.assoc (𝟙 _ - f)]
    simp [hff]
  -- the category is the product of the two components
  have := isEquivalence_prod hR hR'
    (show r ≫ i + r' ≫ i' = 𝟙 _ by rw [hri, hri', add_sub_cancel]) h0 h0'
  let := componentMonoidalCategory R
  let := componentMonoidalCategory R'
  let e := ((project hR).prod' (project hR')).asEquivalence
  have : (project hR).Monoidal := projectMonoidal hR
  have : (project hR').Monoidal := projectMonoidal hR'
  let : e.functor.Monoidal := Functor.Monoidal.prod' (project hR) (project hR')
  let := e.inverseMonoidal
  have hE : Nonempty (MonoidalEquivalence C _) := ⟨⟨e, by
    set_option backward.isDefEq.respectTransparency false in exact inferInstance⟩⟩
  rcases hC.2 _ _ hE with hz | hz
  · have h1 : IsZero V := by
      have h := hz ⟨V, componentSubcategory_retract R⟩
      rw [IsZero.iff_id_eq_zero] at h ⊢
      exact congrArg (fun g => g.hom) h
    exact Or.inl (by rw [← hri, h1.eq_of_tgt r 0, zero_comp])
  · have h1 : IsZero V' := by
      have h := hz ⟨V', componentSubcategory_retract R'⟩
      rw [IsZero.iff_id_eq_zero] at h ⊢
      exact congrArg (fun g => g.hom) h
    refine Or.inr (sub_eq_zero.1 ?_).symm
    rw [← hri', h1.eq_of_tgt r' 0, zero_comp]

end TensorCat.CentralSummand
