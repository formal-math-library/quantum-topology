import Canon.TensorCat.GeneratedIdeal.FourSided
import Mathlib.CategoryTheory.Quotient

/-!
# Four-sided ideals and congruences

The congruences of a preadditive monoidal category that are compatible with sums and tensor
products are the congruences modulo its four-sided ideals.

## Main statements

* `FurtherNotions.FourSidedIdeal.existsUnique_iff_congruence`: a relation between parallel morphisms is
  such a congruence if and only if it is congruence modulo a four-sided ideal, and then the ideal
  is unique.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace FurtherNotions.FourSidedIdeal

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C]

/-- **Four-sided ideals are congruences**: a relation between parallel morphisms of a preadditive
monoidal category is congruence modulo a four-sided ideal, for exactly one such ideal, if and only
if it is a congruence of categories that is compatible with sums and with tensor products of
morphisms. -/
theorem existsUnique_iff_congruence (r : HomRel C) :
    (∃! I : FourSidedIdeal C, ∀ (X Y : C) (f g : X ⟶ Y), r f g ↔ f - g ∈ I.hom X Y) ↔
      Congruence r ∧
        (∀ (X Y : C) (f f' g g' : X ⟶ Y), r f f' → r g g' → r (f + g) (f' + g')) ∧
        ∀ (X Y X' Y' : C) (f f' : X ⟶ Y) (g g' : X' ⟶ Y'),
          r f f' → r g g' → r (f ⊗ₘ g) (f' ⊗ₘ g') := by
  constructor
  · rintro ⟨I, hI, -⟩
    simp only [hI]
    refine ⟨{ comp_left := fun f g g' h => ?_, comp_right := fun g h => ?_,
              equivalence := ⟨fun f => ?_, fun h => ?_, fun h h' => ?_⟩ },
      fun X Y f f' g g' h h' => ?_, fun X Y X' Y' f f' g g' h h' => ?_⟩
    · rw [hI] at h ⊢
      rw [← Preadditive.comp_sub]
      exact I.comp_mem_left h f
    · rw [hI] at h ⊢
      rw [← Preadditive.sub_comp]
      exact I.comp_mem_right h g
    · rw [hI, sub_self]
      exact zero_mem _
    · rw [hI] at h ⊢
      rw [← neg_sub]
      exact neg_mem h
    · rw [hI] at h h' ⊢
      rw [← sub_add_sub_cancel]
      exact add_mem h h'
    · rw [add_sub_add_comm]
      exact add_mem h h'
    · have h₁ := MonoidalPreadditive.add_tensor (f - f') f' g
      have h₂ := MonoidalPreadditive.tensor_add f' (g - g') g'
      rw [sub_add_cancel] at h₁ h₂
      rw [h₁, h₂, ← add_assoc, add_sub_cancel_right]
      exact add_mem (I.tensor_mem_right h g) (I.tensor_mem_left h' f')
  · rintro ⟨hr, hadd, hten⟩
    have hrefl {X Y : C} (f : X ⟶ Y) : r f f := hr.equivalence.refl f
    refine ⟨{ hom := fun X Y =>
                { carrier := {f | r f 0}
                  zero_mem' := hrefl 0
                  add_mem' := fun {f g} h h' => by simpa using hadd X Y f 0 g 0 h h'
                  neg_mem' := fun {f} h => hr.equivalence.symm (by
                    simpa using hadd X Y f 0 (-f) (-f) h (hrefl _)) }
              comp_mem_right := fun {X Y Z f} h g => by simpa using hr.comp_right g h
              comp_mem_left := fun h g => by simpa using hr.comp_left g h
              tensor_mem_right := fun h g => by simpa using hten _ _ _ _ _ _ _ _ h (hrefl g)
              tensor_mem_left := fun h g => by simpa using hten _ _ _ _ _ _ _ _ (hrefl g) h },
      fun X Y f g => ⟨fun h => ?_, fun h => ?_⟩, fun J hJ => ?_⟩
    · change r (f - g) 0
      simpa [sub_eq_add_neg] using hadd X Y f g (-g) (-g) h (hrefl _)
    · change r (f - g) 0 at h
      simpa using hadd X Y (f - g) 0 g g h (hrefl _)
    · obtain ⟨J₀, _, _, _, _⟩ := J
      congr
      ext X Y f
      simpa using (hJ X Y f 0).symm

end FurtherNotions.FourSidedIdeal
