import Canon.Lemmas.CategoryTheory.UniversalArrowSquare

/-!
# Universal arrows and restriction to a part

Let `I : D ⥤ D'` be a functor like restriction of crystals to a closed part: it reaches all objects
from those with a property, and maps out of these are seen by `I`.  Then universal arrows to a
functor on `D'` are the universal arrows to its composite with `I`.

## Main results

* `SatakeTheory.MainEquivalence.isUniversalArrowTo_comp_of_prop`,
  `SatakeTheory.MainEquivalence.isUniversalArrowTo_of_comp`: the two directions.
* `SatakeTheory.MainEquivalence.prop_of_isUniversalArrowTo`: the ends have the property.
-/

open CategoryTheory Functor

namespace SatakeTheory.MainEquivalence

variable {C D D' : Type*} [Category* C] [Category* D] [Category* D'] {I : D ⥤ D'} {G : D' ⥤ C}
  {Z : ObjectProperty D} [Z.IsClosedUnderIsomorphisms]
  (hI : ∀ {N}, Z N → ∀ W, Function.Bijective (I.map : (N ⟶ W) → _))
  (hI' : ∀ N', ∃ N, Z N ∧ Nonempty (I.obj N ≅ N')) {M : C} {N : D} {η : M ⟶ G.obj (I.obj N)}

omit [Z.IsClosedUnderIsomorphisms] in
include hI in
/-- Universal arrows pass to a larger category. -/
theorem isUniversalArrowTo_comp_of_prop (hN : Z N) (hη : G.IsUniversalArrowTo η) :
    (I ⋙ G).IsUniversalArrowTo (N := N) η := fun W =>
  (hη (I.obj W)).comp (hI hN W)

include hI hI' in
/-- **Universal arrows along a restriction** end in objects of the class from which the restriction
reaches all objects. -/
theorem prop_of_isUniversalArrowTo (hη : (I ⋙ G).IsUniversalArrowTo (N := N) η) : Z N := by
  obtain ⟨N₁, h₁, ⟨i⟩⟩ := hI' (I.obj N)
  obtain ⟨ι, hι⟩ := (hI h₁ N).2 i.hom
  obtain ⟨s, hs⟩ := (hη N₁).2 (η ≫ G.map i.inv)
  have h₂ : s ≫ ι = 𝟙 N := (hη N).1 (by
    dsimp at hs ⊢
    rw [I.map_comp, G.map_comp, reassoc_of% hs, hι, ← G.map_comp, i.inv_hom_id]
    simp)
  have h₃ : I.map s = i.inv := by
    rw [← cancel_mono i.hom, ← hι, ← I.map_comp, h₂, hι, i.inv_hom_id, I.map_id]
  have h₄ : ι ≫ s = 𝟙 N₁ := (hI h₁ N₁).1 (by rw [I.map_comp, hι, h₃, i.hom_inv_id, I.map_id])
  exact Z.prop_of_iso ⟨ι, s, h₄, h₂⟩ h₁

include hI hI' in
/-- They are universal to the other functor. -/
theorem isUniversalArrowTo_of_comp (hη : (I ⋙ G).IsUniversalArrowTo (N := N) η) :
    G.IsUniversalArrowTo η := fun W' => by
  have hN := prop_of_isUniversalArrowTo hI hI' hη
  obtain ⟨W, -, ⟨j⟩⟩ := hI' W'
  have h : (fun φ : I.obj N ⟶ I.obj W => η ≫ G.map φ).Bijective :=
    (Function.Bijective.of_comp_iff _ (hI hN W)).1 (hη W)
  have e : (fun φ : I.obj N ⟶ W' => η ≫ G.map φ) = ((Iso.refl M).homCongr (G.mapIso j)) ∘
      (fun φ : I.obj N ⟶ I.obj W => η ≫ G.map φ) ∘ (Iso.refl (I.obj N)).homCongr j.symm :=
    funext fun φ => by
      dsimp [Iso.homCongr]
      rw [Category.id_comp, Category.id_comp, Category.assoc, ← G.map_comp, Category.assoc,
        j.inv_hom_id, Category.comp_id]
  rw [e, Equiv.comp_bijective, Equiv.bijective_comp]
  exact h

end SatakeTheory.MainEquivalence
