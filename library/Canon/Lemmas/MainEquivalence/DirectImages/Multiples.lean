import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Multiples by a monoidal functor

Let `Φ` be a monoidal functor.  An object with operators is a multiple of another one by `Φ` if it
is the tensor product of a value of `Φ` with the other one, compatibly with the operators.

## Main definitions and results

* `SatakeTheory.MainEquivalence.IsMultipleBy`
* `SatakeTheory.MainEquivalence.IsMultipleBy.trans`: multiples of multiples.
* `SatakeTheory.MainEquivalence.IsMultipleBy.map`: their images under monoidal functors.
-/

open CategoryTheory MonoidalCategory

namespace SatakeTheory.MainEquivalence

variable {𝒱 𝒟 : Type*} [Category* 𝒱] [Category* 𝒟] [MonoidalCategory 𝒟] {Φ : 𝒱 ⥤ 𝒟} {ι : Type*}
  {X Y Z : 𝒟} {x : ι → (X ⟶ X)} {y : ι → (Y ⟶ Y)} {z : ι → (Z ⟶ Z)}

variable (Φ x y) in
/-- An object with operators is a *multiple* of another one by a functor if it is its tensor product
with a value of the functor. -/
def IsMultipleBy : Prop :=
  ∃ (N : 𝒱) (e : X ≅ Φ.obj N ⊗ Y), ∀ r, x r ≫ e.hom = e.hom ≫ Φ.obj N ◁ y r

variable (Φ y) in
/-- An object is a multiple of itself by a monoidal functor. -/
theorem IsMultipleBy.refl [MonoidalCategory 𝒱] [Φ.Monoidal] : IsMultipleBy Φ y y :=
  ⟨𝟙_ 𝒱, (λ_ Y).symm ≪≫ whiskerRightIso (Functor.Monoidal.εIso Φ) Y, fun r => by
    simp [← whisker_exchange]⟩

/-- An isomorphic object is a multiple of the same objects. -/
theorem IsMultipleBy.of_iso_left (h : IsMultipleBy Φ y z) (i : X ≅ Y)
    (hi : ∀ r, x r ≫ i.hom = i.hom ≫ y r) : IsMultipleBy Φ x z := by
  obtain ⟨N, e, he⟩ := h
  exact ⟨N, i ≪≫ e, fun r => by simp [reassoc_of% hi r, he r]⟩

/-- The value of a functor at an isomorphic object is a multiple of the same objects. -/
theorem IsMultipleBy.of_map_iso {𝒞 : Type*} [Category* 𝒞] {S : 𝒞 ⥤ 𝒟} {A B : 𝒞} {a : ι → (A ⟶ A)}
    {b : ι → (B ⟶ B)} (h : IsMultipleBy Φ (fun r => S.map (b r)) z) (i : A ≅ B)
    (hi : ∀ r, a r ≫ i.hom = i.hom ≫ b r) : IsMultipleBy Φ (fun r => S.map (a r)) z :=
  h.of_iso_left (S.mapIso i) fun r => by
    simp only [Functor.mapIso_hom, ← Functor.map_comp, hi r]

/-- Multiples of an object are multiples of isomorphic ones. -/
theorem IsMultipleBy.of_iso_right (h : IsMultipleBy Φ x y) (i : Y ≅ Z)
    (hi : ∀ r, y r ≫ i.hom = i.hom ≫ z r) : IsMultipleBy Φ x z := by
  obtain ⟨N, e, he⟩ := h
  exact ⟨N, e ≪≫ whiskerLeftIso _ i, fun r => by
    simp [reassoc_of% he r, ← whiskerLeft_comp, hi r]⟩

/-- **Multiples of multiples.** -/
theorem IsMultipleBy.trans [MonoidalCategory 𝒱] [Φ.Monoidal] (h : IsMultipleBy Φ x y)
    (h' : IsMultipleBy Φ y z) : IsMultipleBy Φ x z := by
  obtain ⟨N, e, he⟩ := h
  obtain ⟨N', e', he'⟩ := h'
  refine ⟨N ⊗ N', e ≪≫ whiskerLeftIso _ e' ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (Functor.Monoidal.μIso Φ N N') Z, fun r => ?_⟩
  have h : Φ.obj N ◁ y r ≫ Φ.obj N ◁ e'.hom = Φ.obj N ◁ e'.hom ≫ Φ.obj N ◁ Φ.obj N' ◁ z r := by
    rw [← whiskerLeft_comp, he' r, whiskerLeft_comp]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc,
    reassoc_of% he r, reassoc_of% h, associator_inv_naturality_right_assoc, whisker_exchange]

/-- **Images of multiples** under a monoidal functor. -/
theorem IsMultipleBy.map {𝒱' 𝒟' : Type*} [Category* 𝒱'] [Category* 𝒟'] [MonoidalCategory 𝒟']
    {Φ' : 𝒱' ⥤ 𝒟'} (h : IsMultipleBy Φ x y) (Ψ : 𝒟 ⥤ 𝒟') [Ψ.Monoidal] {Θ : 𝒱 ⥤ 𝒱'}
    (i : Φ ⋙ Ψ ≅ Θ ⋙ Φ') :
    IsMultipleBy Φ' (fun r => Ψ.map (x r)) (fun r => Ψ.map (y r)) := by
  obtain ⟨N, e, he⟩ := h
  refine ⟨Θ.obj N, Ψ.mapIso e ≪≫ (Functor.Monoidal.μIso Ψ _ _).symm ≪≫
    whiskerRightIso (i.app N) _, fun r => ?_⟩
  have h : Ψ.map (x r) ≫ Ψ.map e.hom = Ψ.map e.hom ≫ Ψ.map (Φ.obj N ◁ y r) := by
    rw [← Ψ.map_comp, he r, Ψ.map_comp]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc,
    reassoc_of% h, Functor.Monoidal.μIso_inv, ← Functor.OplaxMonoidal.δ_natural_right_assoc,
    whisker_exchange, Functor.comp_obj]

end SatakeTheory.MainEquivalence
