import Canon.Lemmas.TensorCat.VecG.CharacterPivotal
import Mathlib.CategoryTheory.Monoidal.Center
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Half-braidings of the unit object of graded vector spaces

A character `χ` of a group `G` gives a half-braiding on the unit object of the category
`Vec_G^ω` of graded vector spaces: the unit isomorphisms times `χ g` on the objects of degree
`g`. With it the unit object is the object of the Drinfeld centre that corresponds to the
one-dimensional representation `χ` of `G`.

## Main statements

* `TensorCat.VecG.exists_halfBraiding_unit`: the half-braiding of a character.
* `TensorCat.VecG.halfBraiding_unit_hom_of_iso_single`: a half-braiding of the unit object
  that is a scalar on the one-dimensional object of degree `g` is the same scalar on every
  object isomorphic to it.
-/

universe v u

namespace TensorCat

namespace VecG

open CategoryTheory MonoidalCategory

variable {k : Type u} [Field k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- On an object isomorphic to the one-dimensional object of degree `g` the automorphism of a
character `χ` is the scalar `χ g`. -/
theorem characterAut_hom_of_iso_single (χ : G →* kˣ) {X : VecG k ω} {g : G}
    (e : X ≅ single k ω g) :
    (characterAut χ X).hom = ((χ g : kˣ) : k) • 𝟙 X := by
  have h1 : (characterAut χ (single k ω g)).hom = ((χ g : kˣ) : k) • 𝟙 (single k ω g) :=
    hom_ext fun i j => by
      rw [mat_characterAut_hom, mat_smul_apply, mat_id_apply]
      split_ifs <;> simp
  have h := characterAut_hom_naturality χ e.hom
  rw [h1, Linear.comp_smul, Category.comp_id] at h
  rw [← cancel_mono e.hom, ← h, Linear.smul_comp, Category.id_comp]

/-- **The half-braiding of a character.**  For a character `χ` of `G` the unit object of
`Vec_G^ω` has a half-braiding that is `χ g` times the unit isomorphisms on the one-dimensional
object of degree `g`. -/
theorem exists_halfBraiding_unit (χ : G →* kˣ) :
    ∃ β : HalfBraiding (𝟙_ (VecG k ω)), ∀ g : G,
      (β.β (single k ω g)).hom =
        ((χ g : kˣ) : k) • ((λ_ (single k ω g)).hom ≫ (ρ_ (single k ω g)).inv) := by
  refine ⟨{ β := fun U => λ_ U ≪≫ characterAut χ U ≪≫ (ρ_ U).symm
            monoidal := fun U U' => ?_
            naturality := fun {U U'} f => ?_ }, fun g => ?_⟩
  · simp only [Iso.trans_hom, Iso.symm_hom, characterAut_hom_tensor, tensorHom_def,
      comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    monoidal
  · simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [leftUnitor_naturality_assoc, reassoc_of% characterAut_hom_naturality χ f,
      rightUnitor_inv_naturality]
  · simp only [Iso.trans_hom, Iso.symm_hom]
    rw [characterAut_hom_of_iso_single χ (Iso.refl _), Linear.smul_comp, Linear.comp_smul,
      Category.id_comp]

/-- A half-braiding of the unit object of `Vec_G^ω` that is the scalar `c` times the unit
isomorphisms on the one-dimensional object of degree `g` is `c` times the unit isomorphisms on
every object isomorphic to it. -/
theorem halfBraiding_unit_hom_of_iso_single (β : HalfBraiding (𝟙_ (VecG k ω))) {g : G} {c : k}
    (hβ : (β.β (single k ω g)).hom = c • ((λ_ (single k ω g)).hom ≫ (ρ_ (single k ω g)).inv))
    {X : VecG k ω} (e : X ≅ single k ω g) :
    (β.β X).hom = c • ((λ_ X).hom ≫ (ρ_ X).inv) := by
  have hn := β.naturality e.hom
  rw [hβ, Linear.comp_smul, leftUnitor_naturality_assoc, rightUnitor_inv_naturality] at hn
  rw [← cancel_mono (e.hom ▷ 𝟙_ (VecG k ω)), ← hn, Linear.smul_comp, Category.assoc]

/-- The inverse of a half-braiding of the unit object of `Vec_G^ω` that is the unit `c` times
the unit isomorphisms on the one-dimensional object of degree `g` is `c⁻¹` times the unit
isomorphisms on every object isomorphic to it. -/
theorem halfBraiding_unit_inv_of_iso_single (β : HalfBraiding (𝟙_ (VecG k ω))) {g : G} {c : kˣ}
    (hβ : (β.β (single k ω g)).hom =
      (c : k) • ((λ_ (single k ω g)).hom ≫ (ρ_ (single k ω g)).inv))
    {X : VecG k ω} (e : X ≅ single k ω g) :
    (β.β X).inv = ((c⁻¹ : kˣ) : k) • ((ρ_ X).hom ≫ (λ_ X).inv) := by
  rw [← cancel_epi (β.β X).hom, Iso.hom_inv_id, halfBraiding_unit_hom_of_iso_single β hβ e,
    Linear.smul_comp, Linear.comp_smul, smul_smul, ← Units.val_mul, mul_inv_cancel,
    Units.val_one, one_smul, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id]

end VecG

end TensorCat
