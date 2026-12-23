import Canon.Lemmas.TensorCat.SVec
import Canon.TensorCat.DrinfeldCenter
import Mathlib.CategoryTheory.Monoidal.Center
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The unit object of `sVec` with the parity half-braiding

The parity involutions of super vector spaces form a monoidal natural automorphism of the
identity functor.  They give a half-braiding on the unit object of `SVec` that differs from
the braiding, so the functor from `SVec` to its Drinfeld centre is not essentially surjective.

* `TensorCat.SVec.parityHalfBraiding`: the half-braiding, and
  `TensorCat.SVec.parityHalfBraiding_fermion_ne`: it is not the braiding at the fermion.
* `TensorCat.DrinfeldCenter.isEmpty_mk_unit_iso_unit`: in any braided category, the unit object
  with a half-braiding other than the braiding is not the unit object of the Drinfeld centre.
* `TensorCat.DrinfeldCenter.exists_invertible_boson_sVec`: the unit object of `SVec` with the
  parity half-braiding is an invertible boson of the Drinfeld centre of `SVec`, other than the
  unit object.
-/

noncomputable section

namespace TensorCat

namespace SVec

open CategoryTheory MonoidalCategory

/-- The parity involution of a super vector space, as an isomorphism. -/
def parityIso (X : SVec.1) : X ≅ X where
  hom := parity X
  inv := parity X
  hom_inv_id := parity_comp_parity X
  inv_hom_id := parity_comp_parity X

/-- The half-braiding `𝟙 ⊗ U ≅ U ≅ U ≅ U ⊗ 𝟙` on the unit object of `SVec` whose middle
isomorphism is the parity involution of `U`. -/
def parityHalfBraiding : HalfBraiding (𝟙_ SVec.1) where
  β U := λ_ U ≪≫ parityIso U ≪≫ (ρ_ U).symm
  monoidal U U' := by
    change (λ_ (U ⊗ U')).hom ≫ parity (U ⊗ U') ≫ (ρ_ (U ⊗ U')).inv =
      (α_ _ _ _).inv ≫ ((λ_ U).hom ≫ parity U ≫ (ρ_ U).inv) ▷ U' ≫ (α_ _ _ _).hom ≫
        U ◁ ((λ_ U').hom ≫ parity U' ≫ (ρ_ U').inv) ≫ (α_ _ _ _).inv
    rw [parity_tensor, MonoidalCategory.tensorHom_def]
    monoidal
  naturality {U U'} f := by
    change 𝟙_ SVec.1 ◁ f ≫ (λ_ U').hom ≫ parity U' ≫ (ρ_ U').inv =
      ((λ_ U).hom ≫ parity U ≫ (ρ_ U).inv) ≫ f ▷ 𝟙_ SVec.1
    rw [leftUnitor_naturality_assoc, ← reassoc_of% (parity_naturality f), Category.assoc,
      Category.assoc, rightUnitor_inv_naturality]

end SVec

open CategoryTheory MonoidalCategory

universe v u

section UnitObject

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]

/-- The unit object of a braided category with a half-braiding other than the braiding is not
isomorphic, in the Drinfeld centre, to the unit object of the centre. -/
theorem DrinfeldCenter.isEmpty_mk_unit_iso_unit (b : HalfBraiding (𝟙_ B)) (U : B)
    (hb : (b.β U).hom ≠ (β_ (𝟙_ B) U).hom) :
    IsEmpty (DrinfeldCenter.mk (𝟙_ B) b ≅ 𝟙_ (DrinfeldCenter B)) := by
  refine ⟨fun g => hb ?_⟩
  have hiso : IsIso ((DrinfeldCenter.forget B).map g.inv) := inferInstance
  have h1 := DrinfeldCenter.halfBraiding_comm g.inv U
  rw [DrinfeldCenter.halfBraiding_mk, DrinfeldCenter.halfBraiding_unit] at h1
  have h2 : (DrinfeldCenter.forget B).map g.inv ▷ U ≫ (β_ (𝟙_ B) U).hom =
      (β_ (𝟙_ B) U).hom ≫ U ◁ (DrinfeldCenter.forget B).map g.inv :=
    BraidedCategory.braiding_naturality_left ((DrinfeldCenter.forget B).map g.inv) U
  have h3 : (λ_ U ≪≫ (ρ_ U).symm).hom = (β_ (𝟙_ B) U).hom := by
    rw [braiding_tensorUnit_left]
    rfl
  rw [h3] at h1
  have : Epi ((DrinfeldCenter.forget B).map g.inv ▷ U) := inferInstance
  exact (cancel_epi ((DrinfeldCenter.forget B).map g.inv ▷ U)).1 (h1.trans h2.symm)

end UnitObject

/-- The parity half-braiding of the unit object of `sVec` differs from the braiding at the
fermion, where it is `-1`. -/
theorem SVec.parityHalfBraiding_fermion_ne :
    (SVec.parityHalfBraiding.β SVec.fermion).hom ≠ (β_ (𝟙_ SVec.1) SVec.fermion).hom := by
  intro h
  have h1 : (λ_ SVec.fermion).hom ≫ SVec.parity SVec.fermion ≫ (ρ_ SVec.fermion).inv =
      (λ_ SVec.fermion).hom ≫ (ρ_ SVec.fermion).inv := by
    rw [← braiding_tensorUnit_left]
    exact h
  rw [SVec.parity_fermion, Preadditive.neg_comp, Preadditive.comp_neg, Category.id_comp] at h1
  have h2 : (λ_ SVec.fermion).hom ≫ (ρ_ SVec.fermion).inv = 0 := by
    have h3 : (2 : ℂ) • ((λ_ SVec.fermion).hom ≫ (ρ_ SVec.fermion).inv) = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← h1]
      exact neg_add_cancel _
    exact (smul_eq_zero.1 h3).resolve_left two_ne_zero
  apply id_nonzero SVec.fermion
  rw [← cancel_epi (λ_ SVec.fermion).hom, ← cancel_mono (ρ_ SVec.fermion).inv, Category.comp_id,
    h2, Limits.comp_zero, Limits.zero_comp]

/-- The Drinfeld centre of `sVec` contains an invertible boson other than the unit object: the
unit object of `sVec` with the half-braiding by the parity involutions.  Its tensor square is
the unit object of the centre, its braiding with itself is the identity, and it is not
isomorphic to the unit object of the centre. -/
theorem DrinfeldCenter.exists_invertible_boson_sVec :
    ∃ Y : DrinfeldCenter SVec.1, Nonempty (Y ⊗ Y ≅ 𝟙_ _) ∧ IsEmpty (Y ≅ 𝟙_ _) ∧
      (β_ Y Y).hom = 𝟙 (Y ⊗ Y) := by
  refine ⟨DrinfeldCenter.mk (𝟙_ SVec.1) SVec.parityHalfBraiding, ?_,
    DrinfeldCenter.isEmpty_mk_unit_iso_unit _ SVec.fermion SVec.parityHalfBraiding_fermion_ne, ?_⟩
  · have hM : ∀ U : SVec.1, (λ_ U).inv ≫ 𝟙_ SVec.1 ◁ (ρ_ U).inv ≫ (α_ _ _ _).inv ≫
        (λ_ U).hom ▷ 𝟙_ SVec.1 ≫ (ρ_ U).hom = 𝟙 U := fun U => by monoidal
    have key : ∀ U : SVec.1,
        (α_ (𝟙_ SVec.1) (𝟙_ SVec.1) U).hom ≫
          𝟙_ SVec.1 ◁ ((λ_ U).hom ≫ SVec.parity U ≫ (ρ_ U).inv) ≫ (α_ _ _ _).inv ≫
          ((λ_ U).hom ≫ SVec.parity U ≫ (ρ_ U).inv) ▷ 𝟙_ SVec.1 ≫ (α_ _ _ _).hom ≫
          U ◁ (λ_ (𝟙_ SVec.1)).hom =
        (λ_ (𝟙_ SVec.1)).hom ▷ U ≫ (λ_ U).hom ≫ (ρ_ U).inv := by
      intro U
      rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
        MonoidalCategory.comp_whiskerRight, MonoidalCategory.comp_whiskerRight,
        MonoidalCategory.id_whiskerLeft (SVec.parity U),
        MonoidalCategory.whiskerRight_id (SVec.parity U)]
      simp only [Category.assoc]
      rw [reassoc_of% (hM U), reassoc_of% (SVec.parity_comp_parity U)]
      monoidal
    refine ⟨⟨DrinfeldCenter.homMk (λ_ (𝟙_ SVec.1)).hom fun U => (key U).symm,
      DrinfeldCenter.homMk (λ_ (𝟙_ SVec.1)).inv fun U => ?_, ?_, ?_⟩⟩
    · have h := key U
      change (λ_ (𝟙_ SVec.1)).inv ▷ U ≫ (α_ (𝟙_ SVec.1) (𝟙_ SVec.1) U).hom ≫
          𝟙_ SVec.1 ◁ ((λ_ U).hom ≫ SVec.parity U ≫ (ρ_ U).inv) ≫ (α_ _ _ _).inv ≫
          ((λ_ U).hom ≫ SVec.parity U ≫ (ρ_ U).inv) ▷ 𝟙_ SVec.1 ≫ (α_ _ _ _).hom =
        ((λ_ U).hom ≫ (ρ_ U).inv) ≫ U ◁ (λ_ (𝟙_ SVec.1)).inv
      rw [← cancel_mono (U ◁ (λ_ (𝟙_ SVec.1)).hom)]
      simp only [Category.assoc]
      rw [h, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
        MonoidalCategory.whiskerLeft_id, Category.comp_id, ← comp_whiskerRight_assoc,
        Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
    · apply DrinfeldCenter.hom_ext
      change (λ_ (𝟙_ SVec.1)).hom ≫ (λ_ (𝟙_ SVec.1)).inv = 𝟙 (𝟙_ SVec.1 ⊗ 𝟙_ SVec.1)
      exact (λ_ (𝟙_ SVec.1)).hom_inv_id
    · apply DrinfeldCenter.hom_ext
      change (λ_ (𝟙_ SVec.1)).inv ≫ (λ_ (𝟙_ SVec.1)).hom = 𝟙 (𝟙_ SVec.1)
      exact (λ_ (𝟙_ SVec.1)).inv_hom_id
  · apply DrinfeldCenter.hom_ext
    change (λ_ (𝟙_ SVec.1)).hom ≫ SVec.parity (𝟙_ SVec.1) ≫ (ρ_ (𝟙_ SVec.1)).inv =
      𝟙 (𝟙_ SVec.1 ⊗ 𝟙_ SVec.1)
    rw [SVec.parity_unit, Category.id_comp, unitors_equal, Iso.hom_inv_id]

end TensorCat
