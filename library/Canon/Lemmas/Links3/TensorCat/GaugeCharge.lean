/-
The charges of the gauge theory of a finite group.
-/
import Canon.Lemmas.TensorCat.VecG.CharacterHalfBraiding
import Canon.TensorCat.DrinfeldCenter

/-!
# The charges of characters in the Drinfeld centre of graded vector spaces

A character `χ` of a group `G` gives an object of the Drinfeld centre of `Vec_G^ω`: the unit
object, which an object of degree `g` passes with the factor `χ g`.  The tensor product of two
such charges is the charge of the product of the characters.

* `TensorCat.VecG.charge`: the charge of a character.
* `TensorCat.VecG.chargeMul`: the isomorphism of the tensor product of two charges with the charge
  of the product of the characters.
* `TensorCat.VecG.chargeOne`: the isomorphism of the charge of the trivial character with the unit.
-/

universe v u

noncomputable section

namespace TensorCat.VecG

open CategoryTheory MonoidalCategory DrinfeldCenter

variable {k : Type u} [Field k] {G : Type v} [Group G] {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- The automorphism of a product of characters is the composite of their automorphisms. -/
theorem characterAut_hom_mul (χ χ' : G →* kˣ) (X : VecG k ω) :
    (characterAut (χ * χ') X).hom = (characterAut χ' X).hom ≫ (characterAut χ X).hom := by
  rw [characterAut, characterAut, characterAut, monoIso_hom, monoIso_hom, monoIso_hom,
    mono_comp_mono]
  exact mono_congr (fun _ => rfl) fun i => by simp [mul_comm]

/-- The automorphism of the trivial character is the identity. -/
theorem characterAut_hom_one (X : VecG k ω) : (characterAut (1 : G →* kˣ) X).hom = 𝟙 X :=
  (id_eq_mono X).symm

variable (ω) in
/-- The charge of a character `χ`: the unit object with the half-braiding that is `χ g` times the
unit isomorphisms in degree `g`. -/
def charge (χ : G →* kˣ) : DrinfeldCenter (VecG k ω) :=
  DrinfeldCenter.mk (𝟙_ (VecG k ω))
    { β := fun U => λ_ U ≪≫ characterAut χ U ≪≫ (ρ_ U).symm
      monoidal := fun U U' => by
        simp only [Iso.trans_hom, Iso.symm_hom, characterAut_hom_tensor, tensorHom_def,
          comp_whiskerRight, whiskerLeft_comp, Category.assoc]
        monoidal
      naturality := fun {U U'} f => by
        simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
        rw [leftUnitor_naturality_assoc, reassoc_of% characterAut_hom_naturality χ f,
          rightUnitor_inv_naturality] }

/-- The half-braiding of a charge is the automorphism of the character between unit
isomorphisms. -/
theorem halfBraiding_charge_hom (χ : G →* kˣ) (U : VecG k ω) :
    (halfBraiding (charge ω χ) U).hom = (λ_ U).hom ≫ (characterAut χ U).hom ≫ (ρ_ U).inv :=
  rfl

/-- An object of degree `g` passes the charge of `χ` with the factor `χ g`. -/
theorem halfBraiding_charge_single (χ : G →* kˣ) (g : G) :
    (halfBraiding (charge ω χ) (single k ω g)).hom =
      ((χ g : kˣ) : k) • ((λ_ (single k ω g)).hom ≫ (ρ_ (single k ω g)).inv) := by
  rw [halfBraiding_charge_hom, characterAut_hom_of_iso_single χ (Iso.refl _), Linear.smul_comp,
    Linear.comp_smul, Category.id_comp]

variable (ω) in
/-- The tensor product of two charges is the charge of the product of the characters, by the unit
isomorphism. -/
def chargeMul {χ χ' χ'' : G →* kˣ} (h : χ * χ' = χ'') :
    charge ω χ ⊗ charge ω χ' ≅ charge ω χ'' where
  hom := homMk (λ_ (𝟙_ (VecG k ω))).hom fun U => by
    rw [halfBraiding_tensorObj, halfBraiding_charge_hom, halfBraiding_charge_hom,
      halfBraiding_charge_hom, ← h, characterAut_hom_mul]
    change (λ_ (𝟙_ (VecG k ω))).hom ▷ U ≫ _ = (_ ≫ 𝟙_ _ ◁ _ ≫ _ ≫ _ ▷ 𝟙_ _ ≫ _) ≫ _
    monoidal
  inv := homMk (λ_ (𝟙_ (VecG k ω))).inv fun U => by
    rw [halfBraiding_tensorObj, halfBraiding_charge_hom, halfBraiding_charge_hom,
      halfBraiding_charge_hom, ← h, characterAut_hom_mul]
    change (λ_ (𝟙_ (VecG k ω))).inv ▷ U ≫ (_ ≫ 𝟙_ _ ◁ _ ≫ _ ≫ _ ▷ 𝟙_ _ ≫ _) = _
    monoidal
  hom_inv_id := DrinfeldCenter.hom_ext (λ_ (𝟙_ (VecG k ω))).hom_inv_id
  inv_hom_id := DrinfeldCenter.hom_ext (λ_ (𝟙_ (VecG k ω))).inv_hom_id

variable (k ω) in
/-- The charge of the trivial character is the unit object of the centre. -/
def chargeOne : charge ω (1 : G →* kˣ) ≅ 𝟙_ (DrinfeldCenter (VecG k ω)) where
  hom := homMk (𝟙 (𝟙_ (VecG k ω))) fun U => by
    rw [halfBraiding_charge_hom, characterAut_hom_one, halfBraiding_unit]
    change 𝟙 (𝟙_ (VecG k ω)) ▷ U ≫ (λ_ U).hom ≫ (ρ_ U).inv = _ ≫ U ◁ 𝟙 (𝟙_ (VecG k ω))
    monoidal
  inv := homMk (𝟙 (𝟙_ (VecG k ω))) fun U => by
    rw [halfBraiding_charge_hom, characterAut_hom_one, halfBraiding_unit]
    change 𝟙 (𝟙_ (VecG k ω)) ▷ U ≫ _ = ((λ_ U).hom ≫ (ρ_ U).inv) ≫ U ◁ 𝟙 (𝟙_ (VecG k ω))
    monoidal
  hom_inv_id := DrinfeldCenter.hom_ext (Category.id_comp _)
  inv_hom_id := DrinfeldCenter.hom_ext (Category.id_comp _)

end TensorCat.VecG
