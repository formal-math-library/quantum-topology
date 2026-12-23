import Canon.Lemmas.TensorCat.CyclicAlgebra
import Canon.Lemmas.TensorCat.ExactPairingSum

/-!
# The pairing of a two-summand algebra

For an object `z` with an isomorphism `u : z ⊗ z ≅ 𝟙` that agrees with itself on the two ways of
contracting `z ⊗ z ⊗ z`, the algebra `𝟙 ⊕ z` in which the square of the generator is given by `u`
pairs with itself non-degenerately by its multiplication followed by the projection to `𝟙`.

## Main results

* `TensorCat.CyclicAlgebra.squareMap`: the relation of the algebra.
* `TensorCat.CyclicAlgebra.exists_exactPairing_obj_one`: the self-duality.
-/

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory BraidRep FrobeniusSchur

namespace TensorCat.CyclicAlgebra

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The morphism on the second tensor power given by a morphism `z ⊗ z ⟶ 𝟙`. -/
def squareMap (z : C) (f : z ⊗ z ⟶ 𝟙_ C) : tensorPow z 2 ⟶ 𝟙_ C :=
  z ◁ (ρ_ z).hom ≫ f

variable {z : C}

/-- The morphism on the second tensor power is central when the two contractions agree. -/
theorem squareMap_central {f : z ⊗ z ⟶ 𝟙_ C}
    (hf : f ▷ z ≫ (λ_ z).hom = (α_ z z z).hom ≫ z ◁ f ≫ (ρ_ z).hom) :
    squareMap z f ▷ z ≫ (λ_ z).hom =
      (tensorPowShift z 2).hom ≫ z ◁ squareMap z f ≫ (ρ_ z).hom := by
  change (z ◁ (ρ_ z).hom ≫ f) ▷ z ≫ (λ_ z).hom =
    ((α_ z (z ⊗ 𝟙_ C) z).hom ≫ z ◁ ((α_ z (𝟙_ C) z).hom ≫ z ◁ ((λ_ z).hom ≫ (ρ_ z).inv))) ≫
      z ◁ (z ◁ (ρ_ z).hom ≫ f) ≫ (ρ_ z).hom
  rw [comp_whiskerRight, Category.assoc, hf]
  monoidal

variable [Preadditive C] [MonoidalPreadditive C] [HasFiniteBiproducts C]

/-- The multiplication of `𝟙 ⊕ z` followed by the projection to `𝟙` is a non-degenerate
pairing. -/
theorem exists_exactPairing_obj_one (u : z ⊗ z ≅ 𝟙_ C)
    (hu : u.hom ▷ z ≫ (λ_ z).hom = (α_ z z z).hom ≫ z ◁ u.hom ≫ (ρ_ z).hom) :
    ∃ P : ExactPairing (obj z 1) (obj z 1),
      @ExactPairing.evaluation C _ _ (obj z 1) (obj z 1) P =
        mul z 1 (squareMap z u.hom) ≫ proj z 1 0 := by
  let φ := squareMap z u.hom
  let T : Bool → C := fun b => bif b then z else 𝟙_ C
  let i₀ : 𝟙_ C ⟶ obj z 1 := incl z 1 0
  let p₀ : obj z 1 ⟶ 𝟙_ C := proj z 1 0
  let i₁ : z ⊗ 𝟙_ C ⟶ obj z 1 := incl z 1 1
  let p₁ : obj z 1 ⟶ z ⊗ 𝟙_ C := proj z 1 1
  have h00 : i₀ ≫ p₀ = 𝟙 _ := incl_proj_self z 1 0
  have h11 : i₁ ≫ p₁ = 𝟙 _ := incl_proj_self z 1 1
  have h01 : i₀ ≫ p₁ = 0 := incl_proj_ne z 1 (by decide)
  have h10 : i₁ ≫ p₀ = 0 := incl_proj_ne z 1 (by decide)
  have htot : p₀ ≫ i₀ + p₁ ≫ i₁ = 𝟙 (obj z 1) :=
    (Fin.sum_univ_two fun j => proj z 1 j ≫ incl z 1 j).symm.trans (sum_proj_incl z 1)
  let Pz : ExactPairing z z :=
    { coevaluation' := u.inv
      evaluation' := u.hom
      coevaluation_evaluation' := by
        have h : u.hom ▷ z = (α_ z z z).hom ≫ z ◁ u.hom ≫ (ρ_ z).hom ≫ (λ_ z).inv := by
          rw [← cancel_mono (λ_ z).hom, hu]
          simp
        rw [h, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
          MonoidalCategory.whiskerLeft_id, Category.id_comp]
      evaluation_coevaluation' := by
        have h : (α_ z z z).hom ≫ z ◁ u.hom = u.hom ▷ z ≫ (λ_ z).hom ≫ (ρ_ z).inv := by
          rw [reassoc_of% hu, Iso.hom_inv_id, Category.comp_id]
        rw [h, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp] }
  let _ : ∀ b, ExactPairing (T b) (T b) := fun b =>
    match b with
    | true => Pz
    | false => exactPairingUnit
  let i : ∀ b, T b ⟶ obj z 1 := fun b =>
    match b with
    | true => (ρ_ z).inv ≫ i₁
    | false => i₀
  let q : ∀ b, obj z 1 ⟶ T b := fun b =>
    match b with
    | true => p₁ ≫ (ρ_ z).hom
    | false => p₀
  have hiq : ∀ b, i b ≫ q b = 𝟙 _ := by
    rintro (_ | _)
    · exact h00
    · exact (show ((ρ_ z).inv ≫ i₁) ≫ p₁ ≫ (ρ_ z).hom = 𝟙 z by
        rw [Category.assoc, reassoc_of% h11, Iso.inv_hom_id])
  have hiq0 : ∀ b b', b ≠ b' → i b ≫ q b' = 0 := by
    rintro (_ | _) (_ | _) h
    · exact absurd rfl h
    · exact (show i₀ ≫ p₁ ≫ (ρ_ z).hom = 0 by rw [reassoc_of% h01, zero_comp])
    · exact (show ((ρ_ z).inv ≫ i₁) ≫ p₀ = 0 by rw [Category.assoc, h10, comp_zero])
    · exact absurd rfl h
  have hqi : ∑ b, q b ≫ i b = 𝟙 (obj z 1) := by
    rw [Fintype.sum_bool]
    change (p₁ ≫ (ρ_ z).hom) ≫ (ρ_ z).inv ≫ i₁ + p₀ ≫ i₀ = _
    rw [Category.assoc, Iso.hom_inv_id_assoc, add_comm, htot]
  refine ⟨exactPairingOfSum i q i q hiq hiq0 hqi hiq hiq0 hqi, ?_⟩
  change sumEvaluation q q = mul z 1 φ ≫ p₀
  have hone : i₀ ▷ obj z 1 ≫ mul z 1 φ = (λ_ (obj z 1)).hom := unit_whiskerRight_mul z 1 φ
  have hgen : i₁ ▷ obj z 1 ≫ mul z 1 φ =
      (α_ z (𝟙_ C) (obj z 1)).hom ≫ z ◁ (λ_ (obj z 1)).hom ≫ shift z 1 φ :=
    incl_whiskerRight_mul z 1 φ 1
  have hw0 : z ◁ i₀ ≫ shift z 1 φ = i₁ :=
    (whiskerLeft_incl_shift z 1 φ 0).trans (shiftComp_castSucc z 1 φ 0)
  have hw1 : z ◁ i₁ ≫ shift z 1 φ = (z ◁ (ρ_ z).hom ≫ u.hom) ≫ i₀ :=
    (whiskerLeft_incl_shift z 1 φ 1).trans (shiftComp_last z 1 φ)
  have hs : shift z 1 φ ≫ p₀ = z ◁ p₁ ≫ z ◁ (ρ_ z).hom ≫ u.hom := by
    refine hom_ext_whiskerLeft z 1 fun j => ?_
    fin_cases j
    · change z ◁ i₀ ≫ _ = z ◁ i₀ ≫ _
      rw [reassoc_of% hw0, h10, ← MonoidalCategory.whiskerLeft_comp_assoc, h01,
        MonoidalPreadditive.whiskerLeft_zero, zero_comp]
    · change z ◁ i₁ ≫ _ = z ◁ i₁ ≫ _
      rw [reassoc_of% hw1, h00, Category.comp_id, ← MonoidalCategory.whiskerLeft_comp_assoc, h11,
        MonoidalCategory.whiskerLeft_id, Category.id_comp]
  have key : ∀ w : obj z 1 ⊗ obj z 1 ⟶ 𝟙_ C,
      w = p₀ ▷ obj z 1 ≫ i₀ ▷ obj z 1 ≫ w + p₁ ▷ obj z 1 ≫ i₁ ▷ obj z 1 ≫ w := fun w => by
    rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, ← Preadditive.add_comp,
      ← MonoidalPreadditive.add_whiskerRight, htot, id_whiskerRight, Category.id_comp]
  rw [key (mul z 1 φ ≫ p₀), reassoc_of% hone, reassoc_of% hgen, hs, sumEvaluation,
    Fintype.sum_bool, add_comm]
  change (p₀ ⊗ₘ p₀) ≫ (ρ_ (𝟙_ C)).hom + ((p₁ ≫ (ρ_ z).hom) ⊗ₘ (p₁ ≫ (ρ_ z).hom)) ≫ u.hom = _
  congr 1
  · rw [tensorHom_def, Category.assoc, ← unitors_equal, leftUnitor_naturality]
  · simp only [tensorHom_def]
    monoidal

/-- The product of the generator of `𝟙 ⊕ z` with itself. -/
theorem gen_tensor_gen_mul (f : z ⊗ z ⟶ 𝟙_ C) :
    ((ρ_ z).inv ≫ incl z 1 1) ▷ z ≫
        obj z 1 ◁ ((ρ_ z).inv ≫ incl z 1 1) ≫ mul z 1 (squareMap z f) =
      f ≫ incl z 1 0 := by
  let i₀ : 𝟙_ C ⟶ obj z 1 := incl z 1 0
  let i₁ : z ⊗ 𝟙_ C ⟶ obj z 1 := incl z 1 1
  have hgen : i₁ ▷ obj z 1 ≫ mul z 1 (squareMap z f) =
      (α_ z (𝟙_ C) (obj z 1)).hom ≫ z ◁ (λ_ (obj z 1)).hom ≫ shift z 1 (squareMap z f) :=
    incl_whiskerRight_mul z 1 (squareMap z f) 1
  have hw1 : z ◁ i₁ ≫ shift z 1 (squareMap z f) = (z ◁ (ρ_ z).hom ≫ f) ≫ i₀ :=
    (whiskerLeft_incl_shift z 1 (squareMap z f) 1).trans (shiftComp_last z 1 (squareMap z f))
  change ((ρ_ z).inv ≫ i₁) ▷ z ≫ obj z 1 ◁ ((ρ_ z).inv ≫ i₁) ≫ _ = f ≫ i₀
  rw [← whisker_exchange_assoc, comp_whiskerRight, Category.assoc, hgen, triangle_assoc,
    ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, hw1, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]

end TensorCat.CyclicAlgebra
