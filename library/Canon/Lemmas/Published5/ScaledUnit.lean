/-
Unit isomorphisms times a scalar.
-/
import Canon.Lemmas.Published5.UnitIso

/-!
# Unit isomorphisms times a scalar

* `Published5.isInducedIso_scaledRefl`: the identities of the tensor products of `C`, times a scalar,
  are still isomorphisms of bimodule functors.
* `Published5.leftUnitor_inv_scaledRefl_ne`: times `-1`, the left unit constraint of the unit object
  is not the right one.
-/

noncomputable section

namespace Published5

open CategoryTheory MonoidalCategory TensorCat FinBimodCat

universe w v u

variable {k : Type w} [Field k]

/-- The identity times a scalar. -/
def scaledRefl {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A] (r : kˣ) (x : A) :
    x ≅ x where
  hom := (r : k) • 𝟙 x
  inv := ((r⁻¹ : kˣ) : k) • 𝟙 x
  hom_inv_id := by simp [Linear.comp_smul, smul_smul]
  inv_hom_id := by simp [Linear.comp_smul, smul_smul]

/-- Multiplied by a scalar, the identities of the tensor products of `C` are isomorphisms of
bimodule functors. -/
theorem isInducedIso_scaledRefl (C : FinTensorCat.{w, v, u} k) (r : kˣ) :
    (Composite.leftUnit (regular C)).IsInducedIso (Composite.leftUnit (regular C)) (𝟙 _) (𝟙 _) (𝟙 _)
      fun (c : C.carrier) (x : C.carrier) => scaledRefl r (c ⊗ x) := by
  refine (isInducedIso_leftUnit_iff _).2 ⟨fun {c c'} {x x' : C.carrier} f u => ?_,
    fun c b (x : C.carrier) => ?_, fun a c (x : C.carrier) => ?_, fun c (x : C.carrier) b => ?_⟩
  · change (f ▷ x ≫ c' ◁ u) ≫ ((r : k) • 𝟙 (c' ⊗ x')) = ((r : k) • 𝟙 (c ⊗ x)) ≫ f ▷ x ≫ c' ◁ u
    simp [Linear.comp_smul, Linear.smul_comp]
  · change (α_ c b x).hom ≫ ((r : k) • 𝟙 (c ⊗ b ⊗ x)) =
      ((r : k) • 𝟙 ((c ⊗ b) ⊗ x)) ≫ 𝟙 (c ⊗ b) ▷ x ≫ (α_ c b x).hom
    simp [Linear.comp_smul, Linear.smul_comp]
  · change (α_ a c x).hom ≫ a ◁ ((r : k) • 𝟙 (c ⊗ x)) =
      ((r : k) • 𝟙 ((a ⊗ c) ⊗ x)) ≫ 𝟙 (a ⊗ c) ▷ x ≫ (α_ a c x).hom
    simp [Linear.comp_smul, Linear.smul_comp]
  · change (α_ c x b).inv ≫ ((r : k) • 𝟙 (c ⊗ x)) ▷ b =
      ((r : k) • 𝟙 (c ⊗ x ⊗ b)) ≫ (α_ c x b).inv
    simp [Linear.comp_smul, Linear.smul_comp]

/-- Multiplied by `-1`, the left unit constraint of the unit object differs from the right one. -/
theorem leftUnitor_inv_scaledRefl_ne [NeZero (2 : k)] (A : Type u) [Category.{v} A]
    [MonoidalCategory A] [Preadditive A] [Linear k A] [Simple (𝟙_ A)] :
    (λ_ (𝟙_ A)).inv ≫ (scaledRefl (-1 : kˣ) (𝟙_ A ⊗ 𝟙_ A)).hom ≠ (ρ_ (𝟙_ A)).inv ≫ 𝟙 _ := by
  intro h
  change (λ_ (𝟙_ A)).inv ≫ (((-1 : kˣ) : k) • 𝟙 (𝟙_ A ⊗ 𝟙_ A)) = _ at h
  rw [← unitors_inv_equal, Category.comp_id, Units.val_neg, Units.val_one, neg_smul, one_smul,
    Preadditive.comp_neg, Category.comp_id, neg_eq_iff_add_eq_zero, ← two_smul k] at h
  exact id_nonzero (𝟙_ A) (by
    rw [← (λ_ (𝟙_ A)).inv_hom_id, (smul_eq_zero.1 h).resolve_left two_ne_zero, Limits.zero_comp])

end Published5

end
