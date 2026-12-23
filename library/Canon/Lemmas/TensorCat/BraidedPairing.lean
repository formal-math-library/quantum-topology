/-
Pairings and the loops of a braided module category.
-/
import Canon.TensorCat.BraidedModule

/-!
# Pairings and loops

The loop of a braided module category is trivial at the unit, and a pairing `x ⊗ y ⟶ 𝟙` after
the loop of `x` around an object is the pairing after the loop of `y`, run backwards and
conjugated by the braiding.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory MonoidalRightAction

namespace TensorCat.BraidedModuleCategory

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] [BraidedCategory A]
  {M : Type u₂} [Category.{v₂} M] [MonoidalRightAction A M]

/-- The automorphism of `(m ⊙ᵣ x) ⊙ᵣ 𝟙` is the identity. -/
theorem aut_action_tensorUnit (B : BraidedModuleCategory A M) (m : M) (x : A) :
    (B.aut (m ⊙ᵣ x) (𝟙_ A)).hom = 𝟙 _ := by
  have h1 := B.aut_tensor m x (𝟙_ A)
  have h2 := B.aut_naturality (𝟙 m) (ρ_ x).hom
  rw [id_actionHom, actionHom_rightUnitor] at h2
  have h3 : m ⊴ᵣ (β_ x (𝟙_ A)).hom ≫ m ⊴ᵣ (β_ (𝟙_ A) x).hom = 𝟙 _ := by
    rw [← actionHomRight_comp]
    simp
  rw [reassoc_of% h3] at h1
  rw [h1] at h2
  simp only [Category.assoc, Iso.inv_hom_id_assoc] at h2
  rw [← actionUnitIso_hom_naturality] at h2
  have h4 := (cancel_epi (αᵣ m x (𝟙_ A)).hom).1 h2
  rw [← Category.assoc] at h4
  have h5 := (cancel_mono (B.aut m x).hom).1 h4
  exact (cancel_mono (ρᵣ (m ⊙ᵣ x)).hom).1 (by rw [Category.id_comp]; exact h5.symm)

/-- The automorphism of `m ⊙ᵣ 𝟙` is the identity. -/
theorem aut_tensorUnit (B : BraidedModuleCategory A M) (m : M) : B.aut m (𝟙_ A) = Iso.refl _ := by
  ext
  have h := B.aut_naturality (ρᵣ[A] m).hom (𝟙 (𝟙_ A))
  rw [aut_action_tensorUnit, Category.id_comp] at h
  have hepi : Epi ((ρᵣ[A] m).hom ⊙ᵣₘ 𝟙 (𝟙_ A)) := by
    rw [actionHom_id]
    infer_instance
  exact (cancel_epi ((ρᵣ[A] m).hom ⊙ᵣₘ 𝟙 (𝟙_ A))).1 (by rw [h, Iso.refl_hom, Category.comp_id])

/-- The automorphism of `m ⊙ᵣ (x ⊗ y)` in terms of those of `m ⊙ᵣ x` and `m ⊙ᵣ y`:
`E_{m, x ⊗ y} = E_{m,x} ∘ σ_{x,y}⁻¹ ∘ E_{m,y} ∘ σ_{x,y}`. -/
theorem aut_tensor_eq_conj (B : BraidedModuleCategory A M) (m : M) (x y : A) :
    (B.aut m (x ⊗ y)).hom =
      m ⊴ᵣ (β_ x y).hom ≫ (αᵣ m y x).hom ≫ (B.aut m y).hom ⊵ᵣ x ≫ (αᵣ m y x).inv ≫
        m ⊴ᵣ (β_ x y).inv ≫ (αᵣ m x y).hom ≫ (B.aut m x).hom ⊵ᵣ y ≫ (αᵣ m x y).inv := by
  rw [B.aut_tensor, B.aut_action]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← actionHomRight_comp_assoc m (β_ y x).hom, Iso.hom_inv_id, actionHomRight_id,
    Category.id_comp]

/-- In a braided module category, carrying `y` past `x` to `m`, looping it backwards, carrying
it back and then pairing `x` with `y` is the same as looping `x` and pairing: the loop around
`m ⊙ (x ⊗ y)` is killed by a map to the unit. -/
theorem conj_inv_comp_pairing (E : BraidedModuleCategory A M) (m : M) {x y : A}
    (e : x ⊗ y ⟶ 𝟙_ A) :
    m ⊴ᵣ (β_ x y).hom ≫ (αᵣ m y x).hom ≫ (E.aut m y).inv ⊵ᵣ x ≫ (αᵣ m y x).inv ≫
        m ⊴ᵣ (β_ x y).inv ≫ m ⊴ᵣ e =
      (αᵣ m x y).hom ≫ (E.aut m x).hom ⊵ᵣ y ≫ (αᵣ m x y).inv ≫ m ⊴ᵣ e := by
  have hd : (E.aut m (x ⊗ y)).hom =
      m ⊴ᵣ (β_ x y).hom ≫ (αᵣ m y x).hom ≫ (E.aut m y).hom ⊵ᵣ x ≫ (αᵣ m y x).inv ≫
        m ⊴ᵣ (β_ x y).inv ≫ (αᵣ m x y).hom ≫ (E.aut m x).hom ⊵ᵣ y ≫ (αᵣ m x y).inv :=
    aut_tensor_eq_conj E m x y
  have hn : (E.aut m (x ⊗ y)).hom ≫ m ⊴ᵣ e = m ⊴ᵣ e := by
    have h := E.aut_naturality (𝟙 m) e
    rw [id_actionHom, aut_tensorUnit, Iso.refl_hom, Category.comp_id] at h
    exact h.symm
  have h₁ : m ⊴ᵣ (β_ x y).inv ≫ m ⊴ᵣ (β_ x y).hom = 𝟙 _ := by
    rw [← actionHomRight_comp, Iso.inv_hom_id, actionHomRight_id]
  have h₂ : (E.aut m y).inv ⊵ᵣ x ≫ (E.aut m y).hom ⊵ᵣ x = 𝟙 _ := by
    rw [← comp_actionHomLeft, Iso.inv_hom_id, id_actionHomLeft]
  have h₃ : m ⊴ᵣ (β_ x y).hom ≫ m ⊴ᵣ (β_ x y).inv = 𝟙 _ := by
    rw [← actionHomRight_comp, Iso.hom_inv_id, actionHomRight_id]
  conv_lhs => rw [← hn, hd]
  simp only [Category.assoc, reassoc_of% h₁, Iso.inv_hom_id_assoc, reassoc_of% h₂,
    reassoc_of% h₃]
  rw [Iso.hom_inv_id_assoc, reassoc_of% h₃]

end TensorCat.BraidedModuleCategory
