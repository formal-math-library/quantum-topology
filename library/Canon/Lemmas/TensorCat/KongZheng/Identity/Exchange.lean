/-
The exchange that compares the two tensorators on the identity bimodule.
-/
import Canon.Lemmas.TensorCat.KongZheng.Identity.CentralIso

/-!
# The exchange between the two tensorators

For `b` central, moving `b` past `(a' ⊗ 1) ⊗ b'` and back past `a'` leaves the inverse
half-braiding of `b` at `b'`.

* `TensorCat.RegularEnd.tensorator_exchange`.
-/

noncomputable section

namespace TensorCat.RegularEnd

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The inverse half-braiding at `(a' ⊗ 1) ⊗ b'`, after removing the unit. -/
theorem halfBraiding_inv_unit (b : DrinfeldCenter C) (a' b' : C) :
    (DrinfeldCenter.halfBraiding b ((a' ⊗ 𝟙_ C) ⊗ b')).inv ≫
        (DrinfeldCenter.forget C).obj b ◁ ((ρ_ a').hom ▷ b') =
      ((ρ_ a').hom ▷ b') ▷ (DrinfeldCenter.forget C).obj b ≫ (α_ _ _ _).hom ≫
        a' ◁ (DrinfeldCenter.halfBraiding b b').inv ≫ (α_ _ _ _).inv ≫
          (DrinfeldCenter.halfBraiding b a').inv ▷ b' ≫ (α_ _ _ _).hom := by
  rw [Iso.inv_comp_eq, ← DrinfeldCenter.halfBraiding_naturality_assoc,
    DrinfeldCenter.halfBraiding_tensor]
  simp

/-- Evaluated at the unit, the tensorator with the inverse half-braiding of `b` at `b'` becomes
the exchange of `b` past `a'`. -/
theorem tensorator_exchange (b : DrinfeldCenter C) (a a' b' : C) :
    ((a ◁ (λ_ ((a' ⊗ 𝟙_ C) ⊗ b')).inv) ▷ (DrinfeldCenter.forget C).obj b ≫
        (α_ a (𝟙_ C) ((a' ⊗ 𝟙_ C) ⊗ b')).inv ▷ (DrinfeldCenter.forget C).obj b ≫
        (α_ (a ⊗ 𝟙_ C) ((a' ⊗ 𝟙_ C) ⊗ b') ((DrinfeldCenter.forget C).obj b)).hom ≫
        (a ⊗ 𝟙_ C) ◁ (DrinfeldCenter.halfBraiding b ((a' ⊗ 𝟙_ C) ⊗ b')).inv ≫
        (α_ (a ⊗ 𝟙_ C) ((DrinfeldCenter.forget C).obj b) ((a' ⊗ 𝟙_ C) ⊗ b')).inv) ≫
      ((ρ_ a).hom ▷ (DrinfeldCenter.forget C).obj b ⊗ₘ (ρ_ a').hom ▷ b') ≫
        (α_ a ((DrinfeldCenter.forget C).obj b) (a' ⊗ b')).hom ≫
        a ◁ ((α_ ((DrinfeldCenter.forget C).obj b) a' b').inv ≫
          (DrinfeldCenter.halfBraiding b a').hom ▷ b' ≫
          (α_ a' ((DrinfeldCenter.forget C).obj b) b').hom) ≫
        (α_ a a' ((DrinfeldCenter.forget C).obj b ⊗ b')).inv =
      ((α_ a (a' ⊗ 𝟙_ C) b').inv ▷ (DrinfeldCenter.forget C).obj b ≫
        ((α_ a a' (𝟙_ C)).inv ▷ b') ▷ (DrinfeldCenter.forget C).obj b ≫
        (α_ ((a ⊗ a') ⊗ 𝟙_ C) b' ((DrinfeldCenter.forget C).obj b)).hom ≫
        ((a ⊗ a') ⊗ 𝟙_ C) ◁ (DrinfeldCenter.halfBraiding b b').inv) ≫
        (ρ_ (a ⊗ a')).hom ▷ ((DrinfeldCenter.forget C).obj b ⊗ b') := by
  have h := unit_exchange (a := a) (DrinfeldCenter.halfBraiding b ((a' ⊗ 𝟙_ C) ⊗ b'))
  have h' : ((a ◁ (λ_ ((a' ⊗ 𝟙_ C) ⊗ b')).inv) ▷ (DrinfeldCenter.forget C).obj b ≫
        (α_ a (𝟙_ C) ((a' ⊗ 𝟙_ C) ⊗ b')).inv ▷ (DrinfeldCenter.forget C).obj b ≫
        (α_ (a ⊗ 𝟙_ C) ((a' ⊗ 𝟙_ C) ⊗ b') ((DrinfeldCenter.forget C).obj b)).hom ≫
        (a ⊗ 𝟙_ C) ◁ (DrinfeldCenter.halfBraiding b ((a' ⊗ 𝟙_ C) ⊗ b')).inv ≫
        (α_ (a ⊗ 𝟙_ C) ((DrinfeldCenter.forget C).obj b) ((a' ⊗ 𝟙_ C) ⊗ b')).inv) ≫
      ((ρ_ a).hom ▷ (DrinfeldCenter.forget C).obj b) ▷ ((a' ⊗ 𝟙_ C) ⊗ b') =
      (α_ a ((a' ⊗ 𝟙_ C) ⊗ b') ((DrinfeldCenter.forget C).obj b)).hom ≫
        a ◁ (DrinfeldCenter.halfBraiding b ((a' ⊗ 𝟙_ C) ⊗ b')).inv ≫
        (α_ a ((DrinfeldCenter.forget C).obj b) ((a' ⊗ 𝟙_ C) ⊗ b')).inv := by
    rw [← cancel_mono ((α_ a ((DrinfeldCenter.forget C).obj b) ((a' ⊗ 𝟙_ C) ⊗ b')).hom ≫
      a ◁ (DrinfeldCenter.halfBraiding b ((a' ⊗ 𝟙_ C) ⊗ b')).hom ≫
      (α_ a ((a' ⊗ 𝟙_ C) ⊗ b') ((DrinfeldCenter.forget C).obj b)).inv)]
    simp only [Category.assoc] at h ⊢
    rw [h]
    simp
  rw [MonoidalCategory.tensorHom_def]
  simp only [Category.assoc] at h' ⊢
  rw [reassoc_of% h', associator_naturality_right_assoc, Iso.inv_hom_id_assoc,
    ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, halfBraiding_inv_unit]
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp, whiskerLeft_hom_inv_assoc]
  rw [← whiskerLeft_comp_assoc a ((DrinfeldCenter.halfBraiding b a').inv ▷ b'),
    inv_hom_whiskerRight]
  monoidal

end TensorCat.RegularEnd
