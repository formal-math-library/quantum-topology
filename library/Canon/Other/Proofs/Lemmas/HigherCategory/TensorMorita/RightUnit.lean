import Canon.Other.Proofs.HigherCategory.TensorMorita.Composition
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.RightAction

/-!
# The right unit for composition of bimodule categories

For a `C`-`D`-bimodule category `M`, the right action `M × D ⥤ M` exhibits `M` as a relative
tensor product of `M` and the regular module category `D` over `D`, compatibly with the outer
actions.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction

namespace Canon

universe w v₁ v₂ v₃ u₁ u₂ u₃

variable (k : Type w) [CommRing k]
  (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  (D : Type u₂) [Category.{v₂} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  (M : Type u₃) [Category.{v₃} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory k C D M]

variable [MonoidalPreadditive D] [MonoidalLinear k D]
  [∀ X : D, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : D, PreservesFiniteColimits (tensorRight X)]

attribute [local instance] BimoduleCategory.regular

/-- The right action of `D` on `M`, as a balanced functor compatible with the outer actions. -/
def rightActionBimoduleBalanced : BimoduleBalancedFunctor k C D D M D M where
  toBalancedFunctor := rightActionBalanced k C D M
  leftIso c m n := (BimoduleCategory.middle k c m n).symm
  rightIso m n e := (αᵣ m n e).symm
  leftIso_naturality_left {c c'} f m n := by
    change f ⊵ₗ (m ⊙ᵣ n) ≫ (BimoduleCategory.middle k c' m n).inv =
      (BimoduleCategory.middle k c m n).inv ≫ (f ⊵ₗ m) ⊵ᵣ n
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, BimoduleCategory.middle_naturality_left]
  leftIso_naturality_middle c {m m'} g n := by
    change c ⊴ₗ (g ⊵ᵣ n) ≫ (BimoduleCategory.middle k c m' n).inv =
      (BimoduleCategory.middle k c m n).inv ≫ (c ⊴ₗ g) ⊵ᵣ n
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, BimoduleCategory.middle_naturality]
  leftIso_naturality_right c m {n n'} h := by
    change c ⊴ₗ (m ⊴ᵣ h) ≫ (BimoduleCategory.middle k c m n').inv =
      (BimoduleCategory.middle k c m n).inv ≫ (c ⊙ₗ m) ⊴ᵣ h
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp,
      BimoduleCategory.middle_naturality_right]
  rightIso_naturality_left {m m'} g n e := by
    change (g ⊵ᵣ n) ⊵ᵣ e ≫ (αᵣ m' n e).inv = (αᵣ m n e).inv ≫ g ⊵ᵣ (n ⊗ e)
    simp
  rightIso_naturality_middle m {n n'} h e := by
    change (m ⊴ᵣ h) ⊵ᵣ e ≫ (αᵣ m n' e).inv = (αᵣ m n e).inv ≫ m ⊴ᵣ (h ▷ e)
    simp
  rightIso_naturality_right m n {e e'} f := by
    change (m ⊙ᵣ n) ⊴ᵣ f ≫ (αᵣ m n e').inv = (αᵣ m n e).inv ≫ m ⊴ᵣ (n ◁ f)
    simp
  leftIso_assoc c c' m n := by
    change (BimoduleCategory.middle k (c ⊗ c') m n).inv ≫ (αₗ c c' m).hom ⊵ᵣ n =
      (αₗ c c' (m ⊙ᵣ n)).hom ≫ c ⊴ₗ (BimoduleCategory.middle k c' m n).inv ≫
        (BimoduleCategory.middle k c (c' ⊙ₗ m) n).inv
    rw [Iso.inv_comp_eq, reassoc_of% (BimoduleCategory.pentagon_left (k := k) c c' m n)]
    simp
  leftIso_unit m n := by
    change (BimoduleCategory.middle k (𝟙_ C) m n).inv ≫ (λₗ m).hom ⊵ᵣ n = (λₗ (m ⊙ᵣ n)).hom
    rw [Iso.inv_comp_eq, BimoduleCategory.triangle_left]
  rightIso_assoc m n e e' := by
    change (αᵣ m n (e ⊗ e')).inv ≫ m ⊴ᵣ (α_ n e e').inv =
      (αᵣ (m ⊙ᵣ n) e e').hom ≫ (αᵣ m n e).inv ⊵ᵣ e' ≫ (αᵣ m (n ⊗ e) e').inv
    have h := MonoidalRightAction.actionHom_associator n e e' m
    rw [Iso.inv_comp_eq, ← cancel_mono (αᵣ m (n ⊗ e) e').hom,
      ← cancel_mono ((αᵣ m n e).hom ⊵ᵣ e')]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, MonoidalRightAction.inv_hom_actionHomLeft,
      Category.comp_id]
    rw [← h, MonoidalRightAction.actionHomRight_inv_hom_assoc]
  rightIso_unit m n := by
    change (αᵣ m n (𝟙_ D)).inv ≫ m ⊴ᵣ (ρ_ n).hom = (ρᵣ (m ⊙ᵣ n)).hom
    simp
  leftIso_balance c m d n := by
    change c ⊴ₗ (αᵣ m d n).inv ≫ (BimoduleCategory.middle k c m (d ⊗ n)).inv =
      (BimoduleCategory.middle k c (m ⊙ᵣ d) n).inv ≫
        (BimoduleCategory.middle k c m d).inv ⊵ᵣ n ≫ (αᵣ (c ⊙ₗ m) d n).inv
    rw [← cancel_mono (αᵣ (c ⊙ₗ m) d n).hom,
      ← cancel_mono ((BimoduleCategory.middle k c m d).hom ⊵ᵣ n),
      ← cancel_mono (BimoduleCategory.middle k c (m ⊙ᵣ d) n).hom]
    simp only [Category.assoc]
    rw [← cancel_epi ((BimoduleCategory.middle k c m d).hom ⊵ᵣ n ≫
      (BimoduleCategory.middle k c (m ⊙ᵣ d) n).hom), ← cancel_epi (αᵣ (c ⊙ₗ m) d n).hom]
    simp only [Category.assoc]
    rw [← reassoc_of% (BimoduleCategory.pentagon_right (k := k) c m d n)]
    simp
  rightIso_balance m d n e := by
    change (αᵣ m d n).inv ⊵ᵣ e ≫ (αᵣ m (d ⊗ n) e).inv =
      (αᵣ (m ⊙ᵣ d) n e).inv ≫ (αᵣ m d (n ⊗ e)).inv ≫ m ⊴ᵣ (α_ d n e).inv
    have h := MonoidalRightAction.actionHom_associator d n e m
    rw [← cancel_mono (αᵣ m (d ⊗ n) e).hom, ← cancel_mono ((αᵣ m d n).hom ⊵ᵣ e)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, MonoidalRightAction.inv_hom_actionHomLeft]
    rw [← h, MonoidalRightAction.actionHomRight_inv_hom_assoc]
    simp
  leftIso_rightIso c m n e := by
    change (BimoduleCategory.middle k c m n).inv ⊵ᵣ e ≫ (αᵣ (c ⊙ₗ m) n e).inv =
      (BimoduleCategory.middle k c (m ⊙ᵣ n) e).hom ≫ c ⊴ₗ (αᵣ m n e).inv ≫
        (BimoduleCategory.middle k c m (n ⊗ e)).inv
    have h := BimoduleCategory.pentagon_right (k := k) c m n e
    rw [← cancel_mono (BimoduleCategory.middle k c m (n ⊗ e)).hom,
      ← cancel_mono (c ⊴ₗ (αᵣ m n e).hom)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, MonoidalLeftAction.actionHomRight_inv_hom,
      Category.comp_id]
    rw [h]
    simp

lemma isBimoduleComposite_rightUnit
    (M : Type u₃) [Category.{v₃} M] [Abelian M] [Linear k M]
    [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory k C D M] :
        IsBimoduleComposite k C D D M D M :=
  ⟨rightActionBimoduleBalanced k C D M, isRelativeTensor_rightActionBalanced k C D M⟩

end Canon
