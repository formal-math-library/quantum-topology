import Canon.Other.Proofs.Lemmas.Category.InternalEnd.Basic
import Canon.Other.Proofs.Lemmas.Category.LocallyPresentable.CompactObjects
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# The lineator of internal morphism objects

The lineator `c ⊗ U n ⟶ U (c ⊙ n)` is invertible at a dualizable `c`, and at every `c` when both
sides are cocontinuous in `c` and the finitely presentable objects are dualizable.

## Main results

* `Canon.InternalEnd.isIso_tau_of_exactPairing`
* `Canon.InternalEnd.isIso_tau_of_isFinitelyPresentable`
-/

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction ExactPairing

namespace Canon.InternalEnd

universe v u u'

variable {A : Type u} [Category.{v} A] [MonoidalCategory A]
  {N : Type u'} [Category.{v} N] [MonoidalLeftAction A N] {g : N} {U : N ⥤ A}
  (adj : actionRight A g ⊣ U)

/-- The lineator is invertible at an object which has a left adjoint dual. -/
theorem isIso_tau_of_exactPairing (x y : A) [ExactPairing x y] (n : N) :
    IsIso (tau adj x n) := by
  let t : y ⊗ U.obj (x ⊙ₗ n) ⟶ U.obj n := transpose adj ((αₗ y (U.obj (x ⊙ₗ n)) g).hom ≫
    y ⊴ₗ ev adj (x ⊙ₗ n) ≫ (αₗ y x n).inv ≫ ε_ x y ⊵ₗ n ≫ (λₗ n).hom)
  let s : U.obj (x ⊙ₗ n) ⟶ x ⊗ U.obj n :=
    (λ_ _).inv ≫ η_ x y ▷ _ ≫ (α_ _ _ _).hom ≫ x ◁ t
  refine ⟨s, ?_, ?_⟩
  · have ht : y ◁ tau adj x n ≫ t = (α_ y x (U.obj n)).inv ≫ ε_ x y ▷ U.obj n ≫ (λ_ _).hom := by
      refine ext adj ?_
      simp only [t, comp_actionHomLeft, Category.assoc, transpose_ev]
      simp only [whiskerLeft_actionHomLeft, Category.assoc, Iso.inv_hom_id_assoc]
      rw [← actionHomRight_comp_assoc, tau_ev, actionHomRight_comp_assoc]
      rw [← cancel_epi ((α_ y x (U.obj n)).hom ⊵ₗ g), hom_inv_actionHomLeft_assoc,
        associator_actionHom_assoc]
      simp only [whiskerRight_actionHomLeft, leftUnitor_actionHom, Category.assoc,
        Iso.inv_hom_id_assoc]
      rw [actionUnitIso_hom_naturality, ← action_exchange_assoc, tensor_actionHomRight]
      simp only [Category.assoc]
    calc tau adj x n ≫ s = (λ_ _).inv ≫ η_ x y ▷ (x ⊗ U.obj n) ≫ (α_ _ _ _).hom ≫
          x ◁ (y ◁ tau adj x n ≫ t) := by
          simp only [s]
          rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
          monoidal
      _ = 𝟙 (x ⊗ U.obj n) ⊗≫ (η_ x y ▷ x ≫ (α_ x y x).hom ≫ x ◁ ε_ x y) ▷ U.obj n ⊗≫
          𝟙 (x ⊗ U.obj n) := by rw [ht]; monoidal
      _ = _ := by rw [evaluation_coevaluation]; monoidal
  · refine ext adj ?_
    simp only [s, t, comp_actionHomLeft, Category.assoc, tau_ev, id_actionHomLeft,
      Category.id_comp]
    simp only [whiskerLeft_actionHomLeft, Category.assoc, Iso.inv_hom_id_assoc,
      ← actionHomRight_comp, transpose_ev]
    have h : (η_ x y ▷ x ≫ (α_ x y x).hom ≫ x ◁ ε_ x y ≫ (ρ_ x).hom) ⊵ₗ n =
        (λ_ x).hom ⊵ₗ n := by
      rw [evaluation_coevaluation_assoc]; simp
    have h' : (λₗ[A] (x ⊙ₗ n)).inv ≫ η_ x y ⊵ₗ (x ⊙ₗ n) ≫ (αₗ x y (x ⊙ₗ n)).hom ≫
        x ⊴ₗ ((αₗ y x n).inv ≫ ε_ x y ⊵ₗ n ≫ (λₗ n).hom) = 𝟙 _ := by
      rw [← cancel_epi (λₗ[A] (x ⊙ₗ n)).hom, ← cancel_epi (αₗ (𝟙_ A) x n).hom]
      simp only [Iso.hom_inv_id_assoc, Category.comp_id]
      rw [← leftUnitor_actionHom, ← h]
      simp only [comp_actionHomLeft, whiskerRight_actionHomLeft, whiskerLeft_actionHomLeft,
        rightUnitor_actionHom, Category.assoc, actionHomRight_comp]
      have ha : (α_ x y x).hom ⊵ₗ n ≫ (αₗ x (y ⊗ x) n).hom =
          (αₗ (x ⊗ y) x n).hom ≫ (αₗ x y (x ⊙ₗ n)).hom ≫ x ⊴ₗ (αₗ y x n).inv := by
        rw [← associator_actionHom_assoc]
        simp
      rw [reassoc_of% ha]
      simp
    simp only [whiskerRight_actionHomLeft, Category.assoc,
      actionHomRight_comp]
    rw [associator_actionHom_assoc, Iso.inv_hom_id_assoc,
      ← cancel_epi ((λ_ (U.obj (x ⊙ₗ n))).hom ⊵ₗ g), hom_inv_actionHomLeft_assoc,
      leftUnitor_actionHom_assoc, cancel_epi, actionUnitIso_hom_naturality]
    have hn : (αₗ x y (U.obj (x ⊙ₗ n) ⊙ₗ g)).hom ≫ x ⊴ₗ y ⊴ₗ ev adj (x ⊙ₗ n) =
        (x ⊗ y) ⊴ₗ ev adj (x ⊙ₗ n) ≫ (αₗ x y (x ⊙ₗ n)).hom := by simp
    rw [reassoc_of% hn, ← action_exchange_assoc]
    simp only [actionHomRight_comp] at h'
    rw [(Iso.inv_comp_eq _).1 h', Category.comp_id]

variable [IsFinitelyAccessibleCategory.{v} A]
  [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorRight X)]
  [∀ n : N, PreservesColimitsOfSize.{v, v} (actionRight A n)] [PreservesColimitsOfSize.{v, v} U]

/-- The lineator is invertible everywhere when it is at the finitely presentable objects. -/
theorem isIso_tau_of_isFinitelyPresentable
    (hdual : ∀ x : A, IsFinitelyPresentable.{v} x → Nonempty (HasRightDual x)) (c : A) (n : N) :
    IsIso (tau adj c n) := by
  let η : tensorRight (U.obj n) ⟶ actionRight A n ⋙ U :=
    { app := fun c => tau adj c n
      naturality := fun _ _ f => tau_naturality_left adj f n }
  have : IsIso η := isIso_of_isFinitelyPresentable η fun x hx =>
    have := (hdual x hx).some
    isIso_tau_of_exactPairing adj x (xᘁ : A) n
  exact ⟨(inv η).app c, congr_app (IsIso.hom_inv_id η) c, congr_app (IsIso.inv_hom_id η) c⟩

end Canon.InternalEnd
