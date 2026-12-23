import Canon.Other.Proofs.Lemmas.Category.LocallyPresentable.CompactObjects
import Canon.Other.Proofs.Lemmas.Category.LoopedAction.InternalEnd

/-!
# The projection formula for cocontinuous internal morphisms

When the finitely presentable objects of `A` have left duals and generate, the internal morphisms
out
of `O` commute with the action of every object as soon as everything preserves colimits.

## Main results

* `Canon.RightActionEnd.isIso_tau_of_compact`
-/

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace Canon.RightActionEnd

universe v u uE

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [IsFinitelyAccessibleCategory.{v} A]
  {E : Type uE} [Category.{v} E]

attribute [local instance] endofunctorMonoidalCategory

variable {act : A ⥤ E ⥤ E} [act.Monoidal] {O : E} {G : E ⥤ A} (adj : act.flip.obj O ⊣ G)

/-- The projection formula holds for every object when it does for the generators. -/
theorem isIso_tau_of_compact [PreservesColimitsOfSize.{v, v} G]
    [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)]
    [∀ P : E, PreservesColimitsOfSize.{v, v} (act.flip.obj P)]
    (hdual : ∀ X : A, IsFinitelyPresentable.{v} X → Nonempty (HasLeftDual X)) (P : E) (c : A) :
    IsIso (tau adj P c) := by
  let t : tensorLeft (G.obj P) ⟶ act.flip.obj P ⋙ G :=
    { app := fun c ↦ tau adj P c
      naturality := fun _ _ g ↦ tau_naturality_right adj P g }
  have : IsIso t := isIso_of_isFinitelyPresentable t fun X hX ↦ by
    obtain ⟨_⟩ := hdual X hX
    exact (tauIso adj P X).isIso_hom
  exact NatIso.isIso_app_of_isIso t c

end Canon.RightActionEnd

end
