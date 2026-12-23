import Canon.Other.Proofs.Lemmas.Category.LoopedAction.Endomorphisms
import Mathlib.CategoryTheory.Linear.Basic

/-!
# Endomorphisms of the distinguished object of a closed surface

The distinguished object of a closed surface is only isomorphic to the reflection of that of the
punctured surface, so the identification of the endomorphisms of the reflection with the invariants
of the reduction is carried along an isomorphism.

## Main results

* `Canon.LoopedAction.exists_linearEquiv_end_of_iso`
-/

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace Canon.LoopedAction

universe w v u uE

attribute [local instance] endofunctorMonoidalCategory

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]
  [Abelian A] [HasColimitsOfSize.{v, v} A]
  [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  [∀ X : A, (tensorLeft X).IsLeftAdjoint]
  {E : Type uE} [Category.{v} E] [Abelian E] [HasColimitsOfSize.{v, v} E]
  {act : A ⥤ E ⥤ E} [act.Monoidal] [∀ a : A, PreservesColimitsOfSize.{v, v} (act.obj a)]
  {k : Type w} [CommRing k] [Linear k A] [Linear k E]
  (L : LoopedAction act) (S : RightDualFamily A) {O : E} {G : E ⥤ A}
  [PreservesColimitsOfSize.{v, v} G] [G.Additive] [G.Linear k]
  (adj : act.flip.obj O ⊣ G) (F : CoendAlgebra A)

/-- The endomorphisms of an object isomorphic to the reflection of `O` are the invariants of the
reduction, as algebras. -/
theorem exists_linearEquiv_end_of_iso {X : ObjectProperty.FullSubcategory L.IsReduced}
    (i : X ≅ (L.reflection S).obj O) :
    ∃ φ : End X ≃ₗ[k] (𝟙_ A ⟶ (reductionBimodule (L.momentMap adj F) F.counit).X),
      (∀ h, IsReductionProduct (L.momentMap adj F) F.counit (φ 1) h h) ∧
        ∀ f g, IsReductionProduct (L.momentMap adj F) F.counit (φ f) (φ g) (φ (f * g)) := by
  obtain ⟨φ, hone, hmul⟩ := L.exists_linearEquiv_end_reflection S adj F k
  let T : End X ≃ₗ[k] End ((L.reflection S).obj O) := Linear.homCongr k i i
  have hT (f : End X) : T f = (i.inv ≫ f) ≫ i.hom := rfl
  refine ⟨T.trans φ, fun h => ?_, fun f g => ?_⟩
  · have e : T 1 = 1 := by simp [hT, End.one_def]
    change IsReductionProduct _ _ (φ (T 1)) h h
    rw [e]
    exact hone h
  · have e : T (f * g) = T f * T g := by simp [hT, End.mul_def]
    change IsReductionProduct _ _ (φ (T f)) (φ (T g)) (φ (T (f * g)))
    rw [e]
    exact hmul (T f) (T g)

end Canon.LoopedAction

end
